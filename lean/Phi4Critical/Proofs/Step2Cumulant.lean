-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Phi4Critical.Model
public import Phi4Critical.Proofs.Step1Transfer
import Phi4Critical.Proofs.Analysis3D
import Phi4Critical.Proofs.LatticeBasics
import Phi4Critical.Witness
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Step 2 (Section 3): Fourth-cumulant scaling `(7)` and `(2)`

Proves:
1. `fourth_cumulant_uniform_lower`: shape-uniform lower bound `(7)` using Goel 261-K
   Proposition 6.1 `(6)` with a displaced cube of side `r` centered at `((K+3)r, 0, 0)`,
   Zhao `(5)` for `r ≥ 1`, and `cube (2*r) ⊆ cube 2` + Zhao `(5)` for `r < 1`.
2. `fourth_cumulant_two_sided`: matching upper bound `(2)` using `paired_upper` for `r ≥ 1`
   and `lattice_tree_upper_of_raw` + `F_i(x) ≤ C/(r + |x|)` for `r < 1`.
-/

@[expose] public section
noncomputable section

namespace Phi4Critical.Proofs.Step2Cumulant

open Filter MeasureTheory Set Phi4Critical.Model Phi4Critical.Proofs.Step1Transfer
  Phi4Critical.Proofs.Analysis3D Phi4Critical.Proofs.LatticeBasics Phi4Critical.Witness
open scoped Topology BigOperators

/-! ## Section 1: Lattice geometry, cells, and Riemann-sum / integral bridges -/

private lemma evenSide_dyadicHalf (k : ℕ) :
    (evenSide (dyadicHalf k) : ℝ) = (2 : ℝ) ^ (k + 1) := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  have hnat : evenSide (dyadicHalf k) = 2 ^ (k + 1) := by
    unfold evenSide dyadicHalf
    rw [Nat.sub_add_cancel h1, pow_succ, mul_comm]
  exact_mod_cast hnat

private lemma evenSide_pos (halfL : ℕ) : (0 : ℝ) < (evenSide halfL : ℝ) := by
  unfold evenSide
  positivity

private lemma mesh_le_half {n : ℕ} (hn : 1 ≤ n) : mesh n ≤ 1 / 2 := by
  unfold mesh
  have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
  rw [zpow_neg, zpow_natCast]
  simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 2) h1

private lemma mesh_le_one (n : ℕ) : mesh n ≤ 1 := by
  unfold mesh
  rw [zpow_neg, zpow_natCast]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))

private lemma mesh_tendsto_zero : Tendsto mesh atTop (𝓝 0) := by
  have hpow : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hinv : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hpow
  refine hinv.congr fun n => ?_
  simp [mesh, zpow_neg]

private lemma mesh_mul_sideCount (n halfL : ℕ) :
    mesh n * (sideCount n halfL : ℝ) = (evenSide halfL : ℝ) := by
  unfold mesh sideCount
  rw [zpow_neg, zpow_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp

private lemma mesh_mul_halfSide (n halfL : ℕ) :
    mesh n * (((halfL + 1) * 2 ^ n : ℕ) : ℝ) = (evenSide halfL : ℝ) / 2 := by
  have h := mesh_mul_sideCount n halfL
  have hN : sideCount n halfL = 2 * ((halfL + 1) * 2 ^ n) := by
    unfold sideCount evenSide; ring
  rw [hN, Nat.cast_mul, Nat.cast_ofNat] at h
  linarith

private lemma shortestCoord_bounds (n halfL : ℕ) (k : ZMod (sideCount n halfL)) :
    -(((halfL + 1) * 2 ^ n : ℕ) : ℤ) ≤ shortestCoord (sideCount n halfL) k ∧
    shortestCoord (sideCount n halfL) k < (((halfL + 1) * 2 ^ n : ℕ) : ℤ) := by
  set M : ℕ := (halfL + 1) * 2 ^ n
  have hN : sideCount n halfL = 2 * M := by unfold sideCount evenSide M; ring
  have hklt : k.val < 2 * M := by rw [← hN]; exact k.val_lt
  unfold shortestCoord
  split_ifs with h
  · constructor <;> omega
  · constructor <;> omega

private lemma intCast_shortestCoord (n halfL : ℕ) (k : ZMod (sideCount n halfL)) :
    ((shortestCoord (sideCount n halfL) k : ℤ) : ZMod (sideCount n halfL)) = k := by
  unfold shortestCoord
  split_ifs with h
  · simp
  · push_cast
    simp

private lemma shortestCoord_intCast (n halfL : ℕ) (m : ℤ)
    (hlo : -(((halfL + 1) * 2 ^ n : ℕ) : ℤ) ≤ m)
    (hhi : m < (((halfL + 1) * 2 ^ n : ℕ) : ℤ)) :
    shortestCoord (sideCount n halfL) (m : ZMod (sideCount n halfL)) = m := by
  set M : ℕ := (halfL + 1) * 2 ^ n
  have hN : sideCount n halfL = 2 * M := by unfold sideCount evenSide M; ring
  unfold shortestCoord
  by_cases hm : 0 ≤ m
  · have hm_nat : m = (m.toNat : ℤ) := (Int.toNat_of_nonneg hm).symm
    have hlt : m.toNat < sideCount n halfL := by omega
    have hval : ((m : ZMod (sideCount n halfL))).val = m.toNat := by
      conv_lhs => rw [hm_nat]
      rw [Int.cast_natCast, ZMod.val_natCast_of_lt hlt]
    rw [hval]
    have h2 : 2 * m.toNat < sideCount n halfL := by omega
    simp only [h2, ↓reduceIte]
    omega
  · push Not at hm
    have hpos : 0 ≤ m + (sideCount n halfL : ℤ) := by omega
    let k : ℕ := (m + (sideCount n halfL : ℤ)).toNat
    have hk_eq : (k : ℤ) = m + (sideCount n halfL : ℤ) := Int.toNat_of_nonneg hpos
    have hk_lt : k < sideCount n halfL := by omega
    have hcast : (m : ZMod (sideCount n halfL)) = (k : ZMod (sideCount n halfL)) := by
      have : (k : ZMod (sideCount n halfL)) =
          ((m + (sideCount n halfL : ℤ) : ℤ) : ZMod (sideCount n halfL)) := by
        rw [← hk_eq]; simp
      rw [this]; push_cast; simp
    have hval : ((m : ZMod (sideCount n halfL))).val = k := by
      rw [hcast, ZMod.val_natCast_of_lt hk_lt]
    rw [hval]
    have hnot : ¬ (2 * k < sideCount n halfL) := by omega
    simp only [hnot, ↓reduceIte]
    omega

private lemma supNorm_nonneg (x : E3) : 0 ≤ supNorm x := by
  unfold supNorm
  exact le_trans (abs_nonneg (x 0)) (le_max_left _ _)

private lemma abs_coord_le_supNorm (x : E3) (i : Fin 3) : |x i| ≤ supNorm x := by
  unfold supNorm
  fin_cases i
  · exact le_max_left _ _
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)

private lemma supNorm_le_iff (x : E3) (r : ℝ) :
    supNorm x ≤ r ↔ ∀ i : Fin 3, |x i| ≤ r := by
  constructor
  · intro h i; exact (abs_coord_le_supNorm x i).trans h
  · intro h; unfold supNorm; exact max_le (h 0) (max_le (h 1) (h 2))

private lemma supNorm_add_le (x y : E3) : supNorm (x + y) ≤ supNorm x + supNorm y := by
  rw [supNorm_le_iff]
  intro i
  change |x i + y i| ≤ supNorm x + supNorm y
  exact (abs_add_le (x i) (y i)).trans
    (add_le_add (abs_coord_le_supNorm x i) (abs_coord_le_supNorm y i))

private lemma supNorm_neg (x : E3) : supNorm (-x) = supNorm x := by
  unfold supNorm; simp

private lemma supNorm_sub_le (x y : E3) : supNorm (x - y) ≤ supNorm x + supNorm y := by
  rw [sub_eq_add_neg]
  simpa [supNorm_neg] using supNorm_add_le x (-y)

private lemma supNorm_smul (c : ℝ) (x : E3) : supNorm (c • x) = |c| * supNorm x := by
  unfold supNorm
  simp only [PiLp.smul_apply, smul_eq_mul, abs_mul]
  rw [mul_max_of_nonneg _ _ (abs_nonneg c), mul_max_of_nonneg _ _ (abs_nonneg c)]

private lemma sitePos_apply (n halfL : ℕ) (x : LatSite n halfL) (i : Fin 3) :
    sitePos n halfL x i = mesh n * (shortestCoord (sideCount n halfL) (x i) : ℝ) :=
  rfl

private lemma sitePos_supNorm_le (n halfL : ℕ) (x : LatSite n halfL) :
    supNorm (sitePos n halfL x) ≤ (evenSide halfL : ℝ) / 2 := by
  rw [supNorm_le_iff]
  intro i
  rw [sitePos_apply, abs_mul, abs_of_pos (mesh_pos n)]
  obtain ⟨hlo, hhi⟩ := shortestCoord_bounds n halfL (x i)
  have habs : |(shortestCoord (sideCount n halfL) (x i) : ℝ)| ≤
      (((halfL + 1) * 2 ^ n : ℕ) : ℝ) := by
    rw [abs_le]
    constructor
    · exact_mod_cast hlo
    · exact_mod_cast hhi.le
  calc mesh n * |(shortestCoord (sideCount n halfL) (x i) : ℝ)|
      ≤ mesh n * (((halfL + 1) * 2 ^ n : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left habs (mesh_pos n).le
    _ = (evenSide halfL : ℝ) / 2 := mesh_mul_halfSide n halfL

private lemma sitePos_sub (n halfL : ℕ) (u v : LatSite n halfL)
    (hu : supNorm (sitePos n halfL u) < (evenSide halfL : ℝ) / 4)
    (hv : supNorm (sitePos n halfL v) < (evenSide halfL : ℝ) / 4) :
    sitePos n halfL (u - v) = sitePos n halfL u - sitePos n halfL v := by
  ext i
  change mesh n * (shortestCoord (sideCount n halfL) (u i - v i) : ℝ) =
    mesh n * (shortestCoord (sideCount n halfL) (u i) : ℝ) -
    mesh n * (shortestCoord (sideCount n halfL) (v i) : ℝ)
  set M : ℕ := (halfL + 1) * 2 ^ n
  have ha : 0 < mesh n := mesh_pos n
  have hM : mesh n * (M : ℝ) = (evenSide halfL : ℝ) / 2 := mesh_mul_halfSide n halfL
  have hui : |(shortestCoord (sideCount n halfL) (u i) : ℝ)| < (M : ℝ) / 2 := by
    have h1 : |sitePos n halfL u i| < (evenSide halfL : ℝ) / 4 :=
      lt_of_le_of_lt (abs_coord_le_supNorm _ i) hu
    rw [sitePos_apply, abs_mul, abs_of_pos ha] at h1
    nlinarith
  have hvi : |(shortestCoord (sideCount n halfL) (v i) : ℝ)| < (M : ℝ) / 2 := by
    have h1 : |sitePos n halfL v i| < (evenSide halfL : ℝ) / 4 :=
      lt_of_le_of_lt (abs_coord_le_supNorm _ i) hv
    rw [sitePos_apply, abs_mul, abs_of_pos ha] at h1
    nlinarith
  let m : ℤ := shortestCoord (sideCount n halfL) (u i) - shortestCoord (sideCount n halfL) (v i)
  have hm_abs : |(m : ℝ)| < (M : ℝ) := by
    have : (m : ℝ) = (shortestCoord (sideCount n halfL) (u i) : ℝ) -
        (shortestCoord (sideCount n halfL) (v i) : ℝ) := by push_cast [m]; rfl
    rw [this]
    have htri := abs_sub (shortestCoord (sideCount n halfL) (u i) : ℝ)
      (shortestCoord (sideCount n halfL) (v i) : ℝ)
    linarith
  have hlo : -(M : ℤ) ≤ m := by
    have : -(M : ℝ) < (m : ℝ) := (abs_lt.mp hm_abs).1
    exact_mod_cast this.le
  have hhi : m < (M : ℤ) := by
    have : (m : ℝ) < (M : ℝ) := (abs_lt.mp hm_abs).2
    exact_mod_cast this
  have hcast : (m : ZMod (sideCount n halfL)) = u i - v i := by
    simp only [m, Int.cast_sub, intCast_shortestCoord]
  rw [← hcast, shortestCoord_intCast n halfL m hlo hhi]
  push_cast [m]
  ring

private lemma supNorm_sitePos_sub_ge (n halfL : ℕ) (x y : LatSite n halfL)
    (hy : supNorm (sitePos n halfL y) ≤ (evenSide halfL : ℝ) / 4) :
    supNorm (sitePos n halfL x) - supNorm (sitePos n halfL y) ≤
      supNorm (sitePos n halfL (x - y)) := by
  set M : ℕ := (halfL + 1) * 2 ^ n
  have ha : 0 < mesh n := mesh_pos n
  have hM : mesh n * (M : ℝ) = (evenSide halfL : ℝ) / 2 := mesh_mul_halfSide n halfL
  have hN : sideCount n halfL = 2 * M := by unfold sideCount evenSide M; ring
  have hcoord : ∀ i : Fin 3,
      |sitePos n halfL x i| - |sitePos n halfL y i| ≤ |sitePos n halfL (x - y) i| := by
    intro i
    set dx : ℤ := shortestCoord (sideCount n halfL) (x i)
    set dy : ℤ := shortestCoord (sideCount n halfL) (y i)
    obtain ⟨hdx1, hdx2⟩ := shortestCoord_bounds n halfL (x i)
    have hdy_abs : |(dy : ℝ)| ≤ (M : ℝ) / 2 := by
      have h1 : |sitePos n halfL y i| ≤ (evenSide halfL : ℝ) / 4 :=
        (abs_coord_le_supNorm _ i).trans hy
      rw [sitePos_apply, abs_mul, abs_of_pos ha] at h1
      nlinarith
    have hdy1 : -(M : ℤ) ≤ 2 * dy := by
      have : -(M : ℝ) ≤ 2 * (dy : ℝ) := by linarith [(abs_le.mp hdy_abs).1]
      exact_mod_cast this
    have hdy2 : 2 * dy ≤ (M : ℤ) := by
      have : 2 * (dy : ℝ) ≤ (M : ℝ) := by linarith [(abs_le.mp hdy_abs).2]
      exact_mod_cast this
    have hcast : ((dx - dy : ℤ) : ZMod (sideCount n halfL)) = x i - y i := by
      simp only [dx, dy, Int.cast_sub, intCast_shortestCoord]
    have hsc : ∀ k : ℤ, ((k : ZMod (sideCount n halfL)) = x i - y i) →
        -(M : ℤ) ≤ k → k < (M : ℤ) →
        shortestCoord (sideCount n halfL) (x i - y i) = k := fun k hk h1 h2 => by
      rw [← hk]; exact shortestCoord_intCast n halfL k h1 h2
    have hsc_abs : |(dx : ℝ)| - |(dy : ℝ)| ≤ |(shortestCoord (sideCount n halfL) (x i - y i) : ℝ)| := by
      by_cases h1 : -(M : ℤ) ≤ dx - dy
      · by_cases h2 : dx - dy < (M : ℤ)
        · rw [hsc (dx - dy) hcast h1 h2]
          push_cast
          exact abs_sub_abs_le_abs_sub (dx : ℝ) (dy : ℝ)
        · push Not at h2
          let k : ℤ := dx - dy - (sideCount n halfL : ℤ)
          have hkcast : (k : ZMod (sideCount n halfL)) = x i - y i := by
            simp only [k, Int.cast_sub, Int.cast_natCast, ZMod.natCast_self, sub_zero, hcast]
          rw [hsc k hkcast (by omega) (by omega)]
          have hk_neg : (k : ℝ) ≤ 0 := by exact_mod_cast (show k ≤ 0 by omega)
          rw [abs_of_nonpos hk_neg]
          have hdx_le : |(dx : ℝ)| ≤ (M : ℝ) := by
            rw [abs_le]; constructor <;> [exact_mod_cast hdx1; exact_mod_cast hdx2.le]
          have hdy_ge : -|(dy : ℝ)| ≤ (dy : ℝ) := neg_abs_le _
          have hk_real : (k : ℝ) = (dx : ℝ) - (dy : ℝ) - 2 * (M : ℝ) := by
            have : k = dx - dy - 2 * (M : ℤ) := by omega
            exact_mod_cast this
          have hdx_le' : (dx : ℝ) ≤ (M : ℝ) := by exact_mod_cast hdx2.le
          linarith
      · push Not at h1
        let k : ℤ := dx - dy + (sideCount n halfL : ℤ)
        have hkcast : (k : ZMod (sideCount n halfL)) = x i - y i := by
          simp only [k, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero, hcast]
        rw [hsc k hkcast (by omega) (by omega)]
        have hk_pos : 0 ≤ (k : ℝ) := by exact_mod_cast (show 0 ≤ k by omega)
        rw [abs_of_nonneg hk_pos]
        have hdx_le : |(dx : ℝ)| ≤ (M : ℝ) := by
          rw [abs_le]; constructor <;> [exact_mod_cast hdx1; exact_mod_cast hdx2.le]
        have hdy_le : (dy : ℝ) ≤ |(dy : ℝ)| := le_abs_self _
        have hdx_ge : -(M : ℝ) ≤ (dx : ℝ) := by exact_mod_cast hdx1
        have hk_real : (k : ℝ) = (dx : ℝ) - (dy : ℝ) + 2 * (M : ℝ) := by
          have : k = dx - dy + 2 * (M : ℤ) := by omega
          exact_mod_cast this
        linarith
    rw [sitePos_apply, sitePos_apply, sitePos_apply, Pi.sub_apply, abs_mul, abs_mul, abs_mul,
      abs_of_pos ha]
    have := mul_le_mul_of_nonneg_left hsc_abs ha.le
    dsimp only [dx, dy] at this
    linarith
  have hle : supNorm (sitePos n halfL x) ≤
      supNorm (sitePos n halfL (x - y)) + supNorm (sitePos n halfL y) := by
    rw [supNorm_le_iff]
    intro i
    have h1 := hcoord i
    have h2 := abs_coord_le_supNorm (sitePos n halfL (x - y)) i
    have h3 := abs_coord_le_supNorm (sitePos n halfL y) i
    linarith
  linarith

private lemma round_eq_of_abs_sub_lt_half {t : ℝ} {m : ℤ} (h : |t - (m : ℝ)| < 1 / 2) :
    round t = m := by
  have h1 : |t - (round t : ℝ)| ≤ 1 / 2 := abs_sub_round t
  have h2 : |(round t : ℝ) - (m : ℝ)| < 1 := by
    have htri : |(round t : ℝ) - (m : ℝ)| ≤ |t - (round t : ℝ)| + |t - (m : ℝ)| := by
      have : (round t : ℝ) - (m : ℝ) = -(t - (round t : ℝ)) + (t - (m : ℝ)) := by ring
      rw [this]
      exact (abs_add_le _ _).trans (by rw [abs_neg])
    linarith
  have h3 : |round t - m| < 1 := by
    have : ((|round t - m| : ℤ) : ℝ) = |(round t : ℝ) - (m : ℝ)| := by push_cast; rfl
    exact_mod_cast (this.symm ▸ h2)
  obtain ⟨ha, hb⟩ := abs_lt.mp h3
  omega

private lemma cellFillTorus_sitePos (n halfL : ℕ) (F : LatSite n halfL → ℝ) (z : LatSite n halfL) :
    cellFillTorus n halfL F (sitePos n halfL z) = F z := by
  unfold cellFillTorus
  congr 1
  ext i
  rw [sitePos_apply, mul_div_cancel_left₀ _ (mesh_pos n).ne', round_intCast, intCast_shortestCoord]

private lemma torus_comp_sitePos (S : Phi4Setup) (hZ : ZhaoInputs S) :
    ∃ halfL₀ : ℕ, ∀ (halfL : ℕ), halfL₀ ≤ halfL →
      let L : ℝ := (evenSide halfL : ℝ)
      ∃ n₀ : ℕ, ∀ (n : ℕ), max 1 n₀ ≤ n →
        (∀ z : LatSite n halfL, 0 ≤ S.S_lat n halfL z) ∧
        (∀ z : LatSite n halfL, supNorm (sitePos n halfL z) ≤ L / 10 →
          |S.S_lat n halfL z - S.G_a_cell n (sitePos n halfL z)| ≤ hZ.C_Z * S.A_a n L) ∧
        (∀ z : LatSite n halfL, L / 10 < supNorm (sitePos n halfL z) →
          S.S_lat n halfL z ≤ hZ.C_Z * S.A_a n L) := by
  obtain ⟨halfL₀, htc⟩ := hZ.torus_comp
  refine ⟨halfL₀, fun halfL hL => ?_⟩
  obtain ⟨n₀, hn₀⟩ := htc halfL hL
  refine ⟨n₀, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnn0 : n₀ ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨hnn, hinner, houter⟩ := hn₀ n hnn0
  refine ⟨hnn, ?_, ?_⟩
  · intro z hz
    have hcell : S.S_cell n halfL (sitePos n halfL z) = S.S_lat n halfL z :=
      cellFillTorus_sitePos n halfL (S.S_lat n halfL) z
    rw [← hcell]
    exact hinner (sitePos n halfL z) hz
  · intro z hz
    set M : ℕ := (halfL + 1) * 2 ^ n
    have ha : 0 < mesh n := mesh_pos n
    have ha_le : mesh n ≤ 1 / 2 := mesh_le_half hn1
    have hM : mesh n * (M : ℝ) = (evenSide halfL : ℝ) / 2 := mesh_mul_halfSide n halfL
    have hM1_nat : 1 ≤ M := Nat.mul_pos (Nat.succ_pos _) (pow_pos (by norm_num) _)
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1_nat
    have hL2 : (2 : ℝ) ≤ (evenSide halfL : ℝ) := by
      unfold evenSide; push_cast; linarith
    let x' : E3 := WithLp.toLp 2 fun i : Fin 3 =>
      if shortestCoord (sideCount n halfL) (z i) = -(M : ℤ) then
        mesh n * (-(M : ℝ) + 1 / 4)
      else
        sitePos n halfL z i
    have hx'_cell : S.S_cell n halfL x' = S.S_lat n halfL z := by
      unfold Phi4Setup.S_cell cellFillTorus
      congr 1; ext i
      dsimp only [x']
      split_ifs with hneg
      · rw [mul_div_cancel_left₀ _ ha.ne']
        have hr : round (-(M : ℝ) + 1 / 4) = -(M : ℤ) := by
          apply round_eq_of_abs_sub_lt_half
          push_cast; norm_num
        rw [hr, ← hneg, intCast_shortestCoord]
      · rw [sitePos_apply, mul_div_cancel_left₀ _ ha.ne', round_intCast, intCast_shortestCoord]
    have hx'_lt : supNorm x' < (evenSide halfL : ℝ) / 2 := by
      have hcoord : ∀ i : Fin 3, |x' i| < (evenSide halfL : ℝ) / 2 := fun i => by
        dsimp only [x']
        split_ifs with hneg
        · rw [abs_mul, abs_of_pos ha, abs_of_nonpos (by linarith)]
          nlinarith
        · obtain ⟨hlo, hhi⟩ := shortestCoord_bounds n halfL (z i)
          have hgt : -(M : ℤ) < shortestCoord (sideCount n halfL) (z i) := lt_of_le_of_ne hlo (Ne.symm hneg)
          have habs : |(shortestCoord (sideCount n halfL) (z i) : ℝ)| < (M : ℝ) := by
            rw [abs_lt]; constructor <;> [exact_mod_cast hgt; exact_mod_cast hhi]
          rw [sitePos_apply, abs_mul, abs_of_pos ha]
          nlinarith
      unfold supNorm
      exact max_lt (hcoord 0) (max_lt (hcoord 1) (hcoord 2))
    have hx'_gt : (evenSide halfL : ℝ) / 10 < supNorm x' := by
      by_cases hex : ∃ i : Fin 3, shortestCoord (sideCount n halfL) (z i) = -(M : ℤ)
      · obtain ⟨i, hi⟩ := hex
        have hxi : |x' i| = (evenSide halfL : ℝ) / 2 - mesh n / 4 := by
          dsimp only [x']
          simp only [hi, ↓reduceIte]
          rw [abs_mul, abs_of_pos ha, abs_of_nonpos (by linarith)]
          nlinarith
        have hle : |x' i| ≤ supNorm x' := abs_coord_le_supNorm x' i
        linarith
      · push Not at hex
        have hx'_eq : x' = sitePos n halfL z := by
          ext i; dsimp only [x']; simp only [hex i, ↓reduceIte]
        rwa [hx'_eq]
    rw [← hx'_cell]
    exact houter x' hx'_lt hx'_gt

/-- Open lattice cell of side `mesh n` centered at `sitePos n halfL z`. -/
private def latCell (n halfL : ℕ) (z : LatSite n halfL) : Set E3 :=
  {x : E3 | ∀ i : Fin 3,
    sitePos n halfL z i - mesh n / 2 < x i ∧ x i < sitePos n halfL z i + mesh n / 2}

/-- Half-open lattice cell of side `mesh n` centered at `sitePos n halfL z`. -/
private def latCellHO (n halfL : ℕ) (z : LatSite n halfL) : Set E3 :=
  {x : E3 | ∀ i : Fin 3,
    sitePos n halfL z i - mesh n / 2 ≤ x i ∧ x i < sitePos n halfL z i + mesh n / 2}

private lemma latCell_subset_latCellHO (n halfL : ℕ) (z : LatSite n halfL) :
    latCell n halfL z ⊆ latCellHO n halfL z :=
  fun _ hx i => ⟨(hx i).1.le, (hx i).2⟩

private lemma latCell_measurableSet (n halfL : ℕ) (z : LatSite n halfL) :
    MeasurableSet (latCell n halfL z) := by
  have hpre : latCell n halfL z = (@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹'
      Set.univ.pi (fun i : Fin 3 => Ioo (sitePos n halfL z i - mesh n / 2) (sitePos n halfL z i + mesh n / 2)) := by
    ext x; simp [latCell, mem_Ioo]
  rw [hpre]
  exact (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).preimage
    (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).measurable

private lemma latCellHO_measurableSet (n halfL : ℕ) (z : LatSite n halfL) :
    MeasurableSet (latCellHO n halfL z) := by
  have hpre : latCellHO n halfL z = (@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹'
      Set.univ.pi (fun i : Fin 3 => Ico (sitePos n halfL z i - mesh n / 2) (sitePos n halfL z i + mesh n / 2)) := by
    ext x; simp [latCellHO, mem_Ico]
  rw [hpre]
  exact (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage
    (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).measurable

private lemma latCell_volume (n halfL : ℕ) (z : LatSite n halfL) :
    volume (latCell n halfL z) = ENNReal.ofReal ((mesh n) ^ 3) := by
  have hmp : MeasurePreserving (@WithLp.ofLp 2 (Fin 3 → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 3)
  let box : Set (Fin 3 → ℝ) :=
    Set.univ.pi fun i : Fin 3 => Ioo (sitePos n halfL z i - mesh n / 2) (sitePos n halfL z i + mesh n / 2)
  have hpre : latCell n halfL z = (@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹' box := by
    ext x; simp [latCell, box, mem_Ioo]
  rw [hpre, hmp.measure_preimage (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).nullMeasurableSet]
  change Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)) box = _
  rw [Measure.pi_pi]
  simp only [Real.volume_Ioo]
  have hdiff : ∀ i : Fin 3, (sitePos n halfL z i + mesh n / 2) - (sitePos n halfL z i - mesh n / 2) = mesh n :=
    fun _ => by ring
  simp_rw [hdiff]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (mesh_pos n).le]

private lemma latCellHO_volume (n halfL : ℕ) (z : LatSite n halfL) :
    volume (latCellHO n halfL z) = ENNReal.ofReal ((mesh n) ^ 3) := by
  have hmp : MeasurePreserving (@WithLp.ofLp 2 (Fin 3 → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 3)
  let box : Set (Fin 3 → ℝ) :=
    Set.univ.pi fun i : Fin 3 => Ico (sitePos n halfL z i - mesh n / 2) (sitePos n halfL z i + mesh n / 2)
  have hpre : latCellHO n halfL z = (@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹' box := by
    ext x; simp [latCellHO, box, mem_Ico]
  rw [hpre, hmp.measure_preimage (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet]
  change Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)) box = _
  rw [Measure.pi_pi]
  simp only [Real.volume_Ico]
  have hdiff : ∀ i : Fin 3, (sitePos n halfL z i + mesh n / 2) - (sitePos n halfL z i - mesh n / 2) = mesh n :=
    fun _ => by ring
  simp_rw [hdiff]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (mesh_pos n).le]

private lemma latCellHO_pairwiseDisjoint (n halfL : ℕ) :
    Pairwise (fun z₁ z₂ : LatSite n halfL => Disjoint (latCellHO n halfL z₁) (latCellHO n halfL z₂)) := by
  intro z₁ z₂ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  ext i
  have ha : 0 < mesh n := mesh_pos n
  have h1 := hx₁ i
  have h2 := hx₂ i
  rw [sitePos_apply] at h1 h2
  have hlt1 : (shortestCoord (sideCount n halfL) (z₁ i) : ℝ) <
      (shortestCoord (sideCount n halfL) (z₂ i) : ℝ) + 1 := by nlinarith
  have hlt2 : (shortestCoord (sideCount n halfL) (z₂ i) : ℝ) <
      (shortestCoord (sideCount n halfL) (z₁ i) : ℝ) + 1 := by nlinarith
  have hlt1' : shortestCoord (sideCount n halfL) (z₁ i) < shortestCoord (sideCount n halfL) (z₂ i) + 1 := by
    exact_mod_cast hlt1
  have hlt2' : shortestCoord (sideCount n halfL) (z₂ i) < shortestCoord (sideCount n halfL) (z₁ i) + 1 := by
    exact_mod_cast hlt2
  have heq : shortestCoord (sideCount n halfL) (z₁ i) = shortestCoord (sideCount n halfL) (z₂ i) := by omega
  rw [← intCast_shortestCoord n halfL (z₁ i), ← intCast_shortestCoord n halfL (z₂ i), heq]

private lemma latCell_pairwiseDisjoint (n halfL : ℕ) :
    Pairwise (fun z₁ z₂ : LatSite n halfL => Disjoint (latCell n halfL z₁) (latCell n halfL z₂)) :=
  fun _ _ hne => (latCellHO_pairwiseDisjoint n halfL hne).mono
    (latCell_subset_latCellHO _ _ _) (latCell_subset_latCellHO _ _ _)

private lemma round_on_latCell (n halfL : ℕ) (z : LatSite n halfL) {x : E3}
    (hx : x ∈ latCell n halfL z) (i : Fin 3) :
    round (x i / mesh n) = shortestCoord (sideCount n halfL) (z i) := by
  apply round_eq_of_abs_sub_lt_half
  have ha : 0 < mesh n := mesh_pos n
  obtain ⟨hl, hr⟩ := hx i
  rw [sitePos_apply] at hl hr
  rw [abs_lt]
  constructor
  · have h1 : (shortestCoord (sideCount n halfL) (z i) : ℝ) - 1 / 2 < x i / mesh n := by
      rw [lt_div_iff₀ ha]; linarith
    linarith
  · have h2 : x i / mesh n < (shortestCoord (sideCount n halfL) (z i) : ℝ) + 1 / 2 := by
      rw [div_lt_iff₀ ha]; linarith
    linarith

private lemma cellFillInt_eq_on_latCell (S : Phi4Setup) (n halfL : ℕ) (z : LatSite n halfL)
    {x : E3} (hx : x ∈ latCell n halfL z) :
    S.G_a_cell n x = S.G_a_cell n (sitePos n halfL z) := by
  unfold Phi4Setup.G_a_cell cellFillInt
  congr 1; ext i
  rw [round_on_latCell n halfL z hx i, sitePos_apply, mul_div_cancel_left₀ _ (mesh_pos n).ne',
    round_intCast]

private lemma supNorm_sub_sitePos_le_of_mem_latCellHO (n halfL : ℕ) (z : LatSite n halfL)
    {x : E3} (hx : x ∈ latCellHO n halfL z) :
    supNorm (x - sitePos n halfL z) ≤ mesh n / 2 := by
  rw [supNorm_le_iff]
  intro i
  obtain ⟨hl, hr⟩ := hx i
  change |x i - sitePos n halfL z i| ≤ mesh n / 2
  rw [abs_le]
  constructor <;> linarith

private lemma exists_mem_latCellHO (n halfL : ℕ) {x : E3}
    (hx : ∀ i : Fin 3, -(evenSide halfL : ℝ) / 2 - mesh n / 2 ≤ x i ∧
      x i < (evenSide halfL : ℝ) / 2 - mesh n / 2) :
    ∃ z : LatSite n halfL, x ∈ latCellHO n halfL z := by
  set M : ℕ := (halfL + 1) * 2 ^ n
  have ha : 0 < mesh n := mesh_pos n
  have hM : mesh n * (M : ℝ) = (evenSide halfL : ℝ) / 2 := mesh_mul_halfSide n halfL
  let m : Fin 3 → ℤ := fun i => Int.floor (x i / mesh n + 1 / 2)
  have hm_bounds : ∀ i : Fin 3, -(M : ℤ) ≤ m i ∧ m i < (M : ℤ) := fun i => by
    obtain ⟨hl, hr⟩ := hx i
    constructor
    · rw [Int.le_floor]
      have h1 : -(M : ℝ) - 1 / 2 ≤ x i / mesh n := by
        rw [le_div_iff₀ ha]; nlinarith
      have h1' : -(M : ℝ) ≤ x i / mesh n + 1 / 2 := by linarith
      exact_mod_cast h1'
    · rw [Int.floor_lt]
      have h2 : x i / mesh n < (M : ℝ) - 1 / 2 := by
        rw [div_lt_iff₀ ha]; nlinarith
      have h2' : x i / mesh n + 1 / 2 < (M : ℝ) := by linarith
      exact_mod_cast h2'
  let z : LatSite n halfL := fun i => (m i : ZMod (sideCount n halfL))
  refine ⟨z, fun i => ?_⟩
  have hsc : shortestCoord (sideCount n halfL) (z i) = m i :=
    shortestCoord_intCast n halfL (m i) (hm_bounds i).1 (hm_bounds i).2
  rw [sitePos_apply, hsc]
  have hfl1 : (m i : ℝ) ≤ x i / mesh n + 1 / 2 := Int.floor_le _
  have hfl2 : x i / mesh n + 1 / 2 < (m i : ℝ) + 1 := Int.lt_floor_add_one _
  constructor
  · have := mul_le_mul_of_nonneg_left hfl1 ha.le
    rw [mul_add, mul_div_cancel₀ _ ha.ne'] at this
    linarith
  · have := mul_lt_mul_of_pos_left hfl2 ha
    rw [mul_add, mul_div_cancel₀ _ ha.ne'] at this
    linarith

private lemma latSum_le_setIntegral (n halfL : ℕ) (T : Finset (LatSite n halfL))
    (g : LatSite n halfL → ℝ) (φ : E3 → ℝ) (E : Set E3) (hE : MeasurableSet E)
    (hφ_int : IntegrableOn φ E volume)
    (hφ_nn : ∀ x ∈ E, 0 ≤ φ x)
    (hsub : ∀ z ∈ T, latCell n halfL z ⊆ E)
    (hle : ∀ z ∈ T, ∀ x ∈ latCell n halfL z, g z ≤ φ x) :
    (mesh n) ^ 3 * ∑ z ∈ T, g z ≤ ∫ x in E, φ x := by
  have hunion_sub : (⋃ z ∈ (T : Set (LatSite n halfL)), latCell n halfL z) ⊆ E :=
    Set.iUnion₂_subset hsub
  have hdisj : Set.PairwiseDisjoint (T : Set (LatSite n halfL)) (latCell n halfL) :=
    fun z₁ _ z₂ _ hne => latCell_pairwiseDisjoint n halfL hne
  have hmeas : ∀ z ∈ T, MeasurableSet (latCell n halfL z) := fun z _ => latCell_measurableSet n halfL z
  have hcell_int : ∀ z ∈ T, IntegrableOn φ (latCell n halfL z) volume :=
    fun z hz => hφ_int.mono_set (hsub z hz)
  have hterm : ∀ z ∈ T, (mesh n) ^ 3 * g z ≤ ∫ x in latCell n halfL z, φ x := by
    intro z hz
    have hconst : (mesh n) ^ 3 * g z = ∫ _ in latCell n halfL z, g z := by
      rw [setIntegral_const, Measure.real, latCell_volume,
        ENNReal.toReal_ofReal (pow_nonneg (mesh_pos n).le 3), smul_eq_mul]
    rw [hconst]
    have hconst_int : IntegrableOn (fun _ : E3 => g z) (latCell n halfL z) volume :=
      integrableOn_const (hs := by rw [latCell_volume]; exact ENNReal.ofReal_ne_top)
    exact setIntegral_mono_on hconst_int (hcell_int z hz) (latCell_measurableSet n halfL z) (hle z hz)
  calc (mesh n) ^ 3 * ∑ z ∈ T, g z
      = ∑ z ∈ T, (mesh n) ^ 3 * g z := Finset.mul_sum _ _ _
    _ ≤ ∑ z ∈ T, ∫ x in latCell n halfL z, φ x := Finset.sum_le_sum hterm
    _ = ∫ x in ⋃ z ∈ (T : Set (LatSite n halfL)), latCell n halfL z, φ x :=
        (integral_biUnion_finset T hmeas hdisj hcell_int).symm
    _ ≤ ∫ x in E, φ x :=
        setIntegral_mono_set hφ_int (ae_restrict_of_forall_mem hE hφ_nn)
          (Eventually.of_forall hunion_sub)

private lemma latCard_le_volume (n halfL : ℕ) (T : Finset (LatSite n halfL))
    (E : Set E3) (hEfin : volume E ≠ ⊤)
    (hsub : ∀ z ∈ T, latCell n halfL z ⊆ E) :
    (mesh n) ^ 3 * (T.card : ℝ) ≤ (volume E).toReal := by
  have hunion_sub : (⋃ z ∈ T, latCell n halfL z) ⊆ E :=
    Set.iUnion₂_subset hsub
  have hdisj : Set.PairwiseDisjoint (T : Set (LatSite n halfL)) (latCell n halfL) :=
    fun z₁ _ z₂ _ hne => latCell_pairwiseDisjoint n halfL hne
  have hmeas : ∀ z ∈ T, MeasurableSet (latCell n halfL z) := fun z _ => latCell_measurableSet n halfL z
  have hvol_eq : volume (⋃ z ∈ T, latCell n halfL z) =
      ENNReal.ofReal ((mesh n) ^ 3 * (T.card : ℝ)) := by
    rw [measure_biUnion_finset hdisj hmeas]
    simp_rw [latCell_volume]
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_comm]
  have hle : ENNReal.ofReal ((mesh n) ^ 3 * (T.card : ℝ)) ≤ volume E := by
    rw [← hvol_eq]; exact measure_mono hunion_sub
  have htoReal := ENNReal.toReal_mono hEfin hle
  rwa [ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg (mesh_pos n).le 3) (Nat.cast_nonneg _))] at htoReal

private lemma volume_le_latCard (n halfL : ℕ) (T : Finset (LatSite n halfL))
    (E : Set E3) (hcover : E ⊆ ⋃ z ∈ T, latCellHO n halfL z) :
    (volume E).toReal ≤ (mesh n) ^ 3 * (T.card : ℝ) := by
  have hdisj : Set.PairwiseDisjoint (T : Set (LatSite n halfL)) (latCellHO n halfL) :=
    fun z₁ _ z₂ _ hne => latCellHO_pairwiseDisjoint n halfL hne
  have hmeas : ∀ z ∈ T, MeasurableSet (latCellHO n halfL z) :=
    fun z _ => latCellHO_measurableSet n halfL z
  have hvol_eq : volume (⋃ z ∈ T, latCellHO n halfL z) =
      ENNReal.ofReal ((mesh n) ^ 3 * (T.card : ℝ)) := by
    rw [measure_biUnion_finset hdisj hmeas]
    simp_rw [latCellHO_volume]
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_comm]
  have hle : volume E ≤ ENNReal.ofReal ((mesh n) ^ 3 * (T.card : ℝ)) := by
    rw [← hvol_eq]; exact measure_mono hcover
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg (mesh_pos n).le 3) (Nat.cast_nonneg _))] at htoReal

/-- Riemann-sum convergence for any compactly supported `g : RealTest` supported inside
`cube (L / 4)`: `a³ ∑_x g(sitePos x) → ∫ g` as `n → ∞`. -/
private lemma riemann_sum_tendsto (halfL : ℕ) (g : RealTest)
    (hsupp : HasCompactSupport (g : E3 → ℝ))
    (hsub : tsupport (g : E3 → ℝ) ⊆ cube ((evenSide halfL : ℝ) / 4)) :
    Tendsto
      (fun n : ℕ => (mesh n) ^ 3 * ∑ z : LatSite n halfL, g (sitePos n halfL z))
      atTop (𝓝 (∫ x : E3, g x)) := by
  let L : ℝ := (evenSide halfL : ℝ)
  have hLpos : 0 < L := evenSide_pos halfL
  have hg_uc : UniformContinuous (g : E3 → ℝ) :=
    hsupp.uniformContinuous_of_continuous g.continuous
  have hvol_pos : 0 < (2 * (L / 3)) ^ 3 := by positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp hg_uc
    (ε / (2 * (2 * (L / 3)) ^ 3)) (by positivity)
  have hmesh_small : ∀ᶠ n in atTop, mesh n < min (L / 12) (δ / Real.sqrt 3) :=
    mesh_tendsto_zero.eventually (gt_mem_nhds (lt_min (by positivity) (by positivity)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hmesh_small
  refine ⟨N, fun n hn => ?_⟩
  have hmn := hN n hn
  have hmL : mesh n < L / 12 := lt_of_lt_of_le hmn (min_le_left _ _)
  have hmδ : mesh n < δ / Real.sqrt 3 := lt_of_lt_of_le hmn (min_le_right _ _)
  let T : Finset (LatSite n halfL) :=
    Finset.univ.filter fun z => supNorm (sitePos n halfL z) ≤ L / 4 + mesh n / 2
  have hsum_eq : ∑ z : LatSite n halfL, g (sitePos n halfL z) =
      ∑ z ∈ T, g (sitePos n halfL z) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ T) fun z _ hzT => ?_
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hzT
    refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
    have hle : supNorm (sitePos n halfL z) ≤ L / 4 := hsub hmem
    linarith [mesh_pos n]
  let U : Set E3 := ⋃ z ∈ (T : Set (LatSite n halfL)), latCellHO n halfL z
  have hU_sub : U ⊆ cube (L / 3) := by
    intro x hx
    simp only [U, mem_iUnion] at hx
    obtain ⟨z, hzT, hxz⟩ := hx
    have hz_le : supNorm (sitePos n halfL z) ≤ L / 4 + mesh n / 2 := by
      simpa [T] using hzT
    have hdiff : supNorm (x - sitePos n halfL z) ≤ mesh n / 2 :=
      supNorm_sub_sitePos_le_of_mem_latCellHO n halfL z hxz
    have htri : supNorm x ≤ supNorm (x - sitePos n halfL z) + supNorm (sitePos n halfL z) := by
      simpa [sub_add_cancel] using supNorm_add_le (x - sitePos n halfL z) (sitePos n halfL z)
    change supNorm x ≤ L / 3
    linarith
  have hsupp_sub_U : tsupport (g : E3 → ℝ) ⊆ U := by
    intro x hx
    have hx_cube : supNorm x ≤ L / 4 := hsub hx
    have hx_box : ∀ i : Fin 3, -L / 2 - mesh n / 2 ≤ x i ∧ x i < L / 2 - mesh n / 2 := fun i => by
      have hi : |x i| ≤ L / 4 := (abs_coord_le_supNorm x i).trans hx_cube
      obtain ⟨h1, h2⟩ := abs_le.mp hi
      constructor <;> linarith [mesh_pos n]
    obtain ⟨z, hxz⟩ := exists_mem_latCellHO n halfL hx_box
    have hz_le : supNorm (sitePos n halfL z) ≤ L / 4 + mesh n / 2 := by
      have hdiff : supNorm (x - sitePos n halfL z) ≤ mesh n / 2 :=
        supNorm_sub_sitePos_le_of_mem_latCellHO n halfL z hxz
      have htri : supNorm (sitePos n halfL z) ≤ supNorm x + supNorm (x - sitePos n halfL z) := by
        calc supNorm (sitePos n halfL z)
            = supNorm (x - (x - sitePos n halfL z)) := by congr 1; abel
          _ ≤ supNorm x + supNorm (x - sitePos n halfL z) := supNorm_sub_le _ _
      linarith
    simp only [U, mem_iUnion]
    exact ⟨z, by simpa [T] using hz_le, hxz⟩
  have hg_int_eq : ∫ x : E3, g x = ∫ x in U, g x := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    exact image_eq_zero_of_notMem_tsupport fun hmem => hx (hsupp_sub_U hmem)
  have hdisj : Set.PairwiseDisjoint (T : Set (LatSite n halfL)) (latCellHO n halfL) :=
    fun z₁ _ z₂ _ hne => latCellHO_pairwiseDisjoint n halfL hne
  have hmeas_T : ∀ z ∈ T, MeasurableSet (latCellHO n halfL z) :=
    fun z _ => latCellHO_measurableSet n halfL z
  have hg_int_U : ∫ x in U, g x = ∑ z ∈ T, ∫ x in latCellHO n halfL z, g x :=
    integral_biUnion_finset T hmeas_T hdisj fun z _ => g.integrable.integrableOn
  have hsum_as_int : (mesh n) ^ 3 * ∑ z ∈ T, g (sitePos n halfL z) =
      ∑ z ∈ T, ∫ _ in latCellHO n halfL z, g (sitePos n halfL z) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [setIntegral_const, Measure.real, latCellHO_volume,
      ENNReal.toReal_ofReal (pow_nonneg (mesh_pos n).le 3), smul_eq_mul]
  rw [Real.dist_eq, hsum_eq, hg_int_eq, hg_int_U, hsum_as_int, ← Finset.sum_sub_distrib]
  have hterm : ∀ z ∈ T,
      |(∫ _ in latCellHO n halfL z, g (sitePos n halfL z)) -
        (∫ x in latCellHO n halfL z, g x)| ≤
      (mesh n) ^ 3 * (ε / (2 * (2 * (L / 3)) ^ 3)) := by
    intro z _
    have hconst_int : IntegrableOn (fun _ : E3 => g (sitePos n halfL z)) (latCellHO n halfL z) volume :=
      integrableOn_const (hs := by rw [latCellHO_volume]; exact ENNReal.ofReal_ne_top)
    rw [← integral_sub hconst_int g.integrable.integrableOn]
    calc |∫ x in latCellHO n halfL z, (g (sitePos n halfL z) - g x)|
        ≤ ∫ x in latCellHO n halfL z, |g (sitePos n halfL z) - g x| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ in latCellHO n halfL z, (ε / (2 * (2 * (L / 3)) ^ 3)) := by
          refine setIntegral_mono_on (hconst_int.sub g.integrable.integrableOn).abs
            (integrableOn_const (hs := by rw [latCellHO_volume]; exact ENNReal.ofReal_ne_top))
            (latCellHO_measurableSet n halfL z) fun x hx => ?_
          have hdist : dist (sitePos n halfL z) x < δ := by
            rw [dist_comm, dist_eq_norm]
            have hsup : supNorm (x - sitePos n halfL z) ≤ mesh n / 2 :=
              supNorm_sub_sitePos_le_of_mem_latCellHO n halfL z hx
            calc ‖x - sitePos n halfL z‖
                ≤ Real.sqrt 3 * supNorm (x - sitePos n halfL z) :=
                  norm_le_sqrt_three_mul_supNorm _
              _ ≤ Real.sqrt 3 * (mesh n / 2) :=
                  mul_le_mul_of_nonneg_left hsup (Real.sqrt_nonneg _)
              _ < Real.sqrt 3 * (δ / Real.sqrt 3) := by
                  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
                  have hhalf : mesh n / 2 < mesh n := half_lt_self (mesh_pos n)
                  exact mul_lt_mul_of_pos_left (hhalf.trans hmδ) h3
              _ = δ := by
                  have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
                  field_simp
          exact (by simpa [Real.dist_eq] using huc hdist :
            |g (sitePos n halfL z) - g x| < ε / (2 * (2 * (L / 3)) ^ 3)).le
      _ = (mesh n) ^ 3 * (ε / (2 * (2 * (L / 3)) ^ 3)) := by
          rw [setIntegral_const, Measure.real, latCellHO_volume,
            ENNReal.toReal_ofReal (pow_nonneg (mesh_pos n).le 3), smul_eq_mul]
  have hcard_le : (mesh n) ^ 3 * (T.card : ℝ) ≤ (2 * (L / 3)) ^ 3 := by
    have hvol := latCard_le_volume n halfL T (cube (L / 3))
      (by rw [cube_volume (by positivity)]; exact ENNReal.ofReal_ne_top)
      (fun z hz => (latCell_subset_latCellHO n halfL z).trans (subset_biUnion_of_mem hz) |>.trans hU_sub)
    rwa [cube_volume (by positivity), ENNReal.toReal_ofReal hvol_pos.le] at hvol
  calc |∑ z ∈ T, ((∫ _ in latCellHO n halfL z, g (sitePos n halfL z)) -
          ∫ x in latCellHO n halfL z, g x)|
      ≤ ∑ z ∈ T, |(∫ _ in latCellHO n halfL z, g (sitePos n halfL z)) -
          ∫ x in latCellHO n halfL z, g x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ T, (mesh n) ^ 3 * (ε / (2 * (2 * (L / 3)) ^ 3)) := Finset.sum_le_sum hterm
    _ = ((mesh n) ^ 3 * (T.card : ℝ)) * (ε / (2 * (2 * (L / 3)) ^ 3)) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (2 * (L / 3)) ^ 3 * (ε / (2 * (2 * (L / 3)) ^ 3)) :=
        mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

/-! ## Section 2: `G_a_cell` bounds, `S_lat` pointwise bound, and two-stage cumulant convergence -/

private lemma round_mono_local {a b : ℝ} (hab : a ≤ b) : round a ≤ round b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · have ha := (abs_le.mp (abs_sub_round a)).1
    have hb := (abs_le.mp (abs_sub_round b)).2
    have hreal : (round a : ℝ) - (round b : ℝ) < 1 := by linarith
    have hint : round a - round b < 1 := by exact_mod_cast hreal
    omega

private lemma measurable_round : Measurable (round : ℝ → ℤ) := by
  refine measurable_to_countable' fun m => ?_
  have hord : Set.OrdConnected ((round : ℝ → ℤ) ⁻¹' {m}) := by
    refine ⟨fun a ha b hb c hc => ?_⟩
    simp only [mem_preimage, mem_singleton_iff] at ha hb ⊢
    have h1 : m ≤ round c := ha ▸ round_mono_local hc.1
    have h2 : round c ≤ m := hb ▸ round_mono_local hc.2
    omega
  exact hord.measurableSet

private lemma G_a_cell_measurable (S : Phi4Setup) (n : ℕ) : Measurable (S.G_a_cell n) := by
  unfold Phi4Setup.G_a_cell cellFillInt
  have hcoord : Measurable (fun x : E3 => fun i : Fin 3 => round (x i / mesh n)) :=
    measurable_pi_iff.mpr fun i =>
      measurable_round.comp (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).measurable).div_const _)
  exact measurable_of_countable _ |>.comp hcoord

private lemma G_a_cell_nonneg_and_bdd (S : Phi4Setup) (hZ : ZhaoInputs S)
    (n : ℕ) (hn : 1 ≤ n) (x : E3) :
    0 ≤ S.G_a_cell n x ∧ S.G_a_cell n x ≤ (hZ.C_Z / hZ.c_Z) * S.A_a n (mesh n) := by
  set R : ℝ := max (supNorm x) (mesh n)
  have hR_ge : mesh n ≤ R := le_max_right _ _
  obtain ⟨hpos, hlo, _⟩ := hZ.rough n hn (mesh n) R le_rfl hR_ge
  obtain ⟨hGlo, hGhi⟩ := (hZ.comp n hn).1 x
  have hratio : 1 ≤ R / mesh n := (one_le_div (mesh_pos n)).mpr hR_ge
  have hA_le : S.A_a n R ≤ (hZ.c_Z)⁻¹ * S.A_a n (mesh n) := by
    have h1 : hZ.c_Z ≤ S.A_a n (mesh n) / S.A_a n R := by
      have : hZ.c_Z * 1 ≤ hZ.c_Z * (R / mesh n) := mul_le_mul_of_nonneg_left hratio hZ.hc_Z.le
      linarith
    have h2 : hZ.c_Z * S.A_a n R ≤ S.A_a n (mesh n) := (le_div_iff₀ hpos).mp h1
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hZ.hc_Z.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hZ.hc_Z.ne', one_mul] at h3
  constructor
  · exact le_trans (mul_nonneg hZ.hc_Z.le hpos.le) hGlo
  · calc S.G_a_cell n x
        ≤ hZ.C_Z * S.A_a n R := hGhi
      _ ≤ hZ.C_Z * ((hZ.c_Z)⁻¹ * S.A_a n (mesh n)) := mul_le_mul_of_nonneg_left hA_le hZ.hC_Z.le
      _ = (hZ.C_Z / hZ.c_Z) * S.A_a n (mesh n) := by ring

private lemma G_a_cell_integrableOn_cube (S : Phi4Setup) (hZ : ZhaoInputs S)
    (n : ℕ) (hn : 1 ≤ n) (R : ℝ) (hR : 0 ≤ R) :
    IntegrableOn (S.G_a_cell n) (cube R) volume ∧
    IntegrableOn (fun x => (S.G_a_cell n x) ^ 2) (cube R) volume := by
  let M : ℝ := (hZ.C_Z / hZ.c_Z) * S.A_a n (mesh n)
  have hA_pos : 0 < S.A_a n (mesh n) := (hZ.rough n hn (mesh n) (mesh n) le_rfl le_rfl).1
  have hM : 0 ≤ M := by dsimp [M]; have := hZ.hc_Z; have := hZ.hC_Z; positivity
  have hfin : volume (cube R) ≠ ⊤ := by rw [cube_volume hR]; exact ENNReal.ofReal_ne_top
  constructor
  · refine (integrableOn_const (C := M) (hs := hfin)).mono'
      (G_a_cell_measurable S n).aestronglyMeasurable
      (ae_restrict_of_forall_mem (cube_measurableSet R) fun x _ => ?_)
    obtain ⟨h0, h1⟩ := G_a_cell_nonneg_and_bdd S hZ n hn x
    rw [Real.norm_of_nonneg h0]; exact h1
  · refine (integrableOn_const (C := M ^ 2) (hs := hfin)).mono'
      ((G_a_cell_measurable S n).pow_const 2).aestronglyMeasurable
      (ae_restrict_of_forall_mem (cube_measurableSet R) fun x _ => ?_)
    obtain ⟨h0, h1⟩ := G_a_cell_nonneg_and_bdd S hZ n hn x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ h0 h1 2

/-- Uniform `1 / max(|x|_∞, a)` upper bound on `S.G_a_cell n x` for all `n ≥ 1` and `x : E3`. -/
private lemma G_a_cell_inv_upper (S : Phi4Setup) (hZ : ZhaoInputs S) (n : ℕ) (hn : 1 ≤ n) (x : E3) :
    S.G_a_cell n x ≤
      (hZ.C_Z * max hZ.C_Z (hZ.C_Z / hZ.c_Z)) / max (supNorm x) (mesh n) := by
  set d : ℝ := max (supNorm x) (mesh n)
  have hd_pos : 0 < d := lt_of_lt_of_le (mesh_pos n) (le_max_right _ _)
  have hcomp := (hZ.comp n hn).1 x
  have hA_d : S.A_a n d ≤ max hZ.C_Z (hZ.C_Z / hZ.c_Z) / d := by
    by_cases hd1 : d ≤ 1
    · have h1 := ((hZ.comp n hn).2 d (le_max_right _ _) hd1).2
      calc S.A_a n d ≤ hZ.C_Z * d⁻¹ := h1
        _ = hZ.C_Z / d := by rw [div_eq_mul_inv]
        _ ≤ max hZ.C_Z (hZ.C_Z / hZ.c_Z) / d :=
            div_le_div_of_nonneg_right (le_max_left _ _) hd_pos.le
    · push Not at hd1
      have hm1 : mesh n ≤ 1 := mesh_le_one n
      have hA1 : S.A_a n 1 ≤ hZ.C_Z := by
        simpa using ((hZ.comp n hn).2 1 hm1 le_rfl).2
      obtain ⟨hdA_pos, hrough_lo, _⟩ := hZ.rough n hn 1 d hm1 hd1.le
      rw [div_one] at hrough_lo
      have h1 : hZ.c_Z * d * S.A_a n d ≤ S.A_a n 1 := (le_div_iff₀ hdA_pos).mp hrough_lo
      have h2 : S.A_a n d ≤ (hZ.C_Z / hZ.c_Z) / d := by
        rw [le_div_iff₀ hd_pos, le_div_iff₀ hZ.hc_Z]
        nlinarith
      exact h2.trans (div_le_div_of_nonneg_right (le_max_right _ _) hd_pos.le)
  calc S.G_a_cell n x ≤ hZ.C_Z * S.A_a n d := hcomp.2
    _ ≤ hZ.C_Z * (max hZ.C_Z (hZ.C_Z / hZ.c_Z) / d) := mul_le_mul_of_nonneg_left hA_d hZ.hC_Z.le
    _ = (hZ.C_Z * max hZ.C_Z (hZ.C_Z / hZ.c_Z)) / d := by ring

/-- Pointwise `C_S / max(|sitePos z|_∞, a)` upper bound on `S.S_lat n halfL z` for all sites `z`. -/
private lemma S_lat_pointwise_upper (S : Phi4Setup) (hZ : ZhaoInputs S) :
    ∃ halfL₀ : ℕ, ∀ (halfL : ℕ), halfL₀ ≤ halfL →
      ∃ n₀ : ℕ, ∀ (n : ℕ), max 1 n₀ ≤ n →
        ∀ z : LatSite n halfL,
          S.S_lat n halfL z ≤
            (hZ.C_Z * max hZ.C_Z (hZ.C_Z / hZ.c_Z) + hZ.C_Z ^ 2 / (2 * hZ.c_Z)) /
              max (supNorm (sitePos n halfL z)) (mesh n) := by
  obtain ⟨halfL₀, htc⟩ := torus_comp_sitePos S hZ
  refine ⟨halfL₀, fun halfL hL => ?_⟩
  obtain ⟨n₀, hn₀⟩ := htc halfL hL
  refine ⟨n₀, fun n hn z => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  obtain ⟨_, hinner, houter⟩ := hn₀ n hn
  set L : ℝ := (evenSide halfL : ℝ)
  set d : ℝ := max (supNorm (sitePos n halfL z)) (mesh n)
  have hd_pos : 0 < d := lt_of_lt_of_le (mesh_pos n) (le_max_right _ _)
  have hL2 : (2 : ℝ) ≤ L := by unfold L evenSide; push_cast; linarith
  have hd_le_halfL : d ≤ L / 2 :=
    max_le (sitePos_supNorm_le n halfL z) (by linarith [mesh_le_half hn1])
  have hAL_le : hZ.C_Z * S.A_a n L ≤ (hZ.C_Z ^ 2 / (2 * hZ.c_Z)) / d := by
    have hm1 : mesh n ≤ 1 := mesh_le_one n
    have hA1 : S.A_a n 1 ≤ hZ.C_Z := by
      simpa using ((hZ.comp n hn1).2 1 hm1 le_rfl).2
    obtain ⟨hAL_pos, hrough_lo, _⟩ := hZ.rough n hn1 1 L hm1 (by linarith)
    rw [div_one] at hrough_lo
    have h1 : hZ.c_Z * L * S.A_a n L ≤ S.A_a n 1 := (le_div_iff₀ hAL_pos).mp hrough_lo
    have h2 : S.A_a n L ≤ hZ.C_Z / (hZ.c_Z * L) := by
      rw [le_div_iff₀ (by have := hZ.hc_Z; positivity)]
      nlinarith
    have hinv : 1 / L ≤ (1 / 2) / d := by
      rw [div_le_div_iff₀ (by linarith) hd_pos]
      linarith
    calc hZ.C_Z * S.A_a n L
        ≤ hZ.C_Z * (hZ.C_Z / (hZ.c_Z * L)) := mul_le_mul_of_nonneg_left h2 hZ.hC_Z.le
      _ = (hZ.C_Z ^ 2 / hZ.c_Z) * (1 / L) := by ring
      _ ≤ (hZ.C_Z ^ 2 / hZ.c_Z) * ((1 / 2) / d) :=
          mul_le_mul_of_nonneg_left hinv (by have := hZ.hc_Z; have := hZ.hC_Z; positivity)
      _ = (hZ.C_Z ^ 2 / (2 * hZ.c_Z)) / d := by ring
  rw [add_div]
  by_cases hz : supNorm (sitePos n halfL z) ≤ L / 10
  · have h1 := (abs_le.mp (hinner z hz)).2
    have hG := G_a_cell_inv_upper S hZ n hn1 (sitePos n halfL z)
    linarith
  · push Not at hz
    have h1 := houter z hz
    have hpos : 0 ≤ (hZ.C_Z * max hZ.C_Z (hZ.C_Z / hZ.c_Z)) / d := by
      have := hZ.hc_Z; have := hZ.hC_Z
      have : 0 ≤ max hZ.C_Z (hZ.C_Z / hZ.c_Z) := le_trans hZ.hC_Z.le (le_max_left _ _)
      positivity
    linarith

private lemma integrable_exp_neg_latticeAction_quad_local (n halfL : ℕ) (lam b c_quad : ℝ)
    (hlam : 0 < lam) :
    Integrable
      (fun φ : LatSite n halfL → ℝ =>
        Real.exp (-(latticeAction n halfL lam b φ +
          (c_quad / 2) * (mesh n) ^ 3 * ∑ x, (φ x) ^ 2))) volume := by
  have ha : 0 < mesh n := mesh_pos n
  let α : ℝ := (mesh n) ^ 3 * (lam / 2)
  have hα : 0 < α := by positivity
  let C : ℝ := (Fintype.card (LatSite n halfL) : ℝ) *
    ((mesh n) ^ 3 * (lam / 2 + (b + c_quad) ^ 2 / (2 * lam)))
  have hexp_abs : Integrable (fun t : ℝ => Real.exp (-α * |t|)) volume := by
    have h1 : IntegrableOn (fun t : ℝ => Real.exp (-α * t)) (Ioi 0) volume := by
      simpa [neg_mul] using integrableOn_exp_mul_Ioi (show -α < 0 by linarith) 0
    have h2 : IntegrableOn (fun t : ℝ => Real.exp (α * t)) (Iic 0) volume :=
      integrableOn_exp_mul_Iic hα 0
    have h1' : IntegrableOn (fun t : ℝ => Real.exp (-α * |t|)) (Ioi 0) volume :=
      h1.congr_fun (fun t ht => by rw [abs_of_pos ht]) measurableSet_Ioi
    have h2' : IntegrableOn (fun t : ℝ => Real.exp (-α * |t|)) (Iic 0) volume :=
      h2.congr_fun (fun t ht => by rw [abs_of_nonpos ht]; ring_nf) measurableSet_Iic
    rw [← integrableOn_univ, ← Iic_union_Ioi]
    exact h2'.union h1'
  have hprod : Integrable (fun φ : LatSite n halfL → ℝ => ∏ x, Real.exp (-α * |φ x|)) volume :=
    Integrable.fintype_prod fun _ => hexp_abs
  refine (hprod.const_mul (Real.exp C)).mono' ?_ (Eventually.of_forall fun φ => ?_)
  · have hcont : Continuous (fun φ : LatSite n halfL → ℝ =>
        Real.exp (-(latticeAction n halfL lam b φ +
          (c_quad / 2) * (mesh n) ^ 3 * ∑ x, (φ x) ^ 2))) := by
      unfold latticeAction; fun_prop
    exact hcont.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hquart : ∀ t : ℝ,
        (lam / 2) * |t| - (lam / 2 + (b + c_quad) ^ 2 / (2 * lam)) ≤
          lam * t ^ 4 + ((b + c_quad) / 2) * t ^ 2 := fun t => by
      have hsq : 0 ≤ (lam / 2) * (t ^ 2 + (b + c_quad) / (2 * lam)) ^ 2 := by positivity
      have h4 : |t| - 1 ≤ t ^ 4 := by
        rcases le_total |t| 1 with h | h
        · have h0 : 0 ≤ t ^ 4 := by positivity
          linarith
        · have hsq1 : |t| ≤ |t| ^ 2 := by nlinarith
          have hsq2 : |t| ^ 2 ≤ |t| ^ 4 := by nlinarith
          have habs4 : |t| ^ 4 = t ^ 4 := by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
          linarith
      have hsplit : lam * t ^ 4 + ((b + c_quad) / 2) * t ^ 2 =
          (lam / 2) * t ^ 4 + ((lam / 2) * (t ^ 2 + (b + c_quad) / (2 * lam)) ^ 2 -
            (b + c_quad) ^ 2 / (8 * lam)) := by field_simp; ring
      have h8 : (b + c_quad) ^ 2 / (8 * lam) ≤ (b + c_quad) ^ 2 / (2 * lam) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg (b + c_quad)]
      nlinarith
    have hgrad : 0 ≤ (mesh n / 2) * ∑ x : LatSite n halfL, ∑ j : Fin 3,
        (φ (siteStep n halfL x j) - φ x) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hsum_eq :
        (mesh n) ^ 3 * ∑ x : LatSite n halfL, (lam * (φ x) ^ 4 + (b / 2) * (φ x) ^ 2) +
          (c_quad / 2) * (mesh n) ^ 3 * ∑ x : LatSite n halfL, (φ x) ^ 2 =
        ∑ x : LatSite n halfL, (mesh n) ^ 3 * (lam * (φ x) ^ 4 + ((b + c_quad) / 2) * (φ x) ^ 2) := by
      rw [Finset.mul_sum, show (c_quad / 2) * (mesh n) ^ 3 = (mesh n) ^ 3 * (c_quad / 2) by ring,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    have hlb : (∑ x : LatSite n halfL, α * |φ x|) - C ≤
        latticeAction n halfL lam b φ + (c_quad / 2) * (mesh n) ^ 3 * ∑ x, (φ x) ^ 2 := by
      unfold latticeAction
      have h1 : ∑ x : LatSite n halfL, (mesh n) ^ 3 * (lam / 2 * |φ x|) =
          ∑ x : LatSite n halfL, α * |φ x| :=
        Finset.sum_congr rfl fun x _ => by dsimp [α]; ring
      have h2 : ∑ x : LatSite n halfL, (mesh n) ^ 3 * (lam / 2 * |φ x| -
            (lam / 2 + (b + c_quad) ^ 2 / (2 * lam))) =
          (∑ x : LatSite n halfL, α * |φ x|) - C := by
        rw [show (fun x => (mesh n) ^ 3 * (lam / 2 * |φ x| - (lam / 2 + (b + c_quad) ^ 2 / (2 * lam)))) =
            fun x => (mesh n) ^ 3 * (lam / 2 * |φ x|) - (mesh n) ^ 3 * (lam / 2 + (b + c_quad) ^ 2 / (2 * lam))
          by funext x; ring, Finset.sum_sub_distrib, h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have h3 : (∑ x : LatSite n halfL, α * |φ x|) - C ≤
          (mesh n) ^ 3 * ∑ x, (lam * (φ x) ^ 4 + (b / 2) * (φ x) ^ 2) +
          (c_quad / 2) * (mesh n) ^ 3 * ∑ x, (φ x) ^ 2 := by
        rw [hsum_eq, ← h2]
        exact Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (hquart (φ x)) (pow_pos ha 3).le
      linarith
    have hle : -(latticeAction n halfL lam b φ +
        (c_quad / 2) * (mesh n) ^ 3 * ∑ x, (φ x) ^ 2) ≤
        C + ∑ x : LatSite n halfL, (-α * |φ x|) := by
      simp only [neg_mul, Finset.sum_neg_distrib]; linarith
    calc Real.exp (-(latticeAction n halfL lam b φ +
            (c_quad / 2) * (mesh n) ^ 3 * ∑ x, (φ x) ^ 2))
        ≤ Real.exp (C + ∑ x : LatSite n halfL, (-α * |φ x|)) := Real.exp_le_exp.mpr hle
      _ = Real.exp C * ∏ x : LatSite n halfL, Real.exp (-α * |φ x|) := by
          rw [Real.exp_add, Real.exp_sum]

/-- Weak convergence of finite-dimensional marginals of `latticeGibbsMeasure` at `b_c(n)`
to `S.torusLaw k S.mu_c` as `n → ∞` (fixed `k ≥ k_min`), via `l2_density_convergence` and
`mesh_limit_torus`. -/
private lemma mesh_limit_torus_bc (S : Phi4Setup) (hG : Goel287Inputs S)
    (k : ℕ) (hk : hG.k_min ≤ k) (d : ℕ) (f : Fin d → RealTest)
    (hf : ∀ i, HasCompactSupport (f i : E3 → ℝ) ∧
      tsupport (f i : E3 → ℝ) ⊆ cube ((evenSide (dyadicHalf k) : ℝ) / 4))
    (Φ : BoundedContinuousFunction (Fin d → ℝ) ℝ) :
    Tendsto
      (fun n =>
        ∫ φ, Φ (fun i => latticeSmear n (dyadicHalf k) (f i) φ)
          ∂(latticeGibbsMeasure n (dyadicHalf k) S.lam (S.b_c n)))
      atTop (𝓝 (∫ ξ, Φ (fun i => ξ (f i)) ∂(S.torusLaw k S.mu_c).toMeasure)) := by
  set hL := dyadicHalf k
  have hmc := hG.mesh_limit_torus k hk S.mu_c d f hf Φ
  have hl2 := hG.l2_density_convergence k hk
  have hdiff : Tendsto
      (fun n =>
        (∫ φ, Φ (fun i => latticeSmear n hL (f i) φ)
          ∂(latticeGibbsMeasure n hL S.lam (S.b_c n))) -
        (∫ φ, Φ (fun i => latticeSmear n hL (f i) φ)
          ∂(latticeGibbsMeasure n hL S.lam (1 + S.mu_c + S.B_a n))))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let M : ℝ := ‖Φ‖ + 1
    have hM : 0 < M := by positivity
    let δ : ℝ := ε / (2 * M)
    have hδ : 0 < δ := by positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hl2 (2 * ε * δ / M) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    set μ_c := latticeGibbsMeasure n hL S.lam (1 + S.mu_c + S.B_a n)
    set μ_d := latticeGibbsMeasure n hL S.lam (S.b_c n)
    have : IsProbabilityMeasure μ_c :=
      latticeGibbsMeasure_isProbabilityMeasure n hL S.lam (1 + S.mu_c + S.B_a n) S.hlam
    set Z_d := (latticePartition n hL S.lam (S.b_c n)).toReal
    set Z_c := (latticePartition n hL S.lam (1 + S.mu_c + S.B_a n)).toReal
    obtain ⟨hZd_pos, hZd_top⟩ := latticePartition_pos_and_ne_top n hL S.lam (S.b_c n) S.hlam
    obtain ⟨hZc_pos, hZc_top⟩ :=
      latticePartition_pos_and_ne_top n hL S.lam (1 + S.mu_c + S.B_a n) S.hlam
    have hZdR : 0 < Z_d := ENNReal.toReal_pos hZd_pos.ne' hZd_top
    have hZcR : 0 < Z_c := ENNReal.toReal_pos hZc_pos.ne' hZc_top
    let ρ (φ : LatSite n hL → ℝ) : ℝ :=
      (Z_c / Z_d) * Real.exp (-((S.d_a n - S.mu_c) / 2) * (mesh n) ^ 3 * ∑ x, (φ x) ^ 2)
    let G_n (φ : LatSite n hL → ℝ) : ℝ := Φ (fun i => latticeSmear n hL (f i) φ)
    have hG_cont : Continuous G_n := by
      have hsm : Continuous (fun φ : LatSite n hL → ℝ => fun i => latticeSmear n hL (f i) φ) :=
        continuous_pi fun i => by unfold latticeSmear; fun_prop
      exact Φ.continuous.comp hsm
    have hG_bdd : ∀ φ, |G_n φ| ≤ M := fun φ => by
      have h1 := Φ.norm_coe_le_norm (fun i => latticeSmear n hL (f i) φ)
      rw [Real.norm_eq_abs] at h1
      dsimp [M]; linarith
    have hρ_cont : Continuous ρ := by dsimp [ρ]; fun_prop
    have hact_diff : ∀ φ : LatSite n hL → ℝ,
        -latticeAction n hL S.lam (S.b_c n) φ =
        -((S.d_a n - S.mu_c) / 2) * (mesh n) ^ 3 * ∑ x, (φ x) ^ 2 +
          (-latticeAction n hL S.lam (1 + S.mu_c + S.B_a n) φ) := fun φ => by
      unfold latticeAction Phi4Setup.d_a
      have hsum : (mesh n) ^ 3 * ∑ x : LatSite n hL, (S.lam * (φ x) ^ 4 + (S.b_c n / 2) * (φ x) ^ 2) -
          (mesh n) ^ 3 * ∑ x : LatSite n hL, (S.lam * (φ x) ^ 4 + ((1 + S.mu_c + S.B_a n) / 2) * (φ x) ^ 2) =
          ((S.b_c n - 1 - S.B_a n - S.mu_c) / 2) * (mesh n) ^ 3 * ∑ x : LatSite n hL, (φ x) ^ 2 := by
        rw [← mul_sub, ← Finset.sum_sub_distrib,
          show ((S.b_c n - 1 - S.B_a n - S.mu_c) / 2) * (mesh n) ^ 3 =
            (mesh n) ^ 3 * ((S.b_c n - 1 - S.B_a n - S.mu_c) / 2) by ring,
          Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      linarith
    have hwd_eq : ∀ (b : ℝ) (F : (LatSite n hL → ℝ) → ℝ),
        ∫ φ, F φ ∂(latticeGibbsMeasure n hL S.lam b) =
        (latticePartition n hL S.lam b).toReal⁻¹ *
          ∫ φ, F φ * Real.exp (-latticeAction n hL S.lam b φ) ∂volume := by
      intro b F
      have hw_meas : Measurable (latticeWeight n hL S.lam b) :=
        ENNReal.measurable_ofReal.comp
          ((Real.continuous_exp.comp (by unfold latticeAction; fun_prop : Continuous fun φ => -latticeAction n hL S.lam b φ)).measurable)
      unfold latticeGibbsMeasure
      rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
        integral_withDensity_eq_integral_toReal_smul hw_meas
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      congr 1; refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
      simp [latticeWeight, ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm]
    have hint_eq : ∫ φ, G_n φ ∂μ_d = ∫ φ, G_n φ * ρ φ ∂μ_c := by
      rw [hwd_eq (S.b_c n) G_n, hwd_eq (1 + S.mu_c + S.B_a n) (fun φ => G_n φ * ρ φ)]
      change Z_d⁻¹ * ∫ φ, G_n φ * Real.exp (-latticeAction n hL S.lam (S.b_c n) φ) ∂volume =
        Z_c⁻¹ * ∫ φ, G_n φ * ρ φ * Real.exp (-latticeAction n hL S.lam (1 + S.mu_c + S.B_a n) φ) ∂volume
      have hfun : (fun φ => G_n φ * ρ φ * Real.exp (-latticeAction n hL S.lam (1 + S.mu_c + S.B_a n) φ)) =
          fun φ => (Z_c / Z_d) * (G_n φ * Real.exp (-latticeAction n hL S.lam (S.b_c n) φ)) := by
        funext φ
        dsimp only [ρ]
        rw [hact_diff φ, Real.exp_add]
        ring
      rw [hfun, integral_const_mul, ← mul_assoc]
      congr 1; field_simp
    have hρ2_int : Integrable (fun φ => (ρ φ) ^ 2) μ_c := by
      have hw_meas : Measurable (latticeWeight n hL S.lam (1 + S.mu_c + S.B_a n)) :=
        ENNReal.measurable_ofReal.comp
          ((Real.continuous_exp.comp (by unfold latticeAction; fun_prop : Continuous fun φ => -latticeAction n hL S.lam (1 + S.mu_c + S.B_a n) φ)).measurable)
      have hdom := integrable_exp_neg_latticeAction_quad_local n hL S.lam
        (1 + S.mu_c + S.B_a n) (2 * (S.d_a n - S.mu_c)) S.hlam
      have hwd : Integrable (fun φ => (ρ φ) ^ 2)
          (volume.withDensity (latticeWeight n hL S.lam (1 + S.mu_c + S.B_a n))) := by
        rw [integrable_withDensity_iff_integrable_smul₀' hw_meas.aemeasurable
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        refine (hdom.const_mul ((Z_c / Z_d) ^ 2)).congr (Eventually.of_forall fun φ => ?_)
        simp only [latticeWeight, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, ρ]
        rw [mul_pow, ← Real.exp_natCast_mul]
        have hexp : -((latticeAction n hL S.lam (1 + S.mu_c + S.B_a n) φ +
            2 * (S.d_a n - S.mu_c) / 2 * (mesh n) ^ 3 * ∑ x, (φ x) ^ 2)) =
          -latticeAction n hL S.lam (1 + S.mu_c + S.B_a n) φ +
            ((2 : ℕ) : ℝ) * (-((S.d_a n - S.mu_c) / 2) * (mesh n) ^ 3 * ∑ x, (φ x) ^ 2) := by
          push_cast; ring
        rw [hexp, Real.exp_add]
        ring
      unfold μ_c latticeGibbsMeasure
      exact hwd.smul_measure (ENNReal.inv_ne_top.mpr hZc_pos.ne')
    have hρ1_sq_int : Integrable (fun φ => (ρ φ - 1) ^ 2) μ_c := by
      refine ((hρ2_int.const_mul 2).add (integrable_const (2 : ℝ))).mono'
        ((hρ_cont.sub continuous_const).pow 2).aestronglyMeasurable (Eventually.of_forall fun φ => ?_)
      change |(ρ φ - 1) ^ 2| ≤ 2 * (ρ φ) ^ 2 + 2
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (ρ φ + 1)]
    have hρ1_abs_int : Integrable (fun φ => |ρ φ - 1|) μ_c := by
      refine ((integrable_const (1 : ℝ)).add hρ1_sq_int).mono'
        (hρ_cont.sub continuous_const).abs.aestronglyMeasurable (Eventually.of_forall fun φ => ?_)
      simp only [Real.norm_eq_abs, abs_abs, Pi.add_apply]
      nlinarith [sq_nonneg (|ρ φ - 1| - 1), sq_abs (ρ φ - 1)]
    have hG_int : Integrable G_n μ_c :=
      (integrable_const M).mono' hG_cont.aestronglyMeasurable
        (Eventually.of_forall fun φ => by rw [Real.norm_eq_abs]; exact hG_bdd φ)
    have hGρ_int : Integrable (fun φ => G_n φ * ρ φ) μ_c := by
      refine (((integrable_const (1 : ℝ)).add hρ1_abs_int).const_mul M).mono'
        (hG_cont.mul hρ_cont).aestronglyMeasurable (Eventually.of_forall fun φ => ?_)
      change |G_n φ * ρ φ| ≤ M * (1 + |ρ φ - 1|)
      rw [abs_mul]
      have hρ_le : |ρ φ| ≤ 1 + |ρ φ - 1| := by
        have := abs_add_le (1 : ℝ) (ρ φ - 1)
        simpa [add_sub_cancel] using this
      exact mul_le_mul (hG_bdd φ) hρ_le (abs_nonneg _) hM.le
    rw [Real.dist_eq, sub_zero, hint_eq, ← integral_sub hGρ_int hG_int]
    have hfactor : (fun φ => G_n φ * ρ φ - G_n φ) = fun φ => G_n φ * (ρ φ - 1) := by
      funext φ; ring
    rw [hfactor]
    have hlt_l2 : ∫ φ, (ρ φ - 1) ^ 2 ∂μ_c < 2 * ε * δ / M := by
      have h1 := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at h1
      exact h1
    have hpoint : ∀ φ, |ρ φ - 1| ≤ δ + (ρ φ - 1) ^ 2 / (4 * δ) := fun φ => by
      have hsub : |ρ φ - 1| - δ ≤ (ρ φ - 1) ^ 2 / (4 * δ) := by
        rw [le_div_iff₀ (show 0 < 4 * δ by positivity)]
        nlinarith [sq_nonneg (|ρ φ - 1| - 2 * δ), sq_abs (ρ φ - 1)]
      linarith
    have hGdiff_int : Integrable (fun φ => G_n φ * (ρ φ - 1)) μ_c :=
      (hGρ_int.sub hG_int).congr (Eventually.of_forall fun φ => by simp [Pi.sub_apply]; ring)
    calc |∫ φ, G_n φ * (ρ φ - 1) ∂μ_c|
        ≤ ∫ φ, |G_n φ * (ρ φ - 1)| ∂μ_c := abs_integral_le_integral_abs
      _ ≤ ∫ φ, M * |ρ φ - 1| ∂μ_c := by
          refine integral_mono hGdiff_int.abs (hρ1_abs_int.const_mul M) fun φ => ?_
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hG_bdd φ) (abs_nonneg _)
      _ = M * ∫ φ, |ρ φ - 1| ∂μ_c := integral_const_mul M _
      _ ≤ M * ∫ φ, (δ + (ρ φ - 1) ^ 2 / (4 * δ)) ∂μ_c := by
          refine mul_le_mul_of_nonneg_left
            (integral_mono hρ1_abs_int ((integrable_const δ).add (hρ1_sq_int.div_const (4 * δ))) hpoint)
            hM.le
      _ = M * (δ + (∫ φ, (ρ φ - 1) ^ 2 ∂μ_c) / (4 * δ)) := by
          rw [integral_add (integrable_const δ) (hρ1_sq_int.div_const (4 * δ)),
            integral_const, probReal_univ, one_smul, integral_div]
      _ < M * (δ + (2 * ε * δ / M) / (4 * δ)) := by
          apply mul_lt_mul_of_pos_left _ hM
          exact add_lt_add_of_le_of_lt le_rfl (div_lt_div_of_pos_right hlt_l2 (by positivity))
      _ = ε := by dsimp [δ]; field_simp; ring
  have hsum := hdiff.add hmc
  rw [zero_add] at hsum
  exact hsum.congr fun n => by ring

/-- Uniform variance bound on `latticeSmear n (dyadicHalf k) g` under `μ_bc(n, k)` for any
nonnegative compactly supported `g : RealTest`, independent of both `n` and `k`. -/
private lemma uniform_lattice_var_bound (S : Phi4Setup) (hZ : ZhaoInputs S) (hG : Goel287Inputs S)
    (g : RealTest) (hg_supp : HasCompactSupport (g : E3 → ℝ)) (hg_nn : ∀ x : E3, 0 ≤ g x) :
    ∃ (C_var : ℝ) (k₀ : ℕ), 0 < C_var ∧ hG.k_min ≤ k₀ ∧
      (∀ k, k₀ ≤ k → tsupport (g : E3 → ℝ) ⊆ cube ((evenSide (dyadicHalf k) : ℝ) / 4)) ∧
      ∀ k, k₀ ≤ k → ∃ n₀ : ℕ, ∀ n, max 1 n₀ ≤ n →
        ∫ φ, (latticeSmear n (dyadicHalf k) g φ) ^ 2
          ∂(latticeGibbsMeasure n (dyadicHalf k) S.lam (S.b_c n)) ≤ C_var := by
  obtain ⟨halfL₀, htc⟩ := torus_comp_sitePos S hZ
  obtain ⟨R₀, hR₀⟩ := hg_supp.isCompact.isBounded.subset_closedBall (0 : E3)
  let R : ℝ := max R₀ 1
  have hR1 : 1 ≤ R := le_max_right _ _
  have hg_cube : tsupport (g : E3 → ℝ) ⊆ cube R :=
    hR₀.trans ((Metric.closedBall_subset_closedBall (le_max_left R₀ 1)).trans (closedBall_subset_cube R))
  obtain ⟨M₀, hM₀⟩ := hg_supp.exists_bound_of_continuous g.continuous
  let M : ℝ := max M₀ 1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hg_le : ∀ x : E3, g x ≤ M := fun x =>
    (le_abs_self (g x)).trans ((hM₀ x).trans (le_max_left _ _))
  have hpow_top : Tendsto (fun k : ℕ => (2 : ℝ) ^ (k + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).comp (tendsto_add_atTop_nat 1)
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp (hpow_top.eventually (eventually_ge_atTop (20 * R)))
  obtain ⟨k₂, hk₂⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℝ)) (by norm_num)).eventually
      (eventually_ge_atTop ((halfL₀ : ℝ) + 1)))
  let k₀ : ℕ := max hG.k_min (max k₁ k₂)
  have hk0_L : ∀ k, k₀ ≤ k → 20 * R ≤ (evenSide (dyadicHalf k) : ℝ) := fun k hk => by
    rw [evenSide_dyadicHalf]
    exact hk₁ k (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk)
  have hk0_hL : ∀ k, k₀ ≤ k → halfL₀ ≤ dyadicHalf k := fun k hk => by
    have h1 := hk₂ k (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk)
    have h2 : halfL₀ + 1 ≤ 2 ^ k := by exact_mod_cast h1
    unfold dyadicHalf; omega
  let C_var : ℝ :=
    M ^ 2 * (2 * (R + 1)) ^ 3 *
      ((2 * R + 1) ^ 3 * (hZ.C_Z / hZ.c_Z) + hZ.C_Z * (hZ.C_Z / hZ.c_Z) * (2 * (R + 1)) ^ 3) + 1
  have hC_pos : 0 < C_var := by
    have := hZ.hc_Z; have := hZ.hC_Z; positivity
  refine ⟨C_var, k₀, hC_pos, le_max_left _ _, ?_, ?_⟩
  · intro k hk x hx
    have h1 : supNorm x ≤ R := hg_cube hx
    have hL := hk0_L k hk
    change supNorm x ≤ (evenSide (dyadicHalf k) : ℝ) / 4
    linarith
  · intro k hk
    set hL := dyadicHalf k
    set L : ℝ := (evenSide hL : ℝ)
    have hL20 : 20 * R ≤ L := hk0_L k hk
    obtain ⟨n₀, hn₀⟩ := htc hL (hk0_hL k hk)
    refine ⟨n₀, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
    obtain ⟨hSnn, hinner, _⟩ := hn₀ n hn
    have hsq_eq : (fun φ : LatSite n hL → ℝ => (latticeSmear n hL g φ) ^ 2) =
        fun φ => ((mesh n) ^ 3 * ∑ x, g (sitePos n hL x) * φ x) *
          ((mesh n) ^ 3 * ∑ y, g (sitePos n hL y) * φ y) := by
      funext φ; unfold latticeSmear; ring
    rw [hsq_eq, latticeSmear_cov_eq n hL S.lam (S.b_c n) S.hlam]
    change (mesh n) ^ 6 * ∑ x : LatSite n hL, ∑ y : LatSite n hL,
        g (sitePos n hL x) * g (sitePos n hL y) * S.S_lat n hL (x - y) ≤ C_var
    let T : Finset (LatSite n hL) :=
      Finset.univ.filter fun x => supNorm (sitePos n hL x) ≤ R
    have hzero_out : ∀ x : LatSite n hL, x ∉ T → g (sitePos n hL x) = 0 := fun x hx => by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx
      exact image_eq_zero_of_notMem_tsupport fun hmem => by
        have hle : supNorm (sitePos n hL x) ≤ R := hg_cube hmem
        linarith
    have hcard_T : (mesh n) ^ 3 * (T.card : ℝ) ≤ (2 * (R + 1)) ^ 3 := by
      have hsub : ∀ z ∈ T, latCell n hL z ⊆ cube (R + 1) := fun z hz x hx => by
        have hzR : supNorm (sitePos n hL z) ≤ R := by simpa [T] using hz
        have hd : supNorm (x - sitePos n hL z) ≤ mesh n / 2 :=
          supNorm_sub_sitePos_le_of_mem_latCellHO n hL z (latCell_subset_latCellHO n hL z hx)
        have htri : supNorm x ≤ supNorm (x - sitePos n hL z) + supNorm (sitePos n hL z) := by
          simpa [sub_add_cancel] using supNorm_add_le (x - sitePos n hL z) (sitePos n hL z)
        change supNorm x ≤ R + 1
        linarith [mesh_le_one n]
      have hvol := latCard_le_volume n hL T (cube (R + 1))
        (by rw [cube_volume (by positivity)]; exact ENNReal.ofReal_ne_top) hsub
      rwa [cube_volume (by positivity), ENNReal.toReal_ofReal (by positivity)] at hvol
    have hA1 : S.A_a n 1 ≤ hZ.C_Z := by
      simpa using ((hZ.comp n hn1).2 1 (mesh_le_one n) le_rfl).2
    have hA_le_of_ge1 : ∀ r : ℝ, 1 ≤ r → S.A_a n r ≤ hZ.C_Z / hZ.c_Z := fun r hr => by
      obtain ⟨hpos, hlo, _⟩ := hZ.rough n hn1 1 r (mesh_le_one n) hr
      rw [div_one] at hlo
      have h1 : hZ.c_Z * r * S.A_a n r ≤ S.A_a n 1 := (le_div_iff₀ hpos).mp hlo
      have hcr : hZ.c_Z ≤ hZ.c_Z * r := by
        simpa using mul_le_mul_of_nonneg_left hr hZ.hc_Z.le
      have h2 : hZ.c_Z * S.A_a n r ≤ hZ.C_Z := by
        have h3 : hZ.c_Z * S.A_a n r ≤ hZ.c_Z * r * S.A_a n r :=
          mul_le_mul_of_nonneg_right hcr hpos.le
        linarith
      rw [le_div_iff₀ hZ.hc_Z]; linarith
    have hinner_sum : ∀ x ∈ T,
        (mesh n) ^ 3 * ∑ y : LatSite n hL, g (sitePos n hL y) * S.S_lat n hL (x - y) ≤
          M * ((2 * R + 1) ^ 3 * (hZ.C_Z / hZ.c_Z) +
            hZ.C_Z * (hZ.C_Z / hZ.c_Z) * (2 * (R + 1)) ^ 3) := by
      intro x hx
      have hxR : supNorm (sitePos n hL x) ≤ R := by simpa [T] using hx
      have hsum_T : ∑ y : LatSite n hL, g (sitePos n hL y) * S.S_lat n hL (x - y) =
          ∑ y ∈ T, g (sitePos n hL y) * S.S_lat n hL (x - y) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ T) fun y _ hyT => ?_
        rw [hzero_out y hyT, zero_mul]
      rw [hsum_T]
      have hterm : ∀ y ∈ T, g (sitePos n hL y) * S.S_lat n hL (x - y) ≤
          M * (S.G_a_cell n (sitePos n hL (x - y)) + hZ.C_Z * S.A_a n L) := fun y hy => by
        have hyR : supNorm (sitePos n hL y) ≤ R := by simpa [T] using hy
        have hpos_sub : sitePos n hL (x - y) = sitePos n hL x - sitePos n hL y :=
          sitePos_sub n hL x y (by linarith) (by linarith)
        have hsup_sub : supNorm (sitePos n hL (x - y)) ≤ 2 * R := by
          rw [hpos_sub]; exact (supNorm_sub_le _ _).trans (by linarith)
        have hS_le : S.S_lat n hL (x - y) ≤ S.G_a_cell n (sitePos n hL (x - y)) + hZ.C_Z * S.A_a n L :=
          by linarith [(abs_le.mp (hinner (x - y) (by linarith))).2]
        exact mul_le_mul (hg_le _) hS_le (hSnn _) hMpos.le
      have hstep1 : (mesh n) ^ 3 * ∑ y ∈ T, g (sitePos n hL y) * S.S_lat n hL (x - y) ≤
          M * ((mesh n) ^ 3 * ∑ y ∈ T, S.G_a_cell n (sitePos n hL (x - y)) +
            hZ.C_Z * S.A_a n L * ((mesh n) ^ 3 * (T.card : ℝ))) := by
        have h1 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (pow_pos (mesh_pos n) 3).le
        refine h1.trans_eq ?_
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        ring
      let Tdiff : Finset (LatSite n hL) := T.image (fun y => x - y)
      have hinj : Function.Injective (fun y : LatSite n hL => x - y) := fun y₁ y₂ h => by
        have := congrArg (fun u => x - u) h; simpa using this
      have hGsum_eq : ∑ y ∈ T, S.G_a_cell n (sitePos n hL (x - y)) =
          ∑ z ∈ Tdiff, S.G_a_cell n (sitePos n hL z) :=
        (Finset.sum_image (f := fun z => S.G_a_cell n (sitePos n hL z))
          fun y₁ _ y₂ _ h => hinj h).symm
      have hGsum_le : (mesh n) ^ 3 * ∑ z ∈ Tdiff, S.G_a_cell n (sitePos n hL z) ≤
          (2 * R + 1) ^ 3 * (hZ.C_Z / hZ.c_Z) := by
        have hsub : ∀ z ∈ Tdiff, latCell n hL z ⊆ cube (2 * R + 1) := fun z hz p hp => by
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
          have hyR : supNorm (sitePos n hL y) ≤ R := by simpa [T] using hy
          have hpos_sub : sitePos n hL (x - y) = sitePos n hL x - sitePos n hL y :=
            sitePos_sub n hL x y (by linarith) (by linarith)
          have hsup_sub : supNorm (sitePos n hL (x - y)) ≤ 2 * R := by
            rw [hpos_sub]; exact (supNorm_sub_le _ _).trans (by linarith)
          have hd : supNorm (p - sitePos n hL (x - y)) ≤ mesh n / 2 :=
            supNorm_sub_sitePos_le_of_mem_latCellHO n hL (x - y) (latCell_subset_latCellHO _ _ _ hp)
          have htri : supNorm p ≤ supNorm (p - sitePos n hL (x - y)) + supNorm (sitePos n hL (x - y)) := by
            simpa [sub_add_cancel] using supNorm_add_le (p - sitePos n hL (x - y)) (sitePos n hL (x - y))
          change supNorm p ≤ 2 * R + 1
          linarith [mesh_le_one n]
        have hInt := latSum_le_setIntegral n hL Tdiff (fun z => S.G_a_cell n (sitePos n hL z))
          (S.G_a_cell n) (cube (2 * R + 1)) (cube_measurableSet _)
          (G_a_cell_integrableOn_cube S hZ n hn1 (2 * R + 1) (by positivity)).1
          (fun p _ => (G_a_cell_nonneg_and_bdd S hZ n hn1 p).1)
          hsub (fun z _ p hp => (cellFillInt_eq_on_latCell S n hL z hp).ge)
        have hInt_eq : ∫ p in cube (2 * R + 1), S.G_a_cell n p =
            (2 * R + 1) ^ 3 * S.A_a n (2 * R + 1) := by
          unfold Phi4Setup.A_a cubeAverage
          have hpos : 0 < 2 * R + 1 := by positivity
          rw [← mul_assoc, ← Real.rpow_natCast (2 * R + 1) 3, ← Real.rpow_add hpos]
          norm_num
        rw [hInt_eq] at hInt
        exact hInt.trans (mul_le_mul_of_nonneg_left (hA_le_of_ge1 (2 * R + 1) (by linarith)) (by positivity))
      have hAL_le : S.A_a n L ≤ hZ.C_Z / hZ.c_Z := hA_le_of_ge1 L (by linarith)
      have hAL_nn : 0 ≤ S.A_a n L := (hZ.rough n hn1 1 L (mesh_le_one n) (by linarith)).1.le
      calc (mesh n) ^ 3 * ∑ y ∈ T, g (sitePos n hL y) * S.S_lat n hL (x - y)
          ≤ M * ((mesh n) ^ 3 * ∑ z ∈ Tdiff, S.G_a_cell n (sitePos n hL z) +
              hZ.C_Z * S.A_a n L * ((mesh n) ^ 3 * (T.card : ℝ))) := by rwa [← hGsum_eq]
        _ ≤ M * ((2 * R + 1) ^ 3 * (hZ.C_Z / hZ.c_Z) +
              hZ.C_Z * (hZ.C_Z / hZ.c_Z) * (2 * (R + 1)) ^ 3) := by
            apply mul_le_mul_of_nonneg_left _ hMpos.le
            refine add_le_add hGsum_le ?_
            exact mul_le_mul (mul_le_mul_of_nonneg_left hAL_le hZ.hC_Z.le) hcard_T
              (mul_nonneg (pow_nonneg (mesh_pos n).le 3) (Nat.cast_nonneg _))
              (by have := hZ.hc_Z; have := hZ.hC_Z; positivity)
    have houter_eq : (mesh n) ^ 6 * ∑ x : LatSite n hL, ∑ y : LatSite n hL,
        g (sitePos n hL x) * g (sitePos n hL y) * S.S_lat n hL (x - y) =
        (mesh n) ^ 3 * ∑ x ∈ T, g (sitePos n hL x) *
          ((mesh n) ^ 3 * ∑ y : LatSite n hL, g (sitePos n hL y) * S.S_lat n hL (x - y)) := by
      have hsub : ∑ x : LatSite n hL, ∑ y : LatSite n hL,
            g (sitePos n hL x) * g (sitePos n hL y) * S.S_lat n hL (x - y) =
          ∑ x ∈ T, g (sitePos n hL x) *
            ∑ y : LatSite n hL, g (sitePos n hL y) * S.S_lat n hL (x - y) := by
        rw [← Finset.sum_subset (Finset.subset_univ T) (fun x _ hxT => by
          rw [hzero_out x hxT]; simp)]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [hsub]
      simp_rw [← mul_assoc, mul_comm (g _) ((mesh n) ^ 3), mul_assoc, ← Finset.mul_sum]
      ring
    rw [houter_eq]
    let B : ℝ := M * ((2 * R + 1) ^ 3 * (hZ.C_Z / hZ.c_Z) +
      hZ.C_Z * (hZ.C_Z / hZ.c_Z) * (2 * (R + 1)) ^ 3)
    have hB_nn : 0 ≤ B := by dsimp [B]; have := hZ.hc_Z; have := hZ.hC_Z; positivity
    calc (mesh n) ^ 3 * ∑ x ∈ T, g (sitePos n hL x) *
            ((mesh n) ^ 3 * ∑ y : LatSite n hL, g (sitePos n hL y) * S.S_lat n hL (x - y))
        ≤ (mesh n) ^ 3 * ∑ x ∈ T, M * B := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x hx => ?_) (pow_pos (mesh_pos n) 3).le
          exact mul_le_mul (hg_le _) (hinner_sum x hx)
            (mul_nonneg (pow_pos (mesh_pos n) 3).le
              (Finset.sum_nonneg fun y _ => mul_nonneg (hg_nn _) (hSnn _)))
            hMpos.le
      _ = ((mesh n) ^ 3 * (T.card : ℝ)) * (M * B) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (2 * (R + 1)) ^ 3 * (M * B) := mul_le_mul_of_nonneg_right hcard_T (by positivity)
      _ ≤ C_var := by dsimp [C_var, B]; linarith

/-- Elementary pointwise bound for `m ≥ 1`: `(∏ i : Fin m, x i)² ≤ ∑ i : Fin m, (x i)^(2 * m)`. -/
private lemma prod_sq_le_sum_pow {m : ℕ} (hm : 1 ≤ m) (x : Fin m → ℝ) :
    (∏ i : Fin m, x i) ^ 2 ≤ ∑ i : Fin m, (x i) ^ (2 * m) := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => |x i|) hne
  have h1 : (∏ i : Fin m, x i) ^ 2 = ∏ i : Fin m, |x i| ^ 2 := by
    rw [← Finset.prod_pow]; refine Finset.prod_congr rfl fun i _ => (sq_abs (x i)).symm
  have h2 : ∀ s : Finset (Fin m), ∏ i ∈ s, |x i| ^ 2 ≤ ∏ _ ∈ s, |x i₀| ^ 2 := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hi₀ a (Finset.mem_univ a)) 2)
        ih (Finset.prod_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  have h3 : ∏ _ : Fin m, |x i₀| ^ 2 = (x i₀) ^ (2 * m) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, pow_mul, sq_abs, ← pow_mul]
  have h4 : (x i₀) ^ (2 * m) ≤ ∑ i : Fin m, (x i) ^ (2 * m) :=
    Finset.single_le_sum (f := fun i => (x i) ^ (2 * m))
      (fun i _ => by rw [pow_mul]; positivity) (Finset.mem_univ i₀)
  linarith [h2 Finset.univ]

private lemma integrable_sum_local {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Finset ι} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr (Eventually.of_forall fun x => by simp [Finset.sum_insert ha])

private lemma integral_sum_local {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Finset ι} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := integrable_sum_local fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add h1 h2, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Two-stage convergence of product moments of nonnegative compactly supported tests:
Stage 1 (`n → ∞` at fixed large `k`): `E_{μ_bc(n,k)}[∏ Z_i] → E_{T_{L,μ_c}}[∏ ξ(f_i)]`.
Stage 2 (`k → ∞`): `E_{T_{L,μ_c}}[∏ ξ(f_i)] → E_{criticalLaw}[∏ ξ(f_i)]`. -/
private lemma two_stage_prod_moment_tendsto (S : Phi4Setup)
    (hZ : ZhaoInputs S) (hH : HuangInputs S) (hG : Goel287Inputs S)
    {m : ℕ} (hm : 1 ≤ m) (f : Fin m → RealTest)
    (hsupp : ∀ i, HasCompactSupport (f i : E3 → ℝ))
    (hnn : ∀ i x, 0 ≤ f i x) :
    ∃ k₀ : ℕ, hG.k_min ≤ k₀ ∧
      (∀ k, k₀ ≤ k →
        Tendsto
          (fun n => ∫ φ, (∏ i : Fin m, latticeSmear n (dyadicHalf k) (f i) φ)
            ∂(latticeGibbsMeasure n (dyadicHalf k) S.lam (S.b_c n)))
          atTop (𝓝 (∫ ξ, (∏ i : Fin m, ξ (f i)) ∂(S.torusLaw k S.mu_c).toMeasure))) ∧
      Tendsto
        (fun k => ∫ ξ, (∏ i : Fin m, ξ (f i)) ∂(S.torusLaw k S.mu_c).toMeasure)
        atTop (𝓝 (∫ ξ, (∏ i : Fin m, ξ (f i)) ∂S.criticalLaw.toMeasure)) := by
  have hex : ∀ i : Fin m,
      ∃ (C_var : ℝ) (k_i : ℕ), 0 < C_var ∧ hG.k_min ≤ k_i ∧
        (∀ k, k_i ≤ k → tsupport (f i : E3 → ℝ) ⊆ cube ((evenSide (dyadicHalf k) : ℝ) / 4)) ∧
        ∀ k, k_i ≤ k → ∃ n₀ : ℕ, ∀ n, max 1 n₀ ≤ n →
          ∫ φ, (latticeSmear n (dyadicHalf k) (f i) φ) ^ 2
            ∂(latticeGibbsMeasure n (dyadicHalf k) S.lam (S.b_c n)) ≤ C_var :=
    fun i => uniform_lattice_var_bound S hZ hG (f i) (hsupp i) (hnn i)
  choose C_var k_i hC_pos hk_min hk_sub hvar_bdd using hex
  let k₀ : ℕ := Finset.univ.sup (fun i => k_i i)
  have hk₀_ge : ∀ i, k_i i ≤ k₀ := fun i => Finset.le_sup (Finset.mem_univ i)
  have hk₀_min : hG.k_min ≤ k₀ := le_trans (hk_min ⟨0, hm⟩) (hk₀_ge ⟨0, hm⟩)
  let C_prod : ℝ := ∑ i : Fin m, (Nat.doubleFactorial (2 * m - 1) : ℝ) * (C_var i) ^ m
  have hC_prod_nn : 0 ≤ C_prod := Finset.sum_nonneg fun i _ =>
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hC_pos i).le m)
  let liftBCF (Ψ : BoundedContinuousFunction ℝ ℝ) : BoundedContinuousFunction (Fin m → ℝ) ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun v => Ψ (∏ i : Fin m, v i), by fun_prop⟩
      (2 * ‖Ψ‖) (fun v w => by
        change dist (Ψ (∏ i, v i)) (Ψ (∏ i, w i)) ≤ 2 * ‖Ψ‖
        rw [Real.dist_eq]
        have h1 := Ψ.norm_coe_le_norm (∏ i, v i)
        have h2 := Ψ.norm_coe_le_norm (∏ i, w i)
        rw [Real.norm_eq_abs] at h1 h2
        have := abs_sub (Ψ (∏ i, v i)) (Ψ (∏ i, w i))
        linarith)
  have hY_cont : Continuous (fun ξ : TemperedField => ∏ i : Fin m, ξ (f i)) := by
    have hcoord : ∀ i : Fin m, Continuous (fun ξ : TemperedField => ξ (f i)) :=
      fun i => continuous_eval_const (f i)
    fun_prop
  -- Stage 1 for each k ≥ k₀: get integrability of t², uniform L² bound on μ_tor, AND convergence
  have hstage1 : ∀ k, k₀ ≤ k →
      Integrable (fun t : ℝ => t ^ 2)
        ((S.torusLaw k S.mu_c).toMeasure.map (fun ξ : TemperedField => ∏ i : Fin m, ξ (f i))) ∧
      (∫ t : ℝ, t ^ 2 ∂((S.torusLaw k S.mu_c).toMeasure.map (fun ξ : TemperedField => ∏ i : Fin m, ξ (f i))) ≤ C_prod) ∧
      Tendsto
        (fun n => ∫ φ, (∏ i : Fin m, latticeSmear n (dyadicHalf k) (f i) φ)
          ∂(latticeGibbsMeasure n (dyadicHalf k) S.lam (S.b_c n)))
        atTop (𝓝 (∫ ξ, (∏ i : Fin m, ξ (f i)) ∂(S.torusLaw k S.mu_c).toMeasure)) := by
    intro k hk
    set hL := dyadicHalf k
    have hki : ∀ i, k_i i ≤ k := fun i => le_trans (hk₀_ge i) hk
    choose n_i hn_i using fun i => hvar_bdd i k (hki i)
    let N₀ : ℕ := max 1 (Finset.univ.sup fun i => n_i i)
    have hN₀_ge : ∀ i, max 1 (n_i i) ≤ N₀ := fun i =>
      max_le (le_max_left _ _) (le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_right _ _))
    let Y_lat (n : ℕ) (φ : LatSite n hL → ℝ) : ℝ :=
      ∏ i : Fin m, latticeSmear n hL (f i) φ
    have hY_lat_cont : ∀ n, Continuous (Y_lat n) := fun n => by
      have hc : ∀ i : Fin m, Continuous (fun φ : LatSite n hL → ℝ => latticeSmear n hL (f i) φ) :=
        fun i => by unfold latticeSmear; fun_prop
      dsimp only [Y_lat]; fun_prop
    let μ_lat (j : ℕ) : Measure ℝ :=
      (latticeGibbsMeasure (j + N₀) hL S.lam (S.b_c (j + N₀))).map (Y_lat (j + N₀))
    let μ_tor : Measure ℝ :=
      (S.torusLaw k S.mu_c).toMeasure.map (fun ξ : TemperedField => ∏ i : Fin m, ξ (f i))
    have : ∀ j, IsProbabilityMeasure (μ_lat j) := fun j => by
      have := latticeGibbsMeasure_isProbabilityMeasure (j + N₀) hL S.lam (S.b_c (j + N₀)) S.hlam
      exact ⟨by
        rw [Measure.map_apply (hY_lat_cont (j + N₀)).measurable MeasurableSet.univ,
          Set.preimage_univ, measure_univ]⟩
    have : IsProbabilityMeasure μ_tor :=
      ⟨by rw [Measure.map_apply hY_cont.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hL2_int : ∀ j, Integrable (fun t : ℝ => t ^ 2) (μ_lat j) := fun j => by
      rw [integrable_map_measure (continuous_pow 2).aestronglyMeasurable
        (hY_lat_cont (j + N₀)).measurable.aemeasurable]
      have hprod_eq : ((fun a : ℝ => a ^ 2) ∘ Y_lat (j + N₀)) =
          fun φ => ∏ p : Fin (m + m),
            ((mesh (j + N₀)) ^ 3 * ∑ x,
              f (if h : p.1 < m then ⟨p.1, h⟩ else ⟨p.1 - m, by omega⟩) (sitePos (j + N₀) hL x) * φ x) := by
        funext φ
        simp only [Function.comp_apply, Y_lat, latticeSmear]
        rw [sq, Fin.prod_univ_add]
        congr 1
        · refine Finset.prod_congr rfl fun i _ => ?_
          simp [i.isLt]
        · refine Finset.prod_congr rfl fun i _ => ?_
          simp
      rw [hprod_eq]
      exact latticeGibbsMeasure_integrable_smear_prod (j + N₀) hL S.lam (S.b_c (j + N₀)) S.hlam _
    have hL2_bdd : ∀ j, ∫ t : ℝ, t ^ 2 ∂(μ_lat j) ≤ C_prod := fun j => by
      set n := j + N₀
      have hn1 : 1 ≤ n := le_trans (le_max_left _ _) (Nat.le_add_left N₀ j)
      rw [integral_map (hY_lat_cont n).measurable.aemeasurable (continuous_pow 2).aestronglyMeasurable]
      have hterm_int : ∀ i : Fin m,
          Integrable (fun φ : LatSite n hL → ℝ => (latticeSmear n hL (f i) φ) ^ (2 * m))
            (latticeGibbsMeasure n hL S.lam (S.b_c n)) := fun i => by
        have heq : (fun φ : LatSite n hL → ℝ => (latticeSmear n hL (f i) φ) ^ (2 * m)) =
            fun φ => ∏ _ : Fin (2 * m), ((mesh n) ^ 3 * ∑ x, f i (sitePos n hL x) * φ x) := by
          funext φ; simp [latticeSmear]
        rw [heq]
        exact latticeGibbsMeasure_integrable_smear_prod n hL S.lam (S.b_c n) S.hlam _
      have hsum_int : Integrable (fun φ : LatSite n hL → ℝ => ∑ i : Fin m, (latticeSmear n hL (f i) φ) ^ (2 * m))
          (latticeGibbsMeasure n hL S.lam (S.b_c n)) :=
        integrable_sum_local fun i _ => hterm_int i
      have hY2_int : Integrable (fun φ : LatSite n hL → ℝ => (Y_lat n φ) ^ 2)
          (latticeGibbsMeasure n hL S.lam (S.b_c n)) := by
        have := hL2_int j
        rwa [integrable_map_measure (continuous_pow 2).aestronglyMeasurable
          (hY_lat_cont n).measurable.aemeasurable] at this
      have h1 : ∫ φ, (Y_lat n φ) ^ 2 ∂(latticeGibbsMeasure n hL S.lam (S.b_c n)) ≤
          ∫ φ, (∑ i : Fin m, (latticeSmear n hL (f i) φ) ^ (2 * m))
            ∂(latticeGibbsMeasure n hL S.lam (S.b_c n)) :=
        integral_mono hY2_int hsum_int
          (fun φ => prod_sq_le_sum_pow hm fun i => latticeSmear n hL (f i) φ)
      rw [integral_sum_local fun i _ => hterm_int i] at h1
      refine h1.trans (Finset.sum_le_sum fun i _ => ?_)
      have hwick := hH.wick_even n hL hn1 (S.b_c n) m (fun x => f i (sitePos n hL x)) (fun x => hnn i _)
      dsimp only at hwick
      have hvar := hn_i i n (le_trans (hN₀_ge i) (Nat.le_add_left N₀ j))
      calc ∫ φ, (latticeSmear n hL (f i) φ) ^ (2 * m) ∂(latticeGibbsMeasure n hL S.lam (S.b_c n))
          ≤ (Nat.doubleFactorial (2 * m - 1) : ℝ) *
              (∫ φ, (latticeSmear n hL (f i) φ) ^ 2 ∂(latticeGibbsMeasure n hL S.lam (S.b_c n))) ^ m := hwick
        _ ≤ (Nat.doubleFactorial (2 * m - 1) : ℝ) * (C_var i) ^ m := by
            refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (integral_nonneg fun _ => sq_nonneg _) hvar m)
              (Nat.cast_nonneg _)
    have hweak : ∀ Ψ : BoundedContinuousFunction ℝ ℝ,
        Tendsto (fun j => ∫ t : ℝ, Ψ t ∂(μ_lat j)) atTop (𝓝 (∫ t : ℝ, Ψ t ∂μ_tor)) := fun Ψ => by
      have hbase := mesh_limit_torus_bc S hG k (le_trans hk₀_min hk) m f
        (fun i => ⟨hsupp i, hk_sub i k (hki i)⟩) (liftBCF Ψ)
      have hshift := hbase.comp (tendsto_add_atTop_nat N₀)
      have hL : ∀ j, ∫ t : ℝ, Ψ t ∂(μ_lat j) =
          ∫ φ, liftBCF Ψ (fun i => latticeSmear (j + N₀) hL (f i) φ)
            ∂(latticeGibbsMeasure (j + N₀) hL S.lam (S.b_c (j + N₀))) := fun j =>
        integral_map (hY_lat_cont (j + N₀)).measurable.aemeasurable Ψ.continuous.aestronglyMeasurable
      have hR : ∫ t : ℝ, Ψ t ∂μ_tor =
          ∫ ξ, liftBCF Ψ (fun i => ξ (f i)) ∂(S.torusLaw k S.mu_c).toMeasure :=
        integral_map hY_cont.measurable.aemeasurable Ψ.continuous.aestronglyMeasurable
      simp_rw [hL, hR]
      exact hshift
    obtain ⟨_, hI2_tor, hL2_tor, htend_shift⟩ :=
      tendsto_integral_of_uniform_L2 (Ω := ℝ) (μ_n := μ_lat) (μ := μ_tor)
        (X_n := fun _ => id) (X := id) hC_prod_nn
        (fun _ => measurable_id) measurable_id hL2_int hL2_bdd hweak
    have htend_shift' : Tendsto
        (fun j => ∫ φ, Y_lat (j + N₀) φ ∂(latticeGibbsMeasure (j + N₀) hL S.lam (S.b_c (j + N₀))))
        atTop (𝓝 (∫ ξ, (∏ i : Fin m, ξ (f i)) ∂(S.torusLaw k S.mu_c).toMeasure)) := by
      have hL : ∀ j, ∫ t : ℝ, t ∂(μ_lat j) =
          ∫ φ, Y_lat (j + N₀) φ ∂(latticeGibbsMeasure (j + N₀) hL S.lam (S.b_c (j + N₀))) := fun j =>
        integral_map (hY_lat_cont (j + N₀)).measurable.aemeasurable continuous_id.aestronglyMeasurable
      have hR : ∫ t : ℝ, t ∂μ_tor =
          ∫ ξ, (∏ i : Fin m, ξ (f i)) ∂(S.torusLaw k S.mu_c).toMeasure :=
        integral_map hY_cont.measurable.aemeasurable continuous_id.aestronglyMeasurable
      simpa [id, hL, hR] using htend_shift
    exact ⟨hI2_tor, hL2_tor, (tendsto_add_atTop_iff_nat N₀).mp htend_shift'⟩
  -- Stage 2: k → ∞ via volume_limit_critical + tendsto_integral_of_uniform_L2
  have hstage2 : Tendsto
      (fun k => ∫ ξ, (∏ i : Fin m, ξ (f i)) ∂(S.torusLaw k S.mu_c).toMeasure)
      atTop (𝓝 (∫ ξ, (∏ i : Fin m, ξ (f i)) ∂S.criticalLaw.toMeasure)) := by
    let μ_k (j : ℕ) : Measure ℝ :=
      (S.torusLaw (j + k₀) S.mu_c).toMeasure.map (fun ξ : TemperedField => ∏ i : Fin m, ξ (f i))
    let μ_crit : Measure ℝ :=
      S.criticalLaw.toMeasure.map (fun ξ : TemperedField => ∏ i : Fin m, ξ (f i))
    have : ∀ j, IsProbabilityMeasure (μ_k j) := fun j =>
      ⟨by rw [Measure.map_apply hY_cont.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have : IsProbabilityMeasure μ_crit :=
      ⟨by rw [Measure.map_apply hY_cont.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hweak2 : ∀ Ψ : BoundedContinuousFunction ℝ ℝ,
        Tendsto (fun j => ∫ t : ℝ, Ψ t ∂(μ_k j)) atTop (𝓝 (∫ t : ℝ, Ψ t ∂μ_crit)) := fun Ψ => by
      have hbase := hG.volume_limit_critical m f hsupp (liftBCF Ψ)
      have hshift := hbase.comp (tendsto_add_atTop_nat k₀)
      have hL' : ∀ j, ∫ t : ℝ, Ψ t ∂(μ_k j) =
          ∫ ξ, liftBCF Ψ (fun i => ξ (f i)) ∂(S.torusLaw (j + k₀) S.mu_c).toMeasure := fun j =>
        integral_map hY_cont.measurable.aemeasurable Ψ.continuous.aestronglyMeasurable
      have hR' : ∫ t : ℝ, Ψ t ∂μ_crit =
          ∫ ξ, liftBCF Ψ (fun i => ξ (f i)) ∂S.criticalLaw.toMeasure :=
        integral_map hY_cont.measurable.aemeasurable Ψ.continuous.aestronglyMeasurable
      simp_rw [hL', hR']
      exact hshift
    obtain ⟨_, _, _, htend2⟩ :=
      tendsto_integral_of_uniform_L2 (Ω := ℝ) (μ_n := μ_k) (μ := μ_crit)
        (X_n := fun _ => id) (X := id) hC_prod_nn
        (fun _ => measurable_id) measurable_id
        (fun j => (hstage1 (j + k₀) (Nat.le_add_left k₀ j)).1)
        (fun j => (hstage1 (j + k₀) (Nat.le_add_left k₀ j)).2.1) hweak2
    have htend2' : Tendsto
        (fun j => ∫ ξ, (∏ i : Fin m, ξ (f i)) ∂(S.torusLaw (j + k₀) S.mu_c).toMeasure)
        atTop (𝓝 (∫ ξ, (∏ i : Fin m, ξ (f i)) ∂S.criticalLaw.toMeasure)) := by
      have hL' : ∀ j, ∫ t : ℝ, t ∂(μ_k j) =
          ∫ ξ, (∏ i : Fin m, ξ (f i)) ∂(S.torusLaw (j + k₀) S.mu_c).toMeasure := fun j =>
        integral_map hY_cont.measurable.aemeasurable continuous_id.aestronglyMeasurable
      have hR' : ∫ t : ℝ, t ∂μ_crit =
          ∫ ξ, (∏ i : Fin m, ξ (f i)) ∂S.criticalLaw.toMeasure :=
        integral_map hY_cont.measurable.aemeasurable continuous_id.aestronglyMeasurable
      simpa [id, hL', hR'] using htend2
    exact (tendsto_add_atTop_iff_nat k₀).mp htend2'
  exact ⟨k₀, hk₀_min, fun k hk => (hstage1 k hk).2.2, hstage2⟩

/-- Two-stage convergence of the negative-half fourth cumulant from `latticeNegHalfCum4`
through `S.torusLaw k S.mu_c` to `S.criticalLaw`. -/
private lemma two_stage_negHalfCum4_tendsto (S : Phi4Setup)
    (hZ : ZhaoInputs S) (hH : HuangInputs S) (hG : Goel287Inputs S)
    (g₁ g₂ g₃ g₄ : RealTest)
    (hs₁ : HasCompactSupport (g₁ : E3 → ℝ)) (hs₂ : HasCompactSupport (g₂ : E3 → ℝ))
    (hs₃ : HasCompactSupport (g₃ : E3 → ℝ)) (hs₄ : HasCompactSupport (g₄ : E3 → ℝ))
    (hn₁ : ∀ x, 0 ≤ g₁ x) (hn₂ : ∀ x, 0 ≤ g₂ x)
    (hn₃ : ∀ x, 0 ≤ g₃ x) (hn₄ : ∀ x, 0 ≤ g₄ x) :
    ∃ k₀ : ℕ, hG.k_min ≤ k₀ ∧
      (∀ k, k₀ ≤ k →
        Tendsto
          (fun n => latticeNegHalfCum4 n (dyadicHalf k) S.lam (S.b_c n)
            (fun x => g₁ (sitePos n (dyadicHalf k) x))
            (fun x => g₂ (sitePos n (dyadicHalf k) x))
            (fun x => g₃ (sitePos n (dyadicHalf k) x))
            (fun x => g₄ (sitePos n (dyadicHalf k) x)))
          atTop (𝓝 ((-1 / 2 : ℝ) * fieldFourthCumulant (S.torusLaw k S.mu_c) g₁ g₂ g₃ g₄))) ∧
      Tendsto
        (fun k => (-1 / 2 : ℝ) * fieldFourthCumulant (S.torusLaw k S.mu_c) g₁ g₂ g₃ g₄)
        atTop (𝓝 ((-1 / 2 : ℝ) * fieldFourthCumulant S.criticalLaw g₁ g₂ g₃ g₄)) := by
  have hmean1 : ∀ g : RealTest, HasCompactSupport (g : E3 → ℝ) → (∀ x, 0 ≤ g x) →
      ∃ k_g : ℕ, (∀ k, k_g ≤ k → fieldMean (S.torusLaw k S.mu_c) g = 0) ∧
        fieldMean S.criticalLaw g = 0 := by
    intro g hsg hng
    obtain ⟨k_g, _, hs1, hs2⟩ :=
      two_stage_prod_moment_tendsto S hZ hH hG (m := 1) le_rfl (fun _ => g) (fun _ => hsg) (fun _ => hng)
    have htor0 : ∀ k, k_g ≤ k → fieldMean (S.torusLaw k S.mu_c) g = 0 := fun k hk => by
      have h1 := hs1 k hk
      simp only [Fin.prod_univ_one] at h1
      have h0 : (fun n => ∫ φ, latticeSmear n (dyadicHalf k) g φ
          ∂(latticeGibbsMeasure n (dyadicHalf k) S.lam (S.b_c n))) = fun _ => 0 := by
        funext n
        exact latticeGibbsMeasure_mean_zero n (dyadicHalf k) S.lam (S.b_c n) S.hlam _
      rw [h0] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
    have hcrit0 : fieldMean S.criticalLaw g = 0 := by
      simp only [Fin.prod_univ_one] at hs2
      have hev : (fun k => ∫ ξ, ξ g ∂(S.torusLaw k S.mu_c).toMeasure) =ᶠ[atTop] fun _ => 0 :=
        eventually_atTop.mpr ⟨k_g, fun k hk => htor0 k hk⟩
      exact tendsto_nhds_unique hs2 (tendsto_const_nhds.congr' hev.symm)
    exact ⟨k_g, htor0, hcrit0⟩
  have hpair : ∀ a b : RealTest, HasCompactSupport (a : E3 → ℝ) → HasCompactSupport (b : E3 → ℝ) →
      (∀ x, 0 ≤ a x) → (∀ x, 0 ≤ b x) →
      ∃ k_ab : ℕ,
        (∀ k, k_ab ≤ k →
          Tendsto
            (fun n => ∫ φ, latticeSmear n (dyadicHalf k) a φ * latticeSmear n (dyadicHalf k) b φ
              ∂(latticeGibbsMeasure n (dyadicHalf k) S.lam (S.b_c n)))
            atTop (𝓝 (∫ ξ, ξ a * ξ b ∂(S.torusLaw k S.mu_c).toMeasure))) ∧
        Tendsto
          (fun k => ∫ ξ, ξ a * ξ b ∂(S.torusLaw k S.mu_c).toMeasure)
          atTop (𝓝 (∫ ξ, ξ a * ξ b ∂S.criticalLaw.toMeasure)) := by
    intro a b hsa hsb hna hnb
    let f2 : Fin 2 → RealTest := ![a, b]
    obtain ⟨k_ab, _, hs1, hs2⟩ :=
      two_stage_prod_moment_tendsto S hZ hH hG (m := 2) (by norm_num) f2
        (fun i => by fin_cases i <;> assumption) (fun i => by fin_cases i <;> assumption)
    refine ⟨k_ab, fun k hk => ?_, ?_⟩
    · simpa [f2, Fin.prod_univ_two] using hs1 k hk
    · simpa [f2, Fin.prod_univ_two] using hs2
  let f4 : Fin 4 → RealTest := ![g₁, g₂, g₃, g₄]
  obtain ⟨k4, hk4_min, h4_1, h4_2⟩ :=
    two_stage_prod_moment_tendsto S hZ hH hG (m := 4) (by norm_num) f4
      (fun i => by fin_cases i <;> assumption) (fun i => by fin_cases i <;> assumption)
  obtain ⟨km1, hm1_tor, hm1_crit⟩ := hmean1 g₁ hs₁ hn₁
  obtain ⟨km2, hm2_tor, hm2_crit⟩ := hmean1 g₂ hs₂ hn₂
  obtain ⟨km3, hm3_tor, hm3_crit⟩ := hmean1 g₃ hs₃ hn₃
  obtain ⟨km4, hm4_tor, hm4_crit⟩ := hmean1 g₄ hs₄ hn₄
  obtain ⟨k12, h12_1, h12_2⟩ := hpair g₁ g₂ hs₁ hs₂ hn₁ hn₂
  obtain ⟨k34, h34_1, h34_2⟩ := hpair g₃ g₄ hs₃ hs₄ hn₃ hn₄
  obtain ⟨k13, h13_1, h13_2⟩ := hpair g₁ g₃ hs₁ hs₃ hn₁ hn₃
  obtain ⟨k24, h24_1, h24_2⟩ := hpair g₂ g₄ hs₂ hs₄ hn₂ hn₄
  obtain ⟨k14, h14_1, h14_2⟩ := hpair g₁ g₄ hs₁ hs₄ hn₁ hn₄
  obtain ⟨k23, h23_1, h23_2⟩ := hpair g₂ g₃ hs₂ hs₃ hn₂ hn₃
  let km : ℕ := max (max km1 km2) (max km3 km4)
  let kp1 : ℕ := max k12 k34
  let kp2 : ℕ := max k13 k24
  let kp3 : ℕ := max k14 k23
  let k₀ : ℕ := max k4 (max km (max kp1 (max kp2 kp3)))
  have hk₀_min : hG.k_min ≤ k₀ := le_trans hk4_min (le_max_left _ _)
  have hcum_eq_tor : ∀ k, k₀ ≤ k →
      (-1 / 2 : ℝ) * fieldFourthCumulant (S.torusLaw k S.mu_c) g₁ g₂ g₃ g₄ =
      (-1 / 2 : ℝ) *
        ((∫ ξ, ξ g₁ * ξ g₂ * ξ g₃ * ξ g₄ ∂(S.torusLaw k S.mu_c).toMeasure) -
          (∫ ξ, ξ g₁ * ξ g₂ ∂(S.torusLaw k S.mu_c).toMeasure) *
            (∫ ξ, ξ g₃ * ξ g₄ ∂(S.torusLaw k S.mu_c).toMeasure) -
          (∫ ξ, ξ g₁ * ξ g₃ ∂(S.torusLaw k S.mu_c).toMeasure) *
            (∫ ξ, ξ g₂ * ξ g₄ ∂(S.torusLaw k S.mu_c).toMeasure) -
          (∫ ξ, ξ g₁ * ξ g₄ ∂(S.torusLaw k S.mu_c).toMeasure) *
            (∫ ξ, ξ g₂ * ξ g₃ ∂(S.torusLaw k S.mu_c).toMeasure)) := fun k hk => by
    have hkm : km ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
    have e1 := hm1_tor k (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hkm)
    have e2 := hm2_tor k (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hkm)
    have e3 := hm3_tor k (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hkm)
    have e4 := hm4_tor k (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hkm)
    unfold fieldFourthCumulant fieldCov
    simp only [e1, e2, e3, e4, sub_zero]
  have hcum_eq_crit :
      (-1 / 2 : ℝ) * fieldFourthCumulant S.criticalLaw g₁ g₂ g₃ g₄ =
      (-1 / 2 : ℝ) *
        ((∫ ξ, ξ g₁ * ξ g₂ * ξ g₃ * ξ g₄ ∂S.criticalLaw.toMeasure) -
          (∫ ξ, ξ g₁ * ξ g₂ ∂S.criticalLaw.toMeasure) *
            (∫ ξ, ξ g₃ * ξ g₄ ∂S.criticalLaw.toMeasure) -
          (∫ ξ, ξ g₁ * ξ g₃ ∂S.criticalLaw.toMeasure) *
            (∫ ξ, ξ g₂ * ξ g₄ ∂S.criticalLaw.toMeasure) -
          (∫ ξ, ξ g₁ * ξ g₄ ∂S.criticalLaw.toMeasure) *
            (∫ ξ, ξ g₂ * ξ g₃ ∂S.criticalLaw.toMeasure)) := by
    unfold fieldFourthCumulant fieldCov
    simp only [hm1_crit, hm2_crit, hm3_crit, hm4_crit, sub_zero]
  have h4_1' : ∀ k, k₀ ≤ k →
      Tendsto
        (fun n => ∫ φ, latticeSmear n (dyadicHalf k) g₁ φ * latticeSmear n (dyadicHalf k) g₂ φ *
            latticeSmear n (dyadicHalf k) g₃ φ * latticeSmear n (dyadicHalf k) g₄ φ
          ∂(latticeGibbsMeasure n (dyadicHalf k) S.lam (S.b_c n)))
        atTop (𝓝 (∫ ξ, ξ g₁ * ξ g₂ * ξ g₃ * ξ g₄ ∂(S.torusLaw k S.mu_c).toMeasure)) := fun k hk => by
    have h := h4_1 k (le_trans (le_max_left _ _) hk)
    simpa [f4, Fin.prod_univ_four, mul_assoc] using h
  have h4_2' : Tendsto
      (fun k => ∫ ξ, ξ g₁ * ξ g₂ * ξ g₃ * ξ g₄ ∂(S.torusLaw k S.mu_c).toMeasure)
      atTop (𝓝 (∫ ξ, ξ g₁ * ξ g₂ * ξ g₃ * ξ g₄ ∂S.criticalLaw.toMeasure)) := by
    simpa [f4, Fin.prod_univ_four, mul_assoc] using h4_2
  refine ⟨k₀, hk₀_min, fun k hk => ?_, ?_⟩
  · have hkp : max kp1 (max kp2 kp3) ≤ k :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
    have hkp1 : kp1 ≤ k := le_trans (le_max_left _ _) hkp
    have hkp2 : kp2 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hkp
    have hkp3 : kp3 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hkp
    rw [hcum_eq_tor k hk]
    have hcomb := (((h4_1' k hk).sub
        ((h12_1 k (le_trans (le_max_left _ _) hkp1)).mul (h34_1 k (le_trans (le_max_right _ _) hkp1)))).sub
      ((h13_1 k (le_trans (le_max_left _ _) hkp2)).mul (h24_1 k (le_trans (le_max_right _ _) hkp2)))).sub
      ((h14_1 k (le_trans (le_max_left _ _) hkp3)).mul (h23_1 k (le_trans (le_max_right _ _) hkp3)))
    exact hcomb.const_mul (-1 / 2 : ℝ)
  · rw [hcum_eq_crit]
    have hcomb := (((h4_2'.sub (h12_2.mul h34_2)).sub (h13_2.mul h24_2)).sub
      (h14_2.mul h23_2)).const_mul (-1 / 2 : ℝ)
    exact hcomb.congr' (eventually_atTop.mpr ⟨k₀, fun k hk => (hcum_eq_tor k hk).symm⟩)

/-! ## Section 3: Proof of `fourth_cumulant_uniform_lower` -/

private lemma dilateTest_props (r : ℝ) (hr : 0 < r) (K : ℝ) (f : RealTest)
    (hf : IsProfile f) (hK : tsupport (f : E3 → ℝ) ⊆ cube K) :
    HasCompactSupport (dilateTest r hr f : E3 → ℝ) ∧
    tsupport (dilateTest r hr f : E3 → ℝ) ⊆ cube (K * r) ∧
    (∀ x : E3, 0 ≤ dilateTest r hr f x) ∧
    ∫ x : E3, dilateTest r hr f x = 1 := by
  have hsub : tsupport (dilateTest r hr f : E3 → ℝ) ⊆ cube (K * r) := by
    refine closure_minimal ?_ (cube_isClosed (K * r))
    intro x hx
    rw [Function.mem_support, dilateTest_apply] at hx
    have hfx : f (r⁻¹ • x) ≠ 0 := fun h => hx (by rw [h, mul_zero])
    have hmem : r⁻¹ • x ∈ cube K := hK (subset_tsupport (f : E3 → ℝ) hfx)
    change supNorm x ≤ K * r
    have h1 : supNorm (r⁻¹ • x) ≤ K := hmem
    rw [supNorm_smul, abs_of_pos (inv_pos.mpr hr)] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 hr.le
    rwa [mul_comm r⁻¹ _, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one] at h2
  have hsupp : HasCompactSupport (dilateTest r hr f : E3 → ℝ) :=
    HasCompactSupport.of_support_subset_isCompact (cube_isCompact (K * r))
      ((subset_tsupport _).trans hsub)
  have hnn : ∀ x : E3, 0 ≤ dilateTest r hr f x := fun x => by
    rw [dilateTest_apply]
    exact mul_nonneg (Real.rpow_nonneg hr.le _) (hf.2.1 _)
  have hint : ∫ x : E3, dilateTest r hr f x = 1 := by
    have h1 : (fun x : E3 => dilateTest r hr f x) =
        fun x => r ^ (-3 : ℝ) * f (r⁻¹ • x) := by
      funext x; exact dilateTest_apply r hr f x
    rw [h1, integral_const_mul, Measure.integral_comp_smul]
    have hdim : Module.finrank ℝ E3 = 3 := by simp [E3]
    rw [hdim, inv_pow, inv_inv, smul_eq_mul, abs_of_nonneg (pow_nonneg hr.le 3),
      hf.2.2, mul_one, ← Real.rpow_natCast r 3, ← Real.rpow_add hr]
    norm_num
  exact ⟨hsupp, hsub, hnn, hint⟩

private lemma shifted_cube_volume (c : E3) {s : ℝ} (hs : 0 ≤ s) :
    volume {x : E3 | supNorm (x - c) ≤ s} = ENNReal.ofReal ((2 * s) ^ 3) := by
  have hpre : {x : E3 | supNorm (x - c) ≤ s} = (fun x : E3 => x + (-c)) ⁻¹' cube s := by
    ext x; simp [cube, sub_eq_add_neg]
  rw [hpre, measure_preimage_add_right, cube_volume hs]

private lemma add_sq_le_two_sq (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

/-- Bracket bound for `lattice_four_row_lower` in both `r ≥ 1` and `0 < r < 1` regimes. -/
private lemma lattice_bracket_bound
    (S : Phi4Setup) (hZ : ZhaoInputs S)
    (n : ℕ) (hn1 : 1 ≤ n) (r L : ℝ) (hr : 0 < r) (ha_r : mesh n ≤ r) (hrL : r ≤ L)
    (hAL_one : hZ.C_Z * S.A_a n L ≤ S.A_a n r) :
    let B_ge : ℝ := 4 * hZ.C_Z / hZ.c_Z ^ 2 + 16
    let B_lt : ℝ := (4 * hZ.C_Z ^ 3 / hZ.c_Z ^ 2 + 16 * hZ.C_Z ^ 2) / hZ.c_Z ^ 2
    r ^ (-3 : ℝ) *
      (2 * (∫ x in cube (2 * r), (S.G_a_cell n x) ^ 2) +
        (12 * S.lam)⁻¹ + 16 * r ^ 3 * (hZ.C_Z * S.A_a n L) ^ 2) ≤
      max B_ge B_lt * (S.A_a n r) ^ 2 / min r 1 := by
  dsimp only
  have hcZ : 0 < hZ.c_Z := hZ.hc_Z
  have hCZ : 0 < hZ.C_Z := hZ.hC_Z
  have hAr_pos : 0 < S.A_a n r := (hZ.rough n hn1 r r ha_r le_rfl).1
  set B_ge : ℝ := 4 * hZ.C_Z / hZ.c_Z ^ 2 + 16
  set B_lt : ℝ := (4 * hZ.C_Z ^ 3 / hZ.c_Z ^ 2 + 16 * hZ.C_Z ^ 2) / hZ.c_Z ^ 2
  set B_max : ℝ := max B_ge B_lt
  set bracket : ℝ :=
    2 * (∫ x in cube (2 * r), (S.G_a_cell n x) ^ 2) +
      (12 * S.lam)⁻¹ + 16 * r ^ 3 * (hZ.C_Z * S.A_a n L) ^ 2
  have hpow_inv : r ^ (-3 : ℝ) * r ^ 3 = 1 := by
    rw [← Real.rpow_natCast r 3, ← Real.rpow_add hr]; norm_num
  by_cases hr1 : 1 ≤ r
  · rw [min_eq_right hr1, div_one]
    have hbub := hZ.bubble n hn1 (2 * r) (by linarith)
    obtain ⟨hA2r_pos, hrough_2r, _⟩ := hZ.rough n hn1 r (2 * r) ha_r (by linarith)
    have h2r_div : 2 * r / r = 2 := by field_simp
    rw [h2r_div] at hrough_2r
    have hA2r_le : S.A_a n (2 * r) ≤ (2 * hZ.c_Z)⁻¹ * S.A_a n r := by
      have h1 := (le_div_iff₀ hA2r_pos).mp hrough_2r
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith
    have hbub2 : 2 * (∫ x in cube (2 * r), (S.G_a_cell n x) ^ 2) + (12 * S.lam)⁻¹ ≤
        (4 * hZ.C_Z / hZ.c_Z ^ 2) * r ^ 3 * (S.A_a n r) ^ 2 := by
      have hlam_nn : 0 ≤ (12 * S.lam)⁻¹ := by have := S.hlam; positivity
      have hstep : 2 * (∫ x in cube (2 * r), (S.G_a_cell n x) ^ 2) + (12 * S.lam)⁻¹ ≤
          2 * ((∫ x in cube (2 * r), (S.G_a_cell n x) ^ 2) + (12 * S.lam)⁻¹) := by linarith
      calc 2 * (∫ x in cube (2 * r), (S.G_a_cell n x) ^ 2) + (12 * S.lam)⁻¹
          ≤ 2 * (hZ.C_Z * (2 * r) ^ 3 * (S.A_a n (2 * r)) ^ 2) :=
            hstep.trans (mul_le_mul_of_nonneg_left hbub (by norm_num))
        _ ≤ 2 * (hZ.C_Z * (2 * r) ^ 3 * ((2 * hZ.c_Z)⁻¹ * S.A_a n r) ^ 2) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA2r_pos.le hA2r_le 2) (by positivity))
              (by norm_num)
        _ = (4 * hZ.C_Z / hZ.c_Z ^ 2) * r ^ 3 * (S.A_a n r) ^ 2 := by field_simp; ring
    have hAL2 : 16 * r ^ 3 * (hZ.C_Z * S.A_a n L) ^ 2 ≤ 16 * r ^ 3 * (S.A_a n r) ^ 2 := by
      have hAL_nn : 0 ≤ hZ.C_Z * S.A_a n L :=
        mul_nonneg hCZ.le (hZ.rough n hn1 r L ha_r hrL).1.le
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hAL_nn hAL_one 2) (by positivity)
    have hbr_le : bracket ≤ B_ge * r ^ 3 * (S.A_a n r) ^ 2 := by
      dsimp [bracket, B_ge]; linarith
    calc r ^ (-3 : ℝ) * bracket
        ≤ r ^ (-3 : ℝ) * (B_ge * r ^ 3 * (S.A_a n r) ^ 2) :=
          mul_le_mul_of_nonneg_left hbr_le (Real.rpow_nonneg hr.le _)
      _ = B_ge * (r ^ (-3 : ℝ) * r ^ 3) * (S.A_a n r) ^ 2 := by ring
      _ = B_ge * (S.A_a n r) ^ 2 := by rw [hpow_inv, mul_one]
      _ ≤ B_max * (S.A_a n r) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · push Not at hr1
    rw [min_eq_left hr1.le]
    have hsub2 : cube (2 * r) ⊆ cube 2 := fun x hx => by
      change supNorm x ≤ 2; have : supNorm x ≤ 2 * r := hx; linarith
    have hI_le : ∫ x in cube (2 * r), (S.G_a_cell n x) ^ 2 ≤
        ∫ x in cube 2, (S.G_a_cell n x) ^ 2 :=
      setIntegral_mono_set (G_a_cell_integrableOn_cube S hZ n hn1 2 (by norm_num)).2
        (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hsub2)
    have hbub2 := hZ.bubble n hn1 2 (by norm_num)
    have hA1 : S.A_a n 1 ≤ hZ.C_Z := by
      simpa using ((hZ.comp n hn1).2 1 (mesh_le_one n) le_rfl).2
    obtain ⟨hA2_pos, hrough_2, _⟩ := hZ.rough n hn1 1 2 (mesh_le_one n) (by norm_num)
    rw [div_one] at hrough_2
    have hA2_le : S.A_a n 2 ≤ hZ.C_Z / (2 * hZ.c_Z) := by
      have h1 := (le_div_iff₀ hA2_pos).mp hrough_2
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hpart1 : 2 * (∫ x in cube (2 * r), (S.G_a_cell n x) ^ 2) + (12 * S.lam)⁻¹ ≤
        4 * hZ.C_Z ^ 3 / hZ.c_Z ^ 2 := by
      have hlam_nn : 0 ≤ (12 * S.lam)⁻¹ := by have := S.hlam; positivity
      calc 2 * (∫ x in cube (2 * r), (S.G_a_cell n x) ^ 2) + (12 * S.lam)⁻¹
          ≤ 2 * ((∫ x in cube 2, (S.G_a_cell n x) ^ 2) + (12 * S.lam)⁻¹) := by linarith
        _ ≤ 2 * (hZ.C_Z * 2 ^ 3 * (S.A_a n 2) ^ 2) :=
            mul_le_mul_of_nonneg_left hbub2 (by norm_num)
        _ ≤ 2 * (hZ.C_Z * 2 ^ 3 * (hZ.C_Z / (2 * hZ.c_Z)) ^ 2) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA2_pos.le hA2_le 2) (by positivity))
              (by norm_num)
        _ = 4 * hZ.C_Z ^ 3 / hZ.c_Z ^ 2 := by field_simp; ring
    have hAr_short := (hZ.comp n hn1).2 r ha_r hr1.le
    have hpart2 : 16 * r ^ 3 * (hZ.C_Z * S.A_a n L) ^ 2 ≤ 16 * hZ.C_Z ^ 2 := by
      have hAL_nn : 0 ≤ hZ.C_Z * S.A_a n L :=
        mul_nonneg hCZ.le (hZ.rough n hn1 r L ha_r hrL).1.le
      calc 16 * r ^ 3 * (hZ.C_Z * S.A_a n L) ^ 2
          ≤ 16 * r ^ 3 * (S.A_a n r) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hAL_nn hAL_one 2) (by positivity)
        _ ≤ 16 * r ^ 3 * (hZ.C_Z * r⁻¹) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hAr_pos.le hAr_short.2 2) (by positivity)
        _ = 16 * hZ.C_Z ^ 2 * r := by field_simp
        _ ≤ 16 * hZ.C_Z ^ 2 * 1 := mul_le_mul_of_nonneg_left hr1.le (by positivity)
        _ = 16 * hZ.C_Z ^ 2 := mul_one _
    have hbr_le : bracket ≤ 4 * hZ.C_Z ^ 3 / hZ.c_Z ^ 2 + 16 * hZ.C_Z ^ 2 := by
      dsimp [bracket]; linarith
    have hr_inv2 : r ^ (-2 : ℝ) ≤ hZ.c_Z ^ (-2 : ℝ) * (S.A_a n r) ^ 2 := by
      have h1 : (hZ.c_Z * r⁻¹) ^ 2 ≤ (S.A_a n r) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hAr_short.1 2
      rw [Real.rpow_neg hr.le, Real.rpow_neg hcZ.le, Real.rpow_ofNat, Real.rpow_ofNat]
      have : (hZ.c_Z * r⁻¹) ^ 2 = hZ.c_Z ^ 2 * (r ^ 2)⁻¹ := by field_simp
      rw [this] at h1
      have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (sq_nonneg hZ.c_Z))
      rwa [← mul_assoc, inv_mul_cancel₀ (sq_pos_of_pos hcZ).ne', one_mul] at this
    have hpow_split : r ^ (-3 : ℝ) = r ^ (-2 : ℝ) / r := by
      rw [Real.rpow_neg hr.le, Real.rpow_neg hr.le, Real.rpow_ofNat, Real.rpow_ofNat]
      field_simp
    have hcZ_inv2 : hZ.c_Z ^ (-2 : ℝ) = (hZ.c_Z ^ 2)⁻¹ := by
      rw [Real.rpow_neg hcZ.le, Real.rpow_ofNat]
    calc r ^ (-3 : ℝ) * bracket
        ≤ r ^ (-3 : ℝ) * (4 * hZ.C_Z ^ 3 / hZ.c_Z ^ 2 + 16 * hZ.C_Z ^ 2) :=
          mul_le_mul_of_nonneg_left hbr_le (Real.rpow_nonneg hr.le _)
      _ = (4 * hZ.C_Z ^ 3 / hZ.c_Z ^ 2 + 16 * hZ.C_Z ^ 2) * (r ^ (-2 : ℝ) / r) := by
          rw [hpow_split]; ring
      _ ≤ (4 * hZ.C_Z ^ 3 / hZ.c_Z ^ 2 + 16 * hZ.C_Z ^ 2) *
            ((hZ.c_Z ^ (-2 : ℝ) * (S.A_a n r) ^ 2) / r) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hr_inv2 hr.le) (by positivity)
      _ = B_lt * (S.A_a n r) ^ 2 / r := by
          rw [hcZ_inv2]; dsimp [B_lt]; field_simp
      _ ≤ B_max * (S.A_a n r) ^ 2 / r :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) hr.le

/-- Finite-lattice lower bound on a single `(n, hL)` from Goel 261-K four-row inequality `(6)`. -/
private lemma lattice_four_row_lower
    (S : Phi4Setup) (hZ : ZhaoInputs S) (hK : Goel261KInputs S)
    (K : ℝ) (hKpos : 0 < K) (r : ℝ) (hr : 0 < r)
    (n hL : ℕ) (hn1 : 1 ≤ n) (ha_r4 : mesh n ≤ r / 4)
    (hSnn : ∀ z : LatSite n hL, 0 ≤ S.S_lat n hL z)
    (hinner : ∀ z : LatSite n hL, supNorm (sitePos n hL z) ≤ (evenSide hL : ℝ) / 10 →
      |S.S_lat n hL z - S.G_a_cell n (sitePos n hL z)| ≤ hZ.C_Z * S.A_a n (evenSide hL : ℝ))
    (hL_K : 10 * (2 * K + 6) * r ≤ (evenSide hL : ℝ))
    (_hL_r : 2 * r + 4 ≤ (evenSide hL : ℝ))
    (hL_err : (hZ.C_Z / (hZ.c_Z * min (hZ.c_Z / (hZ.C_Z * (2 * K + 4) ^ ((3 : ℝ) / 2)) / 2) 1)) * r ≤
      (evenSide hL : ℝ))
    (g₁ g₂ g₃ g₄ : RealTest)
    (hsub₁ : tsupport (g₁ : E3 → ℝ) ⊆ cube (K * r))
    (hsub₂ : tsupport (g₂ : E3 → ℝ) ⊆ cube (K * r))
    (hsub₃ : tsupport (g₃ : E3 → ℝ) ⊆ cube (K * r))
    (hsub₄ : tsupport (g₄ : E3 → ℝ) ⊆ cube (K * r))
    (hnn₁ : ∀ x, 0 ≤ g₁ x) (hnn₂ : ∀ x, 0 ≤ g₂ x)
    (hnn₃ : ∀ x, 0 ≤ g₃ x) (hnn₄ : ∀ x, 0 ≤ g₄ x)
    (hM₁ : (1 / 2 : ℝ) ≤ (mesh n) ^ 3 * ∑ x : LatSite n hL, g₁ (sitePos n hL x) ∧
      (mesh n) ^ 3 * ∑ x : LatSite n hL, g₁ (sitePos n hL x) ≤ 2)
    (hM₂ : (1 / 2 : ℝ) ≤ (mesh n) ^ 3 * ∑ x : LatSite n hL, g₂ (sitePos n hL x) ∧
      (mesh n) ^ 3 * ∑ x : LatSite n hL, g₂ (sitePos n hL x) ≤ 2)
    (hM₃ : (1 / 2 : ℝ) ≤ (mesh n) ^ 3 * ∑ x : LatSite n hL, g₃ (sitePos n hL x) ∧
      (mesh n) ^ 3 * ∑ x : LatSite n hL, g₃ (sitePos n hL x) ≤ 2)
    (hM₄ : (1 / 2 : ℝ) ≤ (mesh n) ^ 3 * ∑ x : LatSite n hL, g₄ (sitePos n hL x) ∧
      (mesh n) ^ 3 * ∑ x : LatSite n hL, g₄ (sitePos n hL x) ≤ 2) :
    let c_lo : ℝ := hZ.c_Z / (hZ.C_Z * (2 * K + 4) ^ ((3 : ℝ) / 2))
    let C_hi : ℝ := hZ.C_Z / hZ.c_Z
    let F_lo : ℝ := c_lo / 4
    let F_hi : ℝ := 2 * (C_hi + c_lo / 2)
    let B_ge : ℝ := 4 * hZ.C_Z / hZ.c_Z ^ 2 + 16
    let B_lt : ℝ := (4 * hZ.C_Z ^ 3 / hZ.c_Z ^ 2 + 16 * hZ.C_Z ^ 2) / hZ.c_Z ^ 2
    let c_K : ℝ := F_lo ^ 8 / (64 * F_hi ^ 4 * max B_ge B_lt)
    c_K * (S.A_a n r) ^ 2 * min r 1 ≤
      latticeNegHalfCum4 n hL S.lam (S.b_c n)
        (fun x => g₁ (sitePos n hL x)) (fun x => g₂ (sitePos n hL x))
        (fun x => g₃ (sitePos n hL x)) (fun x => g₄ (sitePos n hL x)) := by
  dsimp only
  set L : ℝ := (evenSide hL : ℝ)
  have hcZ : 0 < hZ.c_Z := hZ.hc_Z
  have hCZ : 0 < hZ.C_Z := hZ.hC_Z
  have hKr_pos : 0 < K * r := mul_pos hKpos hr
  have ha_pos : 0 < mesh n := mesh_pos n
  have ha_r : mesh n ≤ r := by linarith
  set c_lo : ℝ := hZ.c_Z / (hZ.C_Z * (2 * K + 4) ^ ((3 : ℝ) / 2))
  have hc_lo : 0 < c_lo := by positivity
  set C_hi : ℝ := hZ.C_Z / hZ.c_Z
  have hC_hi : 0 < C_hi := by positivity
  set F_lo : ℝ := c_lo / 4
  have hF_lo : 0 < F_lo := by positivity
  set F_hi : ℝ := 2 * (C_hi + c_lo / 2)
  have hF_hi : 0 < F_hi := by positivity
  set B_ge : ℝ := 4 * hZ.C_Z / hZ.c_Z ^ 2 + 16
  set B_lt : ℝ := (4 * hZ.C_Z ^ 3 / hZ.c_Z ^ 2 + 16 * hZ.C_Z ^ 2) / hZ.c_Z ^ 2
  set B_max : ℝ := max B_ge B_lt
  have hB_ge : 0 < B_ge := by positivity
  have hB_max : 0 < B_max := lt_of_lt_of_le hB_ge (le_max_left _ _)
  have hAr_pos : 0 < S.A_a n r := (hZ.rough n hn1 r r ha_r le_rfl).1
  have hAL_bound : hZ.C_Z * S.A_a n L ≤ min (c_lo / 2) 1 * S.A_a n r := by
    obtain ⟨hAL_pos, hrough_lo, _⟩ := hZ.rough n hn1 r L ha_r (by linarith)
    have h1 : hZ.c_Z * (L / r) * S.A_a n L ≤ S.A_a n r := (le_div_iff₀ hAL_pos).mp hrough_lo
    have hmin_pos : 0 < min (c_lo / 2) 1 := lt_min (by positivity) zero_lt_one
    have h2 : hZ.C_Z * r ≤ hZ.c_Z * min (c_lo / 2) 1 * L := by
      have hL_div : hZ.C_Z / (hZ.c_Z * min (c_lo / 2) 1) ≤ L / r := (le_div_iff₀ hr).mpr hL_err
      have h2a := (div_le_iff₀ (show 0 < hZ.c_Z * min (c_lo / 2) 1 by positivity)).mp hL_div
      have h2b := mul_le_mul_of_nonneg_right h2a hr.le
      have h2c : L / r * (hZ.c_Z * min (c_lo / 2) 1) * r = hZ.c_Z * min (c_lo / 2) 1 * L := by
        field_simp
      linarith
    have h3 : hZ.C_Z * S.A_a n L * r ≤ min (c_lo / 2) 1 * (hZ.c_Z * (L / r) * S.A_a n L) * r := by
      have hmul : min (c_lo / 2) 1 * (hZ.c_Z * (L / r) * S.A_a n L) * r =
          (hZ.c_Z * min (c_lo / 2) 1 * L) * S.A_a n L := by field_simp
      rw [hmul, show hZ.C_Z * S.A_a n L * r = (hZ.C_Z * r) * S.A_a n L by ring]
      exact mul_le_mul_of_nonneg_right h2 hAL_pos.le
    have h4 : hZ.C_Z * S.A_a n L ≤ min (c_lo / 2) 1 * (hZ.c_Z * (L / r) * S.A_a n L) :=
      le_of_mul_le_mul_right h3 hr
    exact h4.trans (mul_le_mul_of_nonneg_left h1 hmin_pos.le)
  have hAL_clo : hZ.C_Z * S.A_a n L ≤ (c_lo / 2) * S.A_a n r :=
    hAL_bound.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hAr_pos.le)
  have hAL_one : hZ.C_Z * S.A_a n L ≤ S.A_a n r := by
    simpa using hAL_bound.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hAr_pos.le)
  -- Displaced cube W centered at c₀ = ((K + 3) * r, 0, 0) of half-side r / 2
  let c₀ : E3 := WithLp.toLp 2 ![((K + 3) * r), 0, 0]
  have hc₀_sup : supNorm c₀ = (K + 3) * r := by
    have hpos_c : 0 < (K + 3) * r := by positivity
    refine le_antisymm ?_ ?_
    · rw [supNorm_le_iff]
      intro i
      fin_cases i
      · change |(K + 3) * r| ≤ (K + 3) * r; rw [abs_of_pos hpos_c]
      · change |(0 : ℝ)| ≤ (K + 3) * r; simp [hpos_c.le]
      · change |(0 : ℝ)| ≤ (K + 3) * r; simp [hpos_c.le]
    · calc (K + 3) * r = |c₀ 0| := by change (K + 3) * r = |(K + 3) * r|; rw [abs_of_pos hpos_c]
        _ ≤ supNorm c₀ := abs_coord_le_supNorm c₀ 0
  let W : Finset (LatSite n hL) :=
    Finset.univ.filter fun u => supNorm (sitePos n hL u - c₀) ≤ r / 2
  have hW_lo : r ^ 3 / 8 ≤ (mesh n) ^ 3 * (W.card : ℝ) := by
    let E_in : Set E3 := {x : E3 | supNorm (x - c₀) ≤ r / 4}
    have hcover : E_in ⊆ ⋃ u ∈ W, latCellHO n hL u := by
      intro x hx
      have hxc : supNorm (x - c₀) ≤ r / 4 := hx
      have hx_sup : supNorm x ≤ (K + 3) * r + r / 4 := by
        have htri : supNorm x ≤ supNorm (x - c₀) + supNorm c₀ := by
          simpa [sub_add_cancel] using supNorm_add_le (x - c₀) c₀
        linarith
      have hL_half : (K + 4) * r < L / 2 - mesh n / 2 := by linarith
      have hx_box : ∀ i : Fin 3, -L / 2 - mesh n / 2 ≤ x i ∧ x i < L / 2 - mesh n / 2 := fun i => by
        have hi := abs_le.mp ((abs_coord_le_supNorm x i).trans hx_sup)
        constructor <;> linarith
      obtain ⟨u, hxu⟩ := exists_mem_latCellHO n hL hx_box
      have huW : u ∈ W := by
        simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
        have hd : supNorm (x - sitePos n hL u) ≤ mesh n / 2 :=
          supNorm_sub_sitePos_le_of_mem_latCellHO n hL u hxu
        have htri : supNorm (sitePos n hL u - c₀) ≤ supNorm (x - c₀) + supNorm (x - sitePos n hL u) := by
          calc supNorm (sitePos n hL u - c₀)
              = supNorm ((x - c₀) - (x - sitePos n hL u)) := by congr 1; abel
            _ ≤ supNorm (x - c₀) + supNorm (x - sitePos n hL u) := supNorm_sub_le _ _
        linarith
      exact mem_biUnion huW hxu
    have hvol := volume_le_latCard n hL W E_in hcover
    rw [shifted_cube_volume c₀ (by positivity), ENNReal.toReal_ofReal (by positivity)] at hvol
    linarith
  have hW_hi : (mesh n) ^ 3 * (W.card : ℝ) ≤ 8 * r ^ 3 := by
    let E_out : Set E3 := {x : E3 | supNorm (x - c₀) ≤ r}
    have hsub : ∀ u ∈ W, latCell n hL u ⊆ E_out := fun u hu x hx => by
      have huW : supNorm (sitePos n hL u - c₀) ≤ r / 2 := by simpa [W] using hu
      have hd : supNorm (x - sitePos n hL u) ≤ mesh n / 2 :=
        supNorm_sub_sitePos_le_of_mem_latCellHO n hL u (latCell_subset_latCellHO _ _ _ hx)
      change supNorm (x - c₀) ≤ r
      have htri : supNorm (x - c₀) ≤ supNorm (x - sitePos n hL u) + supNorm (sitePos n hL u - c₀) := by
        calc supNorm (x - c₀)
            = supNorm ((x - sitePos n hL u) + (sitePos n hL u - c₀)) := by congr 1; abel
          _ ≤ supNorm (x - sitePos n hL u) + supNorm (sitePos n hL u - c₀) := supNorm_add_le _ _
      linarith
    have hvol := latCard_le_volume n hL W E_out
      (by rw [shifted_cube_volume c₀ hr.le]; exact ENNReal.ofReal_ne_top) hsub
    rw [shifted_cube_volume c₀ hr.le, ENNReal.toReal_ofReal (by positivity)] at hvol
    linarith
  let volW : ℝ := (mesh n) ^ 3 * (W.card : ℝ)
  have hvolW_pos : 0 < volW := lt_of_lt_of_le (by positivity) hW_lo
  let w : LatSite n hL → ℝ := fun u => if u ∈ W then volW⁻¹ else 0
  have hw_nn : ∀ u, 0 ≤ w u := fun u => by dsimp [w]; split_ifs <;> positivity
  have hw_sum : (mesh n) ^ 3 * ∑ u : LatSite n hL, w u = 1 := by
    have hs : ∑ u : LatSite n hL, w u = (W.card : ℝ) * volW⁻¹ := by
      dsimp [w]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    rw [hs, ← mul_assoc]
    exact mul_inv_cancel₀ hvolW_pos.ne'
  have hw_le : ∀ u, w u ≤ 8 * r ^ (-3 : ℝ) := fun u => by
    dsimp [w]; split_ifs
    · have h1 : volW⁻¹ ≤ (r ^ 3 / 8)⁻¹ := inv_anti₀ (by positivity) hW_lo
      refine h1.trans_eq ?_
      rw [Real.rpow_neg hr.le, Real.rpow_ofNat]; field_simp
    · positivity
  let h₁ : LatSite n hL → ℝ := fun x => g₁ (sitePos n hL x)
  let h₂ : LatSite n hL → ℝ := fun x => g₂ (sitePos n hL x)
  let h₃ : LatSite n hL → ℝ := fun x => g₃ (sitePos n hL x)
  let h₄ : LatSite n hL → ℝ := fun x => g₄ (sitePos n hL x)
  let F (h : LatSite n hL → ℝ) := latticeConv n hL (S.S_lat n hL) h
  have hF_bounds : ∀ (g : RealTest),
      tsupport (g : E3 → ℝ) ⊆ cube (K * r) → (∀ x, 0 ≤ g x) →
      ((1 / 2 : ℝ) ≤ (mesh n) ^ 3 * ∑ x : LatSite n hL, g (sitePos n hL x) ∧
        (mesh n) ^ 3 * ∑ x : LatSite n hL, g (sitePos n hL x) ≤ 2) →
      ∀ u ∈ W, F_lo * S.A_a n r ≤ F (fun x => g (sitePos n hL x)) u ∧
        F (fun x => g (sitePos n hL x)) u ≤ F_hi * S.A_a n r := by
    intro g hsubg hnng hMg u hu
    have huW : supNorm (sitePos n hL u - c₀) ≤ r / 2 := by simpa [W] using hu
    have hu_sup : supNorm (sitePos n hL u) ≤ (K + 7 / 2) * r := by
      have htri : supNorm (sitePos n hL u) ≤ supNorm (sitePos n hL u - c₀) + supNorm c₀ := by
        simpa [sub_add_cancel] using supNorm_add_le (sitePos n hL u - c₀) c₀
      linarith
    have hkernel : ∀ v : LatSite n hL, g (sitePos n hL v) ≠ 0 →
        (c_lo / 2) * S.A_a n r ≤ S.S_lat n hL (u - v) ∧
        S.S_lat n hL (u - v) ≤ (C_hi + c_lo / 2) * S.A_a n r := by
      intro v hv
      have hv_sup : supNorm (sitePos n hL v) ≤ K * r := hsubg (subset_tsupport _ hv)
      have hu_lt : supNorm (sitePos n hL u) < L / 4 := by linarith
      have hv_lt : supNorm (sitePos n hL v) < L / 4 := by linarith
      have hsub_eq : sitePos n hL (u - v) = sitePos n hL u - sitePos n hL v :=
        sitePos_sub n hL u v hu_lt hv_lt
      set d : ℝ := supNorm (sitePos n hL (u - v))
      have hd_hi : d ≤ (2 * K + 4) * r := by
        dsimp [d]; rw [hsub_eq]
        exact (supNorm_sub_le _ _).trans (by linarith)
      have hd_lo : 2 * r ≤ d := by
        have hu0 : (K + 5 / 2) * r ≤ sitePos n hL u 0 := by
          have h1 := abs_le.mp ((abs_coord_le_supNorm (sitePos n hL u - c₀) 0).trans huW)
          have hc0 : c₀ 0 = (K + 3) * r := rfl
          change -(r / 2) ≤ sitePos n hL u 0 - c₀ 0 ∧ _ at h1
          linarith
        have hv0 : sitePos n hL v 0 ≤ K * r :=
          (abs_le.mp ((abs_coord_le_supNorm (sitePos n hL v) 0).trans hv_sup)).2
        have hdiff0 : 2 * r ≤ (sitePos n hL u - sitePos n hL v) 0 := by
          change 2 * r ≤ sitePos n hL u 0 - sitePos n hL v 0; linarith
        calc 2 * r ≤ |(sitePos n hL u - sitePos n hL v) 0| := hdiff0.trans (le_abs_self _)
          _ ≤ supNorm (sitePos n hL u - sitePos n hL v) := abs_coord_le_supNorm _ 0
          _ = d := by rw [← hsub_eq]
      have hmax_d : max d (mesh n) = d := max_eq_left (by linarith)
      obtain ⟨hAd_pos, hrough_lo, hrough_hi⟩ := hZ.rough n hn1 r d ha_r (by linarith)
      obtain ⟨hGlo, hGhi⟩ := (hZ.comp n hn1).1 (sitePos n hL (u - v))
      rw [hmax_d] at hGlo hGhi
      have hG_lo : c_lo * S.A_a n r ≤ S.G_a_cell n (sitePos n hL (u - v)) := by
        have hratio_le : d / r ≤ 2 * K + 4 := (div_le_iff₀ hr).mpr hd_hi
        have hpow_le : (d / r) ^ ((3 : ℝ) / 2) ≤ (2 * K + 4) ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow (div_nonneg (by linarith) hr.le) hratio_le (by norm_num)
        have hAr_le : S.A_a n r ≤ hZ.C_Z * (2 * K + 4) ^ ((3 : ℝ) / 2) * S.A_a n d := by
          have h1 := (div_le_iff₀ hAd_pos).mp hrough_hi
          have h2 : hZ.C_Z * (d / r) ^ ((3 : ℝ) / 2) * S.A_a n d ≤
              hZ.C_Z * (2 * K + 4) ^ ((3 : ℝ) / 2) * S.A_a n d :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hCZ.le) hAd_pos.le
          linarith
        have hAd_lo : (hZ.C_Z * (2 * K + 4) ^ ((3 : ℝ) / 2))⁻¹ * S.A_a n r ≤ S.A_a n d := by
          rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]
          linarith
        calc c_lo * S.A_a n r
            = hZ.c_Z * ((hZ.C_Z * (2 * K + 4) ^ ((3 : ℝ) / 2))⁻¹ * S.A_a n r) := by
              dsimp [c_lo]; ring
          _ ≤ hZ.c_Z * S.A_a n d := mul_le_mul_of_nonneg_left hAd_lo hcZ.le
          _ ≤ S.G_a_cell n (sitePos n hL (u - v)) := hGlo
      have hG_hi : S.G_a_cell n (sitePos n hL (u - v)) ≤ C_hi * S.A_a n r := by
        have hratio_ge : 1 ≤ d / r := (one_le_div hr).mpr (by linarith)
        have h1 : hZ.c_Z * S.A_a n d ≤ S.A_a n r := by
          have h2 := (le_div_iff₀ hAd_pos).mp hrough_lo
          have h3 : hZ.c_Z ≤ hZ.c_Z * (d / r) := by
            simpa using mul_le_mul_of_nonneg_left hratio_ge hcZ.le
          have h4 := mul_le_mul_of_nonneg_right h3 hAd_pos.le
          linarith
        have hAd_hi : S.A_a n d ≤ hZ.c_Z⁻¹ * S.A_a n r := by
          rw [inv_mul_eq_div, le_div_iff₀ hcZ]; linarith
        calc S.G_a_cell n (sitePos n hL (u - v))
            ≤ hZ.C_Z * S.A_a n d := hGhi
          _ ≤ hZ.C_Z * (hZ.c_Z⁻¹ * S.A_a n r) := mul_le_mul_of_nonneg_left hAd_hi hCZ.le
          _ = C_hi * S.A_a n r := by dsimp [C_hi]; ring
      have hd_L10 : d ≤ L / 10 := by linarith
      have htc_uv := abs_le.mp (hinner (u - v) hd_L10)
      constructor <;> linarith
    unfold F latticeConv
    constructor
    · calc F_lo * S.A_a n r
          = ((c_lo / 2) * S.A_a n r) * (1 / 2 : ℝ) := by dsimp [F_lo]; ring
        _ ≤ ((c_lo / 2) * S.A_a n r) * ((mesh n) ^ 3 * ∑ v : LatSite n hL, g (sitePos n hL v)) :=
            mul_le_mul_of_nonneg_left hMg.1 (by positivity)
        _ = (mesh n) ^ 3 * ∑ v : LatSite n hL, ((c_lo / 2) * S.A_a n r) * g (sitePos n hL v) := by
            rw [← Finset.mul_sum]; ring
        _ ≤ (mesh n) ^ 3 * ∑ v : LatSite n hL, S.S_lat n hL (u - v) * g (sitePos n hL v) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => ?_) (pow_pos ha_pos 3).le
            by_cases hv : g (sitePos n hL v) = 0
            · simp [hv]
            · exact mul_le_mul_of_nonneg_right (hkernel v hv).1 (hnng _)
    · calc (mesh n) ^ 3 * ∑ v : LatSite n hL, S.S_lat n hL (u - v) * g (sitePos n hL v)
          ≤ (mesh n) ^ 3 * ∑ v : LatSite n hL, ((C_hi + c_lo / 2) * S.A_a n r) * g (sitePos n hL v) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => ?_) (pow_pos ha_pos 3).le
            by_cases hv : g (sitePos n hL v) = 0
            · simp [hv]
            · exact mul_le_mul_of_nonneg_right (hkernel v hv).2 (hnng _)
        _ = ((C_hi + c_lo / 2) * S.A_a n r) * ((mesh n) ^ 3 * ∑ v : LatSite n hL, g (sitePos n hL v)) := by
            rw [← Finset.mul_sum]; ring
        _ ≤ ((C_hi + c_lo / 2) * S.A_a n r) * 2 :=
            mul_le_mul_of_nonneg_left hMg.2 (by positivity)
        _ = F_hi * S.A_a n r := by dsimp [F_hi]; ring
  have h4row := hK.four_row n hL hn1 (S.b_c n) w h₁ h₂ h₃ h₄ hw_nn
    (fun x => hnn₁ _) (fun x => hnn₂ _) (fun x => hnn₃ _) (fun x => hnn₄ _)
  dsimp only at h4row
  have hLHS : F_lo ^ 8 * (S.A_a n r) ^ 8 ≤
      ((mesh n) ^ 3 * ∑ u : LatSite n hL, w u * F h₁ u * F h₂ u * F h₃ u * F h₄ u) ^ 2 := by
    have hinner_lo : F_lo ^ 4 * (S.A_a n r) ^ 4 ≤
        (mesh n) ^ 3 * ∑ u : LatSite n hL, w u * F h₁ u * F h₂ u * F h₃ u * F h₄ u := by
      calc F_lo ^ 4 * (S.A_a n r) ^ 4
          = (F_lo ^ 4 * (S.A_a n r) ^ 4) * ((mesh n) ^ 3 * ∑ u : LatSite n hL, w u) := by
            rw [hw_sum, mul_one]
        _ = (mesh n) ^ 3 * ∑ u : LatSite n hL, w u * (F_lo * S.A_a n r) ^ 4 := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => by ring
        _ ≤ (mesh n) ^ 3 * ∑ u : LatSite n hL, w u * F h₁ u * F h₂ u * F h₃ u * F h₄ u := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => ?_) (pow_pos ha_pos 3).le
            by_cases hu : u ∈ W
            · have b1 := (hF_bounds g₁ hsub₁ hnn₁ hM₁ u hu).1
              have b2 := (hF_bounds g₂ hsub₂ hnn₂ hM₂ u hu).1
              have b3 := (hF_bounds g₃ hsub₃ hnn₃ hM₃ u hu).1
              have b4 := (hF_bounds g₄ hsub₄ hnn₄ hM₄ u hu).1
              have hprod : (F_lo * S.A_a n r) ^ 4 ≤ F h₁ u * F h₂ u * F h₃ u * F h₄ u := by
                have h12 : (F_lo * S.A_a n r) * (F_lo * S.A_a n r) ≤ F h₁ u * F h₂ u :=
                  mul_le_mul b1 b2 (by positivity) (by linarith [mul_pos hF_lo hAr_pos])
                have h34 : (F_lo * S.A_a n r) * (F_lo * S.A_a n r) ≤ F h₃ u * F h₄ u :=
                  mul_le_mul b3 b4 (by positivity) (by linarith [mul_pos hF_lo hAr_pos])
                have h1234 := mul_le_mul h12 h34 (by positivity) (le_trans (by positivity) h12)
                linarith
              have hwu := mul_le_mul_of_nonneg_left hprod (hw_nn u)
              linarith
            · have hw0 : w u = 0 := by dsimp [w]; simp [hu]
              simp [hw0]
    calc F_lo ^ 8 * (S.A_a n r) ^ 8
        = (F_lo ^ 4 * (S.A_a n r) ^ 4) ^ 2 := by ring
      _ ≤ ((mesh n) ^ 3 * ∑ u : LatSite n hL, w u * F h₁ u * F h₂ u * F h₃ u * F h₄ u) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hinner_lo 2
  have hS2_sum : ∀ u ∈ W,
      (mesh n) ^ 3 * ∑ v ∈ W, (S.S_lat n hL (u - v)) ^ 2 ≤
        2 * (∫ x in cube (2 * r), (S.G_a_cell n x) ^ 2) +
          16 * r ^ 3 * (hZ.C_Z * S.A_a n L) ^ 2 := by
    intro u hu
    have huW : supNorm (sitePos n hL u - c₀) ≤ r / 2 := by simpa [W] using hu
    have hu_sup : supNorm (sitePos n hL u) ≤ (K + 7 / 2) * r := by
      have htri : supNorm (sitePos n hL u) ≤ supNorm (sitePos n hL u - c₀) + supNorm c₀ := by
        simpa [sub_add_cancel] using supNorm_add_le (sitePos n hL u - c₀) c₀
      linarith
    have hu_lt : supNorm (sitePos n hL u) < L / 4 := by linarith
    have hpt : ∀ v ∈ W, (S.S_lat n hL (u - v)) ^ 2 ≤
        2 * (S.G_a_cell n (sitePos n hL (u - v))) ^ 2 + 2 * (hZ.C_Z * S.A_a n L) ^ 2 := by
      intro v hv
      have hvW : supNorm (sitePos n hL v - c₀) ≤ r / 2 := by simpa [W] using hv
      have hv_sup : supNorm (sitePos n hL v) ≤ (K + 7 / 2) * r := by
        have htri : supNorm (sitePos n hL v) ≤ supNorm (sitePos n hL v - c₀) + supNorm c₀ := by
          simpa [sub_add_cancel] using supNorm_add_le (sitePos n hL v - c₀) c₀
        linarith
      have hsub_eq : sitePos n hL (u - v) = sitePos n hL u - sitePos n hL v :=
        sitePos_sub n hL u v hu_lt (by linarith)
      have hdiff_le : supNorm (sitePos n hL (u - v)) ≤ r := by
        rw [hsub_eq]
        calc supNorm (sitePos n hL u - sitePos n hL v)
            = supNorm ((sitePos n hL u - c₀) - (sitePos n hL v - c₀)) := by congr 1; abel
          _ ≤ supNorm (sitePos n hL u - c₀) + supNorm (sitePos n hL v - c₀) := supNorm_sub_le _ _
          _ ≤ r / 2 + r / 2 := add_le_add huW hvW
          _ = r := by ring
      have hS_le : S.S_lat n hL (u - v) ≤ S.G_a_cell n (sitePos n hL (u - v)) + hZ.C_Z * S.A_a n L := by
        linarith [(abs_le.mp (hinner (u - v) (by linarith))).2]
      have hS2 : (S.S_lat n hL (u - v)) ^ 2 ≤ (S.G_a_cell n (sitePos n hL (u - v)) + hZ.C_Z * S.A_a n L) ^ 2 :=
        pow_le_pow_left₀ (hSnn _) hS_le 2
      exact hS2.trans (add_sq_le_two_sq _ _)
    let Wdiff : Finset (LatSite n hL) := W.image (fun v => u - v)
    have hinj : Function.Injective (fun v : LatSite n hL => u - v) := fun v₁ v₂ h => by
      have := congrArg (fun z => u - z) h; simpa using this
    have hG2_eq : ∑ v ∈ W, (S.G_a_cell n (sitePos n hL (u - v))) ^ 2 =
        ∑ z ∈ Wdiff, (S.G_a_cell n (sitePos n hL z)) ^ 2 :=
      (Finset.sum_image (f := fun z => (S.G_a_cell n (sitePos n hL z)) ^ 2)
        fun v₁ _ v₂ _ h => hinj h).symm
    have hG2_le : (mesh n) ^ 3 * ∑ z ∈ Wdiff, (S.G_a_cell n (sitePos n hL z)) ^ 2 ≤
        ∫ x in cube (2 * r), (S.G_a_cell n x) ^ 2 := by
      have hsub_W : ∀ z ∈ Wdiff, latCell n hL z ⊆ cube (2 * r) := fun z hz x hx => by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
        have hvW : supNorm (sitePos n hL v - c₀) ≤ r / 2 := by simpa [W] using hv
        have hv_sup : supNorm (sitePos n hL v) ≤ (K + 7 / 2) * r := by
          have htri : supNorm (sitePos n hL v) ≤ supNorm (sitePos n hL v - c₀) + supNorm c₀ := by
            simpa [sub_add_cancel] using supNorm_add_le (sitePos n hL v - c₀) c₀
          linarith
        have hsub_eq : sitePos n hL (u - v) = sitePos n hL u - sitePos n hL v :=
          sitePos_sub n hL u v hu_lt (by linarith)
        have hdiff_le : supNorm (sitePos n hL (u - v)) ≤ r := by
          rw [hsub_eq]
          calc supNorm (sitePos n hL u - sitePos n hL v)
              = supNorm ((sitePos n hL u - c₀) - (sitePos n hL v - c₀)) := by congr 1; abel
            _ ≤ supNorm (sitePos n hL u - c₀) + supNorm (sitePos n hL v - c₀) := supNorm_sub_le _ _
            _ ≤ r / 2 + r / 2 := add_le_add huW hvW
            _ = r := by ring
        have hd : supNorm (x - sitePos n hL (u - v)) ≤ mesh n / 2 :=
          supNorm_sub_sitePos_le_of_mem_latCellHO n hL (u - v) (latCell_subset_latCellHO _ _ _ hx)
        have htri : supNorm x ≤ supNorm (x - sitePos n hL (u - v)) + supNorm (sitePos n hL (u - v)) := by
          simpa [sub_add_cancel] using supNorm_add_le (x - sitePos n hL (u - v)) (sitePos n hL (u - v))
        change supNorm x ≤ 2 * r
        linarith
      exact latSum_le_setIntegral n hL Wdiff (fun z => (S.G_a_cell n (sitePos n hL z)) ^ 2)
        (fun x => (S.G_a_cell n x) ^ 2) (cube (2 * r)) (cube_measurableSet _)
        (G_a_cell_integrableOn_cube S hZ n hn1 (2 * r) (by positivity)).2
        (fun _ _ => sq_nonneg _) hsub_W
        (fun z _ x hx => by rw [cellFillInt_eq_on_latCell S n hL z hx])
    calc (mesh n) ^ 3 * ∑ v ∈ W, (S.S_lat n hL (u - v)) ^ 2
        ≤ (mesh n) ^ 3 * ∑ v ∈ W,
            (2 * (S.G_a_cell n (sitePos n hL (u - v))) ^ 2 + 2 * (hZ.C_Z * S.A_a n L) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (pow_pos ha_pos 3).le
      _ = 2 * ((mesh n) ^ 3 * ∑ z ∈ Wdiff, (S.G_a_cell n (sitePos n hL z)) ^ 2) +
            2 * (hZ.C_Z * S.A_a n L) ^ 2 * ((mesh n) ^ 3 * (W.card : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hG2_eq, Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ 2 * (∫ x in cube (2 * r), (S.G_a_cell n x) ^ 2) +
            2 * (hZ.C_Z * S.A_a n L) ^ 2 * (8 * r ^ 3) := by
          refine add_le_add (mul_le_mul_of_nonneg_left hG2_le (by norm_num))
            (mul_le_mul_of_nonneg_left hW_hi (by positivity))
      _ = 2 * (∫ x in cube (2 * r), (S.G_a_cell n x) ^ 2) +
            16 * r ^ 3 * (hZ.C_Z * S.A_a n L) ^ 2 := by ring
  let bracket : ℝ :=
    2 * (∫ x in cube (2 * r), (S.G_a_cell n x) ^ 2) +
      (12 * S.lam)⁻¹ + 16 * r ^ 3 * (hZ.C_Z * S.A_a n L) ^ 2
  have hbracket_bound : r ^ (-3 : ℝ) * bracket ≤ B_max * (S.A_a n r) ^ 2 / min r 1 :=
    lattice_bracket_bound S hZ n hn1 r L hr ha_r (by linarith) hAL_one
  have hterm_bound : ∀ (p₁ p₂ p₃ p₄ : LatSite n hL → ℝ),
      (∀ u ∈ W, 0 ≤ F p₁ u ∧ F p₁ u ≤ F_hi * S.A_a n r) →
      (∀ u ∈ W, 0 ≤ F p₂ u ∧ F p₂ u ≤ F_hi * S.A_a n r) →
      (∀ u ∈ W, 0 ≤ F p₃ u ∧ F p₃ u ≤ F_hi * S.A_a n r) →
      (∀ u ∈ W, 0 ≤ F p₄ u ∧ F p₄ u ≤ F_hi * S.A_a n r) →
      let H (fa fb : LatSite n hL → ℝ) (u v : LatSite n hL) :=
        F fa u * F fb v + F fa v * F fb u
      (mesh n) ^ 6 * ∑ u : LatSite n hL, ∑ v : LatSite n hL,
        w u * w v * (S.S_lat n hL (u - v)) ^ 2 * H p₁ p₂ u v * H p₃ p₄ u v +
      (12 * S.lam)⁻¹ * (mesh n) ^ 3 * ∑ u : LatSite n hL,
        (w u) ^ 2 * H p₁ p₂ u u * H p₃ p₄ u u ≤
      32 * F_hi ^ 4 * B_max * (S.A_a n r) ^ 6 / min r 1 := by
    intro p₁ p₂ p₃ p₄ hp₁ hp₂ hp₃ hp₄
    dsimp only
    have hH_bound : ∀ u ∈ W, ∀ v ∈ W,
        (F p₁ u * F p₂ v + F p₁ v * F p₂ u) * (F p₃ u * F p₄ v + F p₃ v * F p₄ u) ≤
          4 * F_hi ^ 4 * (S.A_a n r) ^ 4 := fun u hu v hv => by
      have h12 : F p₁ u * F p₂ v + F p₁ v * F p₂ u ≤ 2 * F_hi ^ 2 * (S.A_a n r) ^ 2 := by
        have a1 := mul_le_mul (hp₁ u hu).2 (hp₂ v hv).2 (hp₂ v hv).1 (by positivity)
        have a2 := mul_le_mul (hp₁ v hv).2 (hp₂ u hu).2 (hp₂ u hu).1 (by positivity)
        have hs : (F_hi * S.A_a n r) * (F_hi * S.A_a n r) + (F_hi * S.A_a n r) * (F_hi * S.A_a n r) =
            2 * F_hi ^ 2 * (S.A_a n r) ^ 2 := by ring
        linarith
      have h34 : F p₃ u * F p₄ v + F p₃ v * F p₄ u ≤ 2 * F_hi ^ 2 * (S.A_a n r) ^ 2 := by
        have a1 := mul_le_mul (hp₃ u hu).2 (hp₄ v hv).2 (hp₄ v hv).1 (by positivity)
        have a2 := mul_le_mul (hp₃ v hv).2 (hp₄ u hu).2 (hp₄ u hu).1 (by positivity)
        have hs : (F_hi * S.A_a n r) * (F_hi * S.A_a n r) + (F_hi * S.A_a n r) * (F_hi * S.A_a n r) =
            2 * F_hi ^ 2 * (S.A_a n r) ^ 2 := by ring
        linarith
      have h12_nn : 0 ≤ F p₁ u * F p₂ v + F p₁ v * F p₂ u :=
        add_nonneg (mul_nonneg (hp₁ u hu).1 (hp₂ v hv).1) (mul_nonneg (hp₁ v hv).1 (hp₂ u hu).1)
      have h34_nn : 0 ≤ F p₃ u * F p₄ v + F p₃ v * F p₄ u :=
        add_nonneg (mul_nonneg (hp₃ u hu).1 (hp₄ v hv).1) (mul_nonneg (hp₃ v hv).1 (hp₄ u hu).1)
      have hprod := mul_le_mul h12 h34 h34_nn (by positivity)
      linarith
    have hdouble : (mesh n) ^ 6 * ∑ u : LatSite n hL, ∑ v : LatSite n hL,
        w u * w v * (S.S_lat n hL (u - v)) ^ 2 *
          (F p₁ u * F p₂ v + F p₁ v * F p₂ u) * (F p₃ u * F p₄ v + F p₃ v * F p₄ u) ≤
        (32 * F_hi ^ 4 * (S.A_a n r) ^ 4) * r ^ (-3 : ℝ) *
          (2 * (∫ x in cube (2 * r), (S.G_a_cell n x) ^ 2) +
            16 * r ^ 3 * (hZ.C_Z * S.A_a n L) ^ 2) := by
      have hinner_v : ∀ u ∈ W,
          (mesh n) ^ 3 * ∑ v : LatSite n hL,
            w v * (S.S_lat n hL (u - v)) ^ 2 *
              ((F p₁ u * F p₂ v + F p₁ v * F p₂ u) * (F p₃ u * F p₄ v + F p₃ v * F p₄ u)) ≤
          (32 * F_hi ^ 4 * (S.A_a n r) ^ 4) * r ^ (-3 : ℝ) *
            (2 * (∫ x in cube (2 * r), (S.G_a_cell n x) ^ 2) +
              16 * r ^ 3 * (hZ.C_Z * S.A_a n L) ^ 2) := fun u hu => by
        have hsum_W : ∑ v : LatSite n hL,
            w v * (S.S_lat n hL (u - v)) ^ 2 *
              ((F p₁ u * F p₂ v + F p₁ v * F p₂ u) * (F p₃ u * F p₄ v + F p₃ v * F p₄ u)) =
            ∑ v ∈ W, w v * (S.S_lat n hL (u - v)) ^ 2 *
              ((F p₁ u * F p₂ v + F p₁ v * F p₂ u) * (F p₃ u * F p₄ v + F p₃ v * F p₄ u)) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ W) fun v _ hvW => ?_
          have hw0 : w v = 0 := by dsimp [w]; simp [hvW]
          simp [hw0]
        rw [hsum_W]
        calc (mesh n) ^ 3 * ∑ v ∈ W,
              w v * (S.S_lat n hL (u - v)) ^ 2 *
                ((F p₁ u * F p₂ v + F p₁ v * F p₂ u) * (F p₃ u * F p₄ v + F p₃ v * F p₄ u))
            ≤ (mesh n) ^ 3 * ∑ v ∈ W,
                (8 * r ^ (-3 : ℝ)) * (S.S_lat n hL (u - v)) ^ 2 *
                  (4 * F_hi ^ 4 * (S.A_a n r) ^ 4) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v hv => ?_) (pow_pos ha_pos 3).le
              have hHnn : 0 ≤ (F p₁ u * F p₂ v + F p₁ v * F p₂ u) *
                  (F p₃ u * F p₄ v + F p₃ v * F p₄ u) :=
                mul_nonneg
                  (add_nonneg (mul_nonneg (hp₁ u hu).1 (hp₂ v hv).1) (mul_nonneg (hp₁ v hv).1 (hp₂ u hu).1))
                  (add_nonneg (mul_nonneg (hp₃ u hu).1 (hp₄ v hv).1) (mul_nonneg (hp₃ v hv).1 (hp₄ u hu).1))
              exact mul_le_mul
                (mul_le_mul_of_nonneg_right (hw_le v) (sq_nonneg _))
                (hH_bound u hu v hv) hHnn (by positivity)
          _ = (32 * F_hi ^ 4 * (S.A_a n r) ^ 4) * r ^ (-3 : ℝ) *
                ((mesh n) ^ 3 * ∑ v ∈ W, (S.S_lat n hL (u - v)) ^ 2) := by
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun v _ => by ring
          _ ≤ (32 * F_hi ^ 4 * (S.A_a n r) ^ 4) * r ^ (-3 : ℝ) *
                (2 * (∫ x in cube (2 * r), (S.G_a_cell n x) ^ 2) +
                  16 * r ^ 3 * (hZ.C_Z * S.A_a n L) ^ 2) :=
              mul_le_mul_of_nonneg_left (hS2_sum u hu) (by positivity)
      have hfact : (mesh n) ^ 6 * ∑ u : LatSite n hL, ∑ v : LatSite n hL,
          w u * w v * (S.S_lat n hL (u - v)) ^ 2 *
            (F p₁ u * F p₂ v + F p₁ v * F p₂ u) * (F p₃ u * F p₄ v + F p₃ v * F p₄ u) =
          (mesh n) ^ 3 * ∑ u : LatSite n hL, w u *
            ((mesh n) ^ 3 * ∑ v : LatSite n hL, w v * (S.S_lat n hL (u - v)) ^ 2 *
              ((F p₁ u * F p₂ v + F p₁ v * F p₂ u) * (F p₃ u * F p₄ v + F p₃ v * F p₄ u))) := by
        have h1 : ∀ u : LatSite n hL,
            ∑ v : LatSite n hL, w u * w v * (S.S_lat n hL (u - v)) ^ 2 *
              (F p₁ u * F p₂ v + F p₁ v * F p₂ u) * (F p₃ u * F p₄ v + F p₃ v * F p₄ u) =
            w u * ∑ v : LatSite n hL, w v * (S.S_lat n hL (u - v)) ^ 2 *
              ((F p₁ u * F p₂ v + F p₁ v * F p₂ u) * (F p₃ u * F p₄ v + F p₃ v * F p₄ u)) := fun u => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
        simp_rw [h1]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by ring
      rw [hfact]
      calc (mesh n) ^ 3 * ∑ u : LatSite n hL, w u *
            ((mesh n) ^ 3 * ∑ v : LatSite n hL, w v * (S.S_lat n hL (u - v)) ^ 2 *
              ((F p₁ u * F p₂ v + F p₁ v * F p₂ u) * (F p₃ u * F p₄ v + F p₃ v * F p₄ u)))
          ≤ (mesh n) ^ 3 * ∑ u : LatSite n hL, w u *
              ((32 * F_hi ^ 4 * (S.A_a n r) ^ 4) * r ^ (-3 : ℝ) *
                (2 * (∫ x in cube (2 * r), (S.G_a_cell n x) ^ 2) +
                  16 * r ^ 3 * (hZ.C_Z * S.A_a n L) ^ 2)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => ?_) (pow_pos ha_pos 3).le
            by_cases hu : u ∈ W
            · exact mul_le_mul_of_nonneg_left (hinner_v u hu) (hw_nn u)
            · have hw0 : w u = 0 := by dsimp [w]; simp [hu]
              simp [hw0]
        _ = ((mesh n) ^ 3 * ∑ u : LatSite n hL, w u) *
              ((32 * F_hi ^ 4 * (S.A_a n r) ^ 4) * r ^ (-3 : ℝ) *
                (2 * (∫ x in cube (2 * r), (S.G_a_cell n x) ^ 2) +
                  16 * r ^ 3 * (hZ.C_Z * S.A_a n L) ^ 2)) := by
            rw [← Finset.sum_mul]; ring
        _ = (32 * F_hi ^ 4 * (S.A_a n r) ^ 4) * r ^ (-3 : ℝ) *
              (2 * (∫ x in cube (2 * r), (S.G_a_cell n x) ^ 2) +
                16 * r ^ 3 * (hZ.C_Z * S.A_a n L) ^ 2) := by rw [hw_sum, one_mul]
    have hdiag : (12 * S.lam)⁻¹ * (mesh n) ^ 3 * ∑ u : LatSite n hL,
        (w u) ^ 2 * (F p₁ u * F p₂ u + F p₁ u * F p₂ u) *
          (F p₃ u * F p₄ u + F p₃ u * F p₄ u) ≤
        (32 * F_hi ^ 4 * (S.A_a n r) ^ 4) * r ^ (-3 : ℝ) * (12 * S.lam)⁻¹ := by
      have hlam_nn : 0 ≤ (12 * S.lam)⁻¹ := by have := S.hlam; positivity
      calc (12 * S.lam)⁻¹ * (mesh n) ^ 3 * ∑ u : LatSite n hL,
            (w u) ^ 2 * (F p₁ u * F p₂ u + F p₁ u * F p₂ u) *
              (F p₃ u * F p₄ u + F p₃ u * F p₄ u)
          ≤ (12 * S.lam)⁻¹ * (mesh n) ^ 3 * ∑ u : LatSite n hL,
              w u * (8 * r ^ (-3 : ℝ)) * (4 * F_hi ^ 4 * (S.A_a n r) ^ 4) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => ?_) (by positivity)
            by_cases hu : u ∈ W
            · have hHnn : 0 ≤ (F p₁ u * F p₂ u + F p₁ u * F p₂ u) *
                  (F p₃ u * F p₄ u + F p₃ u * F p₄ u) :=
                mul_nonneg
                  (add_nonneg (mul_nonneg (hp₁ u hu).1 (hp₂ u hu).1) (mul_nonneg (hp₁ u hu).1 (hp₂ u hu).1))
                  (add_nonneg (mul_nonneg (hp₃ u hu).1 (hp₄ u hu).1) (mul_nonneg (hp₃ u hu).1 (hp₄ u hu).1))
              have hw2 : (w u) ^ 2 ≤ w u * (8 * r ^ (-3 : ℝ)) := by
                rw [sq]; exact mul_le_mul_of_nonneg_left (hw_le u) (hw_nn u)
              have hm := mul_le_mul hw2 (hH_bound u hu u hu) hHnn (by positivity)
              linarith
            · have hw0 : w u = 0 := by dsimp [w]; simp [hu]
              simp [hw0]
        _ = ((mesh n) ^ 3 * ∑ u : LatSite n hL, w u) *
              ((32 * F_hi ^ 4 * (S.A_a n r) ^ 4) * r ^ (-3 : ℝ) * (12 * S.lam)⁻¹) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ => by ring
        _ = (32 * F_hi ^ 4 * (S.A_a n r) ^ 4) * r ^ (-3 : ℝ) * (12 * S.lam)⁻¹ := by
            rw [hw_sum, one_mul]
    calc (mesh n) ^ 6 * ∑ u : LatSite n hL, ∑ v : LatSite n hL,
          w u * w v * (S.S_lat n hL (u - v)) ^ 2 *
            (F p₁ u * F p₂ v + F p₁ v * F p₂ u) * (F p₃ u * F p₄ v + F p₃ v * F p₄ u) +
        (12 * S.lam)⁻¹ * (mesh n) ^ 3 * ∑ u : LatSite n hL,
          (w u) ^ 2 * (F p₁ u * F p₂ u + F p₁ u * F p₂ u) *
            (F p₃ u * F p₄ u + F p₃ u * F p₄ u)
        ≤ (32 * F_hi ^ 4 * (S.A_a n r) ^ 4) * (r ^ (-3 : ℝ) * bracket) := by
          have hsum := add_le_add hdouble hdiag
          refine hsum.trans_eq ?_
          dsimp [bracket]; ring
      _ ≤ (32 * F_hi ^ 4 * (S.A_a n r) ^ 4) * (B_max * (S.A_a n r) ^ 2 / min r 1) :=
          mul_le_mul_of_nonneg_left hbracket_bound (by positivity)
      _ = 32 * F_hi ^ 4 * B_max * (S.A_a n r) ^ 6 / min r 1 := by ring
  have hF1_b : ∀ u ∈ W, 0 ≤ F h₁ u ∧ F h₁ u ≤ F_hi * S.A_a n r := fun u hu =>
    ⟨le_trans (by positivity) (hF_bounds g₁ hsub₁ hnn₁ hM₁ u hu).1,
     (hF_bounds g₁ hsub₁ hnn₁ hM₁ u hu).2⟩
  have hF2_b : ∀ u ∈ W, 0 ≤ F h₂ u ∧ F h₂ u ≤ F_hi * S.A_a n r := fun u hu =>
    ⟨le_trans (by positivity) (hF_bounds g₂ hsub₂ hnn₂ hM₂ u hu).1,
     (hF_bounds g₂ hsub₂ hnn₂ hM₂ u hu).2⟩
  have hF3_b : ∀ u ∈ W, 0 ≤ F h₃ u ∧ F h₃ u ≤ F_hi * S.A_a n r := fun u hu =>
    ⟨le_trans (by positivity) (hF_bounds g₃ hsub₃ hnn₃ hM₃ u hu).1,
     (hF_bounds g₃ hsub₃ hnn₃ hM₃ u hu).2⟩
  have hF4_b : ∀ u ∈ W, 0 ≤ F h₄ u ∧ F h₄ u ≤ F_hi * S.A_a n r := fun u hu =>
    ⟨le_trans (by positivity) (hF_bounds g₄ hsub₄ hnn₄ hM₄ u hu).1,
     (hF_bounds g₄ hsub₄ hnn₄ hM₄ u hu).2⟩
  have ht1 := hterm_bound h₁ h₂ h₃ h₄ hF1_b hF2_b hF3_b hF4_b
  have ht2 := hterm_bound h₁ h₃ h₂ h₄ hF1_b hF3_b hF2_b hF4_b
  have hDnn : 0 ≤ latticeNegHalfCum4 n hL S.lam (S.b_c n) h₁ h₂ h₃ h₄ :=
    (hK.paired_upper n hL hn1 (S.b_c n) h₁ h₂ h₃ h₄
      (fun x => hnn₁ _) (fun x => hnn₂ _) (fun x => hnn₃ _) (fun x => hnn₄ _)).1
  have hRHS_le :
      F_lo ^ 8 * (S.A_a n r) ^ 8 ≤
        latticeNegHalfCum4 n hL S.lam (S.b_c n) h₁ h₂ h₃ h₄ *
          (64 * F_hi ^ 4 * B_max * (S.A_a n r) ^ 6 / min r 1) := by
    refine hLHS.trans (h4row.trans ?_)
    exact mul_le_mul_of_nonneg_left ((add_le_add ht1 ht2).trans_eq (by ring)) hDnn
  have hmin_pos : 0 < min r 1 := lt_min hr zero_lt_one
  have hden_pos : 0 < 64 * F_hi ^ 4 * B_max * (S.A_a n r) ^ 6 / min r 1 := by positivity
  have hdiv := (div_le_iff₀ hden_pos).mpr hRHS_le
  refine le_trans ?_ hdiv
  field_simp
  ring_nf
  exact le_rfl

/-- Shape-uniform fourth-cumulant lower bound `(3.2)` (the paper, §3):
for any `K > 0`, there exists `c_K > 0` (independent of profile shapes) such that for any
four profiles supported in `Q_K` and any `r > 0`,
`c_K * A(r)² * min(r, 1) ≤ -(1/2) cum(X_r(f₁), ..., X_r(f₄))`. -/
theorem fourth_cumulant_uniform_lower
    (S : Phi4Setup)
    (hZ : ZhaoInputs S)
    (hK : Goel261KInputs S)
    (hH : HuangInputs S)
    (hG : Goel287Inputs S)
    (st1 : Step1Result S)
    (K : ℝ) (hKpos : 0 < K) :
    ∃ c_K : ℝ, 0 < c_K ∧
      ∀ f₁ f₂ f₃ f₄ : RealTest,
        IsProfile f₁ → IsProfile f₂ → IsProfile f₃ → IsProfile f₄ →
        tsupport (f₁ : E3 → ℝ) ⊆ cube K → tsupport (f₂ : E3 → ℝ) ⊆ cube K →
        tsupport (f₃ : E3 → ℝ) ⊆ cube K → tsupport (f₄ : E3 → ℝ) ⊆ cube K →
        ∀ (r : ℝ) (hr : 0 < r),
          c_K * (cubeAverage st1.G r) ^ 2 * min r 1 ≤
            (-1 / 2 : ℝ) * fieldFourthCumulant S.criticalLaw
              (dilateTest r hr f₁) (dilateTest r hr f₂)
              (dilateTest r hr f₃) (dilateTest r hr f₄) := by
  have hcZ : 0 < hZ.c_Z := hZ.hc_Z
  have hCZ : 0 < hZ.C_Z := hZ.hC_Z
  let c_lo : ℝ := hZ.c_Z / (hZ.C_Z * (2 * K + 4) ^ ((3 : ℝ) / 2))
  have hc_lo : 0 < c_lo := by dsimp [c_lo]; positivity
  let C_hi : ℝ := hZ.C_Z / hZ.c_Z
  have hC_hi : 0 < C_hi := by dsimp [C_hi]; positivity
  let F_lo : ℝ := c_lo / 4
  have hF_lo : 0 < F_lo := by dsimp [F_lo]; positivity
  let F_hi : ℝ := 2 * (C_hi + c_lo / 2)
  have hF_hi : 0 < F_hi := by dsimp [F_hi]; positivity
  let B_ge : ℝ := 4 * hZ.C_Z / hZ.c_Z ^ 2 + 16
  let B_lt : ℝ := (4 * hZ.C_Z ^ 3 / hZ.c_Z ^ 2 + 16 * hZ.C_Z ^ 2) / hZ.c_Z ^ 2
  let B_max : ℝ := max B_ge B_lt
  have hB_ge : 0 < B_ge := by dsimp [B_ge]; positivity
  have hB_max : 0 < B_max := lt_of_lt_of_le hB_ge (le_max_left _ _)
  let c_K : ℝ := F_lo ^ 8 / (64 * F_hi ^ 4 * B_max)
  have hc_K : 0 < c_K := by dsimp [c_K]; positivity
  obtain ⟨halfL₀, htc⟩ := torus_comp_sitePos S hZ
  obtain ⟨_, n_seq, _, hn_top, _, hA_tend, _⟩ := st1.hlattice_diag
  refine ⟨c_K, hc_K, fun f₁ f₂ f₃ f₄ hf₁ hf₂ hf₃ hf₄ hK₁ hK₂ hK₃ hK₄ r hr => ?_⟩
  set g₁ := dilateTest r hr f₁
  set g₂ := dilateTest r hr f₂
  set g₃ := dilateTest r hr f₃
  set g₄ := dilateTest r hr f₄
  obtain ⟨hs₁, hsub₁, hnn₁, hint₁⟩ := dilateTest_props r hr K f₁ hf₁ hK₁
  obtain ⟨hs₂, hsub₂, hnn₂, hint₂⟩ := dilateTest_props r hr K f₂ hf₂ hK₂
  obtain ⟨hs₃, hsub₃, hnn₃, hint₃⟩ := dilateTest_props r hr K f₃ hf₃ hK₃
  obtain ⟨hs₄, hsub₄, hnn₄, hint₄⟩ := dilateTest_props r hr K f₄ hf₄ hK₄
  obtain ⟨k_cum, _, hcum_stage1, hcum_stage2⟩ :=
    two_stage_negHalfCum4_tendsto S hZ hH hG g₁ g₂ g₃ g₄ hs₁ hs₂ hs₃ hs₄ hnn₁ hnn₂ hnn₃ hnn₄
  let L_req : ℝ := max (max (10 * (2 * K + 6) * r) (2 * r + 4))
    ((hZ.C_Z / (hZ.c_Z * min (c_lo / 2) 1)) * r + 1)
  have hpow_top : Tendsto (fun k : ℕ => (2 : ℝ) ^ (k + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).comp (tendsto_add_atTop_nat 1)
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp (hpow_top.eventually (eventually_ge_atTop L_req))
  obtain ⟨k₂, hk₂⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℝ)) (by norm_num)).eventually
      (eventually_ge_atTop ((halfL₀ : ℝ) + 1)))
  let k_big : ℕ := max k_cum (max k₁ k₂)
  have htor_bound : ∀ k, k_big ≤ k →
      c_K * (cubeAverage st1.G r) ^ 2 * min r 1 ≤
        (-1 / 2 : ℝ) * fieldFourthCumulant (S.torusLaw k S.mu_c) g₁ g₂ g₃ g₄ := by
    intro k hk
    set hL := dyadicHalf k
    set L : ℝ := (evenSide hL : ℝ)
    have hL_ge : L_req ≤ L := by
      dsimp only [L, hL]; rw [evenSide_dyadicHalf]
      exact hk₁ k (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk)
    have hhL_ge : halfL₀ ≤ hL := by
      have h1 := hk₂ k (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk)
      have h2 : halfL₀ + 1 ≤ 2 ^ k := by exact_mod_cast h1
      unfold hL dyadicHalf; omega
    have hL_K : 10 * (2 * K + 6) * r ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL_ge
    have hL_r : 2 * r + 4 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL_ge
    have hL_err : (hZ.C_Z / (hZ.c_Z * min (c_lo / 2) 1)) * r ≤ L := by
      have := le_trans (le_max_right _ _) hL_ge; linarith
    have hg_sub4 : ∀ (g : RealTest), tsupport (g : E3 → ℝ) ⊆ cube (K * r) →
        tsupport (g : E3 → ℝ) ⊆ cube (L / 4) := fun g hg x hx => by
      have h1 : supNorm x ≤ K * r := hg hx
      have hKr_pos : 0 < K * r := mul_pos hKpos hr
      change supNorm x ≤ L / 4
      linarith
    obtain ⟨n₀, hn₀⟩ := htc hL hhL_ge
    have hriem_ev : ∀ (g : RealTest), HasCompactSupport (g : E3 → ℝ) →
        tsupport (g : E3 → ℝ) ⊆ cube (K * r) → (∫ x : E3, g x = 1) →
        ∀ᶠ n in atTop,
          (1 / 2 : ℝ) ≤ (mesh n) ^ 3 * ∑ x : LatSite n hL, g (sitePos n hL x) ∧
          (mesh n) ^ 3 * ∑ x : LatSite n hL, g (sitePos n hL x) ≤ 2 := fun g hsg hsubg hintg => by
      have hr_tend := riemann_sum_tendsto hL g hsg (hg_sub4 g hsubg)
      rw [hintg] at hr_tend
      exact (hr_tend.eventually (Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)))
    have hev_n : ∀ᶠ n in atTop,
        max 1 n₀ ≤ n ∧
        mesh n ≤ r / 4 ∧
        ((1 / 2 : ℝ) ≤ (mesh n) ^ 3 * ∑ x : LatSite n hL, g₁ (sitePos n hL x) ∧
          (mesh n) ^ 3 * ∑ x : LatSite n hL, g₁ (sitePos n hL x) ≤ 2) ∧
        ((1 / 2 : ℝ) ≤ (mesh n) ^ 3 * ∑ x : LatSite n hL, g₂ (sitePos n hL x) ∧
          (mesh n) ^ 3 * ∑ x : LatSite n hL, g₂ (sitePos n hL x) ≤ 2) ∧
        ((1 / 2 : ℝ) ≤ (mesh n) ^ 3 * ∑ x : LatSite n hL, g₃ (sitePos n hL x) ∧
          (mesh n) ^ 3 * ∑ x : LatSite n hL, g₃ (sitePos n hL x) ≤ 2) ∧
        ((1 / 2 : ℝ) ≤ (mesh n) ^ 3 * ∑ x : LatSite n hL, g₄ (sitePos n hL x) ∧
          (mesh n) ^ 3 * ∑ x : LatSite n hL, g₄ (sitePos n hL x) ≤ 2) := by
      refine (eventually_ge_atTop (max 1 n₀)).and <|
        (mesh_tendsto_zero.eventually (ge_mem_nhds (by positivity))).and <|
        (hriem_ev g₁ hs₁ hsub₁ hint₁).and <|
        (hriem_ev g₂ hs₂ hsub₂ hint₂).and <|
        (hriem_ev g₃ hs₃ hsub₃ hint₃).and (hriem_ev g₄ hs₄ hsub₄ hint₄)
    have hev_j : ∀ᶠ j in atTop,
        c_K * (S.A_a (n_seq j) r) ^ 2 * min r 1 ≤
          latticeNegHalfCum4 (n_seq j) hL S.lam (S.b_c (n_seq j))
            (fun x => g₁ (sitePos (n_seq j) hL x))
            (fun x => g₂ (sitePos (n_seq j) hL x))
            (fun x => g₃ (sitePos (n_seq j) hL x))
            (fun x => g₄ (sitePos (n_seq j) hL x)) := by
      filter_upwards [hn_top.eventually hev_n] with j hj
      obtain ⟨hSnn, hinner, _⟩ := hn₀ (n_seq j) hj.1
      exact lattice_four_row_lower S hZ hK K hKpos r hr (n_seq j) hL
        (le_trans (le_max_left _ _) hj.1) hj.2.1 hSnn hinner hL_K hL_r hL_err
        g₁ g₂ g₃ g₄ hsub₁ hsub₂ hsub₃ hsub₄ hnn₁ hnn₂ hnn₃ hnn₄
        hj.2.2.1 hj.2.2.2.1 hj.2.2.2.2.1 hj.2.2.2.2.2
    have hLHS_tend : Tendsto (fun j => c_K * (S.A_a (n_seq j) r) ^ 2 * min r 1)
        atTop (𝓝 (c_K * (cubeAverage st1.G r) ^ 2 * min r 1)) :=
      (((hA_tend r hr).pow 2).const_mul c_K).mul_const (min r 1)
    have hRHS_tend : Tendsto
        (fun j => latticeNegHalfCum4 (n_seq j) hL S.lam (S.b_c (n_seq j))
          (fun x => g₁ (sitePos (n_seq j) hL x))
          (fun x => g₂ (sitePos (n_seq j) hL x))
          (fun x => g₃ (sitePos (n_seq j) hL x))
          (fun x => g₄ (sitePos (n_seq j) hL x)))
        atTop (𝓝 ((-1 / 2 : ℝ) * fieldFourthCumulant (S.torusLaw k S.mu_c) g₁ g₂ g₃ g₄)) :=
      (hcum_stage1 k (le_trans (le_max_left _ _) hk)).comp hn_top
    exact le_of_tendsto_of_tendsto hLHS_tend hRHS_tend hev_j
  exact ge_of_tendsto hcum_stage2 (eventually_atTop.mpr ⟨k_big, htor_bound⟩)

/-! ## Section 4: Proof of `fourth_cumulant_two_sided` -/

private lemma latSum_le_setIntegral_ae (n halfL : ℕ) (T : Finset (LatSite n halfL))
    (g : LatSite n halfL → ℝ) (φ : E3 → ℝ) (E : Set E3) (hE : MeasurableSet E)
    (hφ_int : IntegrableOn φ E volume)
    (hφ_nn : ∀ x ∈ E, 0 ≤ φ x)
    (hsub : ∀ z ∈ T, latCell n halfL z ⊆ E)
    (hle : ∀ z ∈ T, ∀ᵐ x ∂(volume.restrict (latCell n halfL z)), g z ≤ φ x) :
    (mesh n) ^ 3 * ∑ z ∈ T, g z ≤ ∫ x in E, φ x := by
  have hunion_sub : (⋃ z ∈ (T : Set (LatSite n halfL)), latCell n halfL z) ⊆ E :=
    Set.iUnion₂_subset hsub
  have hdisj : Set.PairwiseDisjoint (T : Set (LatSite n halfL)) (latCell n halfL) :=
    fun z₁ _ z₂ _ hne => latCell_pairwiseDisjoint n halfL hne
  have hmeas : ∀ z ∈ T, MeasurableSet (latCell n halfL z) := fun z _ => latCell_measurableSet n halfL z
  have hcell_int : ∀ z ∈ T, IntegrableOn φ (latCell n halfL z) volume :=
    fun z hz => hφ_int.mono_set (hsub z hz)
  have hterm : ∀ z ∈ T, (mesh n) ^ 3 * g z ≤ ∫ x in latCell n halfL z, φ x := by
    intro z hz
    have hconst : (mesh n) ^ 3 * g z = ∫ _ in latCell n halfL z, g z := by
      rw [setIntegral_const, Measure.real, latCell_volume,
        ENNReal.toReal_ofReal (pow_nonneg (mesh_pos n).le 3), smul_eq_mul]
    rw [hconst]
    have hconst_int : IntegrableOn (fun _ : E3 => g z) (latCell n halfL z) volume :=
      integrableOn_const (hs := by rw [latCell_volume]; exact ENNReal.ofReal_ne_top)
    exact setIntegral_mono_ae_restrict hconst_int (hcell_int z hz) (hle z hz)
  calc (mesh n) ^ 3 * ∑ z ∈ T, g z
      = ∑ z ∈ T, (mesh n) ^ 3 * g z := Finset.mul_sum _ _ _
    _ ≤ ∑ z ∈ T, ∫ x in latCell n halfL z, φ x := Finset.sum_le_sum hterm
    _ = ∫ x in ⋃ z ∈ (T : Set (LatSite n halfL)), latCell n halfL z, φ x :=
        (integral_biUnion_finset T hmeas hdisj hcell_int).symm
    _ ≤ ∫ x in E, φ x :=
        setIntegral_mono_set hφ_int (ae_restrict_of_forall_mem hE hφ_nn)
          (Eventually.of_forall hunion_sub)

private lemma integral_inv_norm_closedBall_scaling {R r : ℝ} (_hR : 0 < R) (hr : 0 < r) :
    ∫ p in Metric.closedBall (0 : E3) (R * r), ‖p‖ ^ (-1 : ℝ) =
      r ^ 2 * ∫ q in Metric.closedBall (0 : E3) R, ‖q‖ ^ (-1 : ℝ) := by
  have h1 : ∀ (s : ℝ), ∫ p in Metric.closedBall (0 : E3) s, ‖p‖ ^ (-1 : ℝ) =
      ∫ p : E3, (Metric.closedBall (0 : E3) s).indicator (fun p : E3 => ‖p‖ ^ (-1 : ℝ)) p :=
    fun s => (integral_indicator Metric.isClosed_closedBall.measurableSet).symm
  rw [h1 (R * r), h1 R]
  have hcomp := Measure.integral_comp_smul (μ := (volume : Measure E3))
    (f := (Metric.closedBall (0 : E3) (R * r)).indicator (fun p : E3 => ‖p‖ ^ (-1 : ℝ))) r
  have hdim : Module.finrank ℝ E3 = 3 := by simp [E3]
  rw [hdim, smul_eq_mul, abs_of_pos (inv_pos.mpr (pow_pos hr 3))] at hcomp
  have hfeq : (fun q : E3 => (Metric.closedBall (0 : E3) (R * r)).indicator (fun p : E3 => ‖p‖ ^ (-1 : ℝ)) (r • q)) =
      fun q : E3 => r ^ (-1 : ℝ) * (Metric.closedBall (0 : E3) R).indicator (fun q : E3 => ‖q‖ ^ (-1 : ℝ)) q := by
    funext q
    have hiff : r • q ∈ Metric.closedBall (0 : E3) (R * r) ↔ q ∈ Metric.closedBall (0 : E3) R := by
      simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le]
      constructor
      · intro h; nlinarith
      · intro h; nlinarith
    by_cases hq : q ∈ Metric.closedBall (0 : E3) R
    · rw [Set.indicator_of_mem (hiff.mpr hq), Set.indicator_of_mem hq,
        norm_smul, Real.norm_of_nonneg hr.le, Real.mul_rpow hr.le (norm_nonneg q)]
    · rw [Set.indicator_of_notMem (fun h => hq (hiff.mp h)), Set.indicator_of_notMem hq, mul_zero]
  rw [hfeq, integral_const_mul] at hcomp
  have hmul := congrArg (fun t => r ^ 3 * t) hcomp
  rw [← mul_assoc (r ^ 3) (r ^ 3)⁻¹, mul_inv_cancel₀ (pow_pos hr 3).ne', one_mul] at hmul
  rw [← hmul]
  have hrpow : r ^ 3 * r ^ (-1 : ℝ) = r ^ 2 := by
    rw [← Real.rpow_natCast r 3, ← Real.rpow_add hr]
    norm_num
  calc r ^ 3 * (r ^ (-1 : ℝ) * ∫ q : E3, (Metric.closedBall (0 : E3) R).indicator (fun q => ‖q‖ ^ (-1 : ℝ)) q)
      = (r ^ 3 * r ^ (-1 : ℝ)) * ∫ q : E3, (Metric.closedBall (0 : E3) R).indicator (fun q => ‖q‖ ^ (-1 : ℝ)) q := by
        ring
    _ = r ^ 2 * ∫ q : E3, (Metric.closedBall (0 : E3) R).indicator (fun q => ‖q‖ ^ (-1 : ℝ)) q := by
        rw [hrpow]

private lemma integrable_inv_one_add_norm_pow_four :
    Integrable (fun q : E3 => (1 + ‖q‖) ^ (-4 : ℝ)) volume := by
  have hcont : Continuous (fun q : E3 => (1 + ‖q‖) ^ (-4 : ℝ)) := by
    refine Continuous.rpow_const (continuous_const.add continuous_norm) fun q => ?_
    left; linarith [norm_nonneg q]
  have hin : IntegrableOn (fun q : E3 => (1 + ‖q‖) ^ (-4 : ℝ)) (Metric.closedBall (0 : E3) 1) volume := by
    have hfin : volume (Metric.closedBall (0 : E3) 1) ≠ ⊤ :=
      (measure_closedBall_lt_top (x := (0 : E3)) (r := 1)).ne
    refine (integrableOn_const (C := (1 : ℝ)) (hs := hfin)).mono'
      hcont.aestronglyMeasurable
      (ae_restrict_of_forall_mem Metric.isClosed_closedBall.measurableSet fun q _ => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [norm_nonneg q]) _),
      Real.rpow_neg (by linarith [norm_nonneg q]), Real.rpow_ofNat]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [norm_nonneg q]))
  have hout : IntegrableOn (fun q : E3 => (1 + ‖q‖) ^ (-4 : ℝ)) (Metric.closedBall (0 : E3) 1)ᶜ volume := by
    have hdom := integrableOn_norm_rpow_compl_closedBall (p := 4) (R := 1) (by norm_num) zero_lt_one
    refine hdom.mono' hcont.aestronglyMeasurable
      (ae_restrict_of_forall_mem Metric.isClosed_closedBall.measurableSet.compl fun q hq => ?_)
    rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hq
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [norm_nonneg q]) _),
      Real.rpow_neg (by linarith [norm_nonneg q]), Real.rpow_neg (norm_nonneg q),
      Real.rpow_ofNat, Real.rpow_ofNat]
    exact inv_anti₀ (pow_pos (by linarith) 4) (pow_le_pow_left₀ (norm_nonneg q) (by linarith) 4)
  rw [← integrableOn_univ, ← Set.union_compl_self (Metric.closedBall (0 : E3) 1)]
  exact hin.union hout

private lemma integrable_and_integral_inv_add_norm_pow_four {r : ℝ} (hr : 0 < r) :
    Integrable (fun p : E3 => (r + ‖p‖) ^ (-4 : ℝ)) volume ∧
    ∫ p : E3, (r + ‖p‖) ^ (-4 : ℝ) = r⁻¹ * ∫ q : E3, (1 + ‖q‖) ^ (-4 : ℝ) := by
  have h1 := integrable_inv_one_add_norm_pow_four
  have hcomp_int : Integrable (fun p : E3 => (r + ‖p‖) ^ (-4 : ℝ)) volume := by
    have hsm : Integrable (fun p : E3 => (1 + ‖r⁻¹ • p‖) ^ (-4 : ℝ)) volume :=
      h1.comp_smul (inv_ne_zero hr.ne')
    refine (hsm.const_mul (r ^ (-4 : ℝ))).congr (Eventually.of_forall fun p => ?_)
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← Real.mul_rpow hr.le (by positivity)]
    congr 1; field_simp
  refine ⟨hcomp_int, ?_⟩
  have hcomp := Measure.integral_comp_smul (μ := (volume : Measure E3))
    (f := fun p : E3 => (r + ‖p‖) ^ (-4 : ℝ)) r
  have hdim : Module.finrank ℝ E3 = 3 := by simp [E3]
  rw [hdim, smul_eq_mul, abs_of_pos (inv_pos.mpr (pow_pos hr 3))] at hcomp
  have hfeq : (fun q : E3 => (r + ‖r • q‖) ^ (-4 : ℝ)) =
      fun q : E3 => r ^ (-4 : ℝ) * (1 + ‖q‖) ^ (-4 : ℝ) := by
    funext q
    rw [norm_smul, Real.norm_of_nonneg hr.le, ← mul_one_add,
      Real.mul_rpow hr.le (by linarith [norm_nonneg q])]
  rw [hfeq, integral_const_mul] at hcomp
  have hmul := congrArg (fun t => r ^ 3 * t) hcomp
  rw [← mul_assoc (r ^ 3) (r ^ 3)⁻¹, mul_inv_cancel₀ (pow_pos hr 3).ne', one_mul] at hmul
  rw [← hmul]
  have hrpow : r ^ 3 * r ^ (-4 : ℝ) = r⁻¹ := by
    rw [← Real.rpow_natCast r 3, ← Real.rpow_add hr]
    norm_num
    exact Real.rpow_neg_one r
  calc r ^ 3 * (r ^ (-4 : ℝ) * ∫ q : E3, (1 + ‖q‖) ^ (-4 : ℝ))
      = (r ^ 3 * r ^ (-4 : ℝ)) * ∫ q : E3, (1 + ‖q‖) ^ (-4 : ℝ) := by ring
    _ = r⁻¹ * ∫ q : E3, (1 + ‖q‖) ^ (-4 : ℝ) := by rw [hrpow]

/-- Pointwise decay of lattice convolution `F(x) ≤ B / (r + |sitePos x|_∞)` for `0 < r < 1`. -/
private lemma lattice_conv_decay
    (S : Phi4Setup) (K r M C_S : ℝ)
    (hK1 : 1 ≤ K) (hr : 0 < r) (hr1 : r < 1) (hM1 : 1 ≤ M) (hC_S : 0 < C_S)
    (n hL : ℕ) (ha_r4 : mesh n ≤ r / 4) (hL20K : 20 * K ≤ (evenSide hL : ℝ))
    (hSnn : ∀ z : LatSite n hL, 0 ≤ S.S_lat n hL z)
    (hSbound : ∀ z : LatSite n hL,
      S.S_lat n hL z ≤ C_S / max (supNorm (sitePos n hL z)) (mesh n))
    (f : RealTest) (hf : IsProfile f) (hKf : tsupport (f : E3 → ℝ) ⊆ cube K)
    (hfM : ∀ x, f x ≤ M) (x : LatSite n hL) :
    let R_ball : ℝ := 4 * Real.sqrt 3 * K
    let I₁ : ℝ := ∫ q in Metric.closedBall (0 : E3) R_ball, ‖q‖ ^ (-1 : ℝ)
    let B : ℝ := max (3 * C_S * (M * (2 * (K + 1)) ^ 3))
      ((2 * K + 1) * (2 * Real.sqrt 3 * M * C_S * I₁))
    0 ≤ latticeConv n hL (S.S_lat n hL) (fun y => dilateTest r hr f (sitePos n hL y)) x ∧
    latticeConv n hL (S.S_lat n hL) (fun y => dilateTest r hr f (sitePos n hL y)) x ≤
      B / (r + supNorm (sitePos n hL x)) := by
  dsimp only
  set L : ℝ := (evenSide hL : ℝ)
  set R_ball : ℝ := 4 * Real.sqrt 3 * K
  set I₁ : ℝ := ∫ q in Metric.closedBall (0 : E3) R_ball, ‖q‖ ^ (-1 : ℝ)
  set B : ℝ := max (3 * C_S * (M * (2 * (K + 1)) ^ 3))
    ((2 * K + 1) * (2 * Real.sqrt 3 * M * C_S * I₁))
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hR_ball : 0 < R_ball := by positivity
  have hI₁_nn : 0 ≤ I₁ :=
    setIntegral_nonneg Metric.isClosed_closedBall.measurableSet fun q _ => Real.rpow_nonneg (norm_nonneg q) _
  have ha_pos : 0 < mesh n := mesh_pos n
  have ha_r : mesh n ≤ r := by linarith
  have hKr_le_K : K * r ≤ K := by nlinarith
  have hKr_pos : 0 < K * r := mul_pos hKpos hr
  obtain ⟨_, hsub_g, hnn_g, _⟩ := dilateTest_props r hr K f hf hKf
  have hFnn : 0 ≤ latticeConv n hL (S.S_lat n hL) (fun y => dilateTest r hr f (sitePos n hL y)) x :=
    mul_nonneg (pow_pos ha_pos 3).le
      (Finset.sum_nonneg fun y _ => mul_nonneg (hSnn _) (hnn_g _))
  refine ⟨hFnn, ?_⟩
  let T_supp : Finset (LatSite n hL) :=
    Finset.univ.filter fun y => supNorm (sitePos n hL y) ≤ K * r
  have hzero_y : ∀ y, y ∉ T_supp → dilateTest r hr f (sitePos n hL y) = 0 := fun y hy => by
    simp only [T_supp, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hy
    exact image_eq_zero_of_notMem_tsupport fun hm => by
      have hle : supNorm (sitePos n hL y) ≤ K * r := hsub_g hm
      linarith
  have hg_le_M : ∀ p : E3, dilateTest r hr f p ≤ M * r ^ (-3 : ℝ) := fun p => by
    rw [dilateTest_apply, mul_comm]
    exact mul_le_mul_of_nonneg_right (hfM _) (Real.rpow_nonneg hr.le _)
  have hcard_T : (mesh n) ^ 3 * (T_supp.card : ℝ) ≤ (2 * ((K + 1) * r)) ^ 3 := by
    have hsub_T : ∀ y ∈ T_supp, latCell n hL y ⊆ cube ((K + 1) * r) := fun y hy p hp => by
      have hyK : supNorm (sitePos n hL y) ≤ K * r := by simpa [T_supp] using hy
      have hd : supNorm (p - sitePos n hL y) ≤ mesh n / 2 :=
        supNorm_sub_sitePos_le_of_mem_latCellHO n hL y (latCell_subset_latCellHO _ _ _ hp)
      have htri : supNorm p ≤ supNorm (p - sitePos n hL y) + supNorm (sitePos n hL y) := by
        simpa [sub_add_cancel] using supNorm_add_le (p - sitePos n hL y) (sitePos n hL y)
      change supNorm p ≤ (K + 1) * r
      linarith
    have hvol := latCard_le_volume n hL T_supp (cube ((K + 1) * r))
      (by rw [cube_volume (by positivity)]; exact ENNReal.ofReal_ne_top) hsub_T
    rwa [cube_volume (by positivity), ENNReal.toReal_ofReal (by positivity)] at hvol
  have hmass_T : (mesh n) ^ 3 * ∑ y ∈ T_supp, dilateTest r hr f (sitePos n hL y) ≤
      M * (2 * (K + 1)) ^ 3 := by
    have hpow_inv : r ^ (-3 : ℝ) * r ^ 3 = 1 := by
      rw [← Real.rpow_natCast r 3, ← Real.rpow_add hr]; norm_num
    calc (mesh n) ^ 3 * ∑ y ∈ T_supp, dilateTest r hr f (sitePos n hL y)
        ≤ (mesh n) ^ 3 * ∑ _ ∈ T_supp, (M * r ^ (-3 : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hg_le_M _) (pow_pos ha_pos 3).le
      _ = ((mesh n) ^ 3 * (T_supp.card : ℝ)) * (M * r ^ (-3 : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (2 * ((K + 1) * r)) ^ 3 * (M * r ^ (-3 : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_T (by positivity)
      _ = M * (2 * (K + 1)) ^ 3 * (r ^ (-3 : ℝ) * r ^ 3) := by ring
      _ = M * (2 * (K + 1)) ^ 3 := by rw [hpow_inv, mul_one]
  have hconv_eq : latticeConv n hL (S.S_lat n hL) (fun y => dilateTest r hr f (sitePos n hL y)) x =
      (mesh n) ^ 3 * ∑ y ∈ T_supp, S.S_lat n hL (x - y) * dilateTest r hr f (sitePos n hL y) := by
    unfold latticeConv
    congr 1; symm
    refine Finset.sum_subset (Finset.subset_univ T_supp) fun y _ hy => ?_
    rw [hzero_y y hy, mul_zero]
  rw [hconv_eq]
  have hrx_pos : 0 < r + supNorm (sitePos n hL x) := by linarith [supNorm_nonneg (sitePos n hL x)]
  by_cases hfar : 2 * K * r ≤ supNorm (sitePos n hL x)
  · have hS_far : ∀ y ∈ T_supp, S.S_lat n hL (x - y) ≤ 3 * C_S / (r + supNorm (sitePos n hL x)) := by
      intro y hy
      have hyK : supNorm (sitePos n hL y) ≤ K * r := by simpa [T_supp] using hy
      have hyL4 : supNorm (sitePos n hL y) ≤ L / 4 := by linarith
      have htri := supNorm_sitePos_sub_ge n hL x y hyL4
      have hr_le_Kr : r ≤ K * r := by nlinarith
      have hge1 : (1 / 3 : ℝ) * (r + supNorm (sitePos n hL x)) ≤
          max (supNorm (sitePos n hL (x - y))) (mesh n) := by
        refine le_trans ?_ (le_max_left _ _)
        linarith
      have hinv : 1 / max (supNorm (sitePos n hL (x - y))) (mesh n) ≤
          3 / (r + supNorm (sitePos n hL x)) := by
        rw [div_le_div_iff₀ (lt_of_lt_of_le ha_pos (le_max_right _ _)) hrx_pos]
        linarith
      calc S.S_lat n hL (x - y)
          ≤ C_S / max (supNorm (sitePos n hL (x - y))) (mesh n) := hSbound (x - y)
        _ = C_S * (1 / max (supNorm (sitePos n hL (x - y))) (mesh n)) := by ring
        _ ≤ C_S * (3 / (r + supNorm (sitePos n hL x))) := mul_le_mul_of_nonneg_left hinv hC_S.le
        _ = 3 * C_S / (r + supNorm (sitePos n hL x)) := by ring
    calc (mesh n) ^ 3 * ∑ y ∈ T_supp, S.S_lat n hL (x - y) * dilateTest r hr f (sitePos n hL y)
        ≤ (mesh n) ^ 3 * ∑ y ∈ T_supp,
            (3 * C_S / (r + supNorm (sitePos n hL x))) * dilateTest r hr f (sitePos n hL y) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y hy =>
            mul_le_mul_of_nonneg_right (hS_far y hy) (hnn_g _)) (pow_pos ha_pos 3).le
      _ = (3 * C_S / (r + supNorm (sitePos n hL x))) *
            ((mesh n) ^ 3 * ∑ y ∈ T_supp, dilateTest r hr f (sitePos n hL y)) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ (3 * C_S / (r + supNorm (sitePos n hL x))) * (M * (2 * (K + 1)) ^ 3) :=
          mul_le_mul_of_nonneg_left hmass_T (by positivity)
      _ = (3 * C_S * (M * (2 * (K + 1)) ^ 3)) / (r + supNorm (sitePos n hL x)) := by ring
      _ ≤ B / (r + supNorm (sitePos n hL x)) :=
          div_le_div_of_nonneg_right (le_max_left _ _) hrx_pos.le
  · push Not at hfar
    let Tdiff : Finset (LatSite n hL) := T_supp.image (fun y => x - y)
    have hinj : Function.Injective (fun y : LatSite n hL => x - y) := fun y₁ y₂ h => by
      have := congrArg (fun u => x - u) h; simpa using this
    have hinv_sum_eq : ∑ y ∈ T_supp, (max (supNorm (sitePos n hL (x - y))) (mesh n))⁻¹ =
        ∑ z ∈ Tdiff, (max (supNorm (sitePos n hL z)) (mesh n))⁻¹ :=
      (Finset.sum_image (f := fun z => (max (supNorm (sitePos n hL z)) (mesh n))⁻¹)
        fun y₁ _ y₂ _ h => hinj h).symm
    have hinv_sum_le : (mesh n) ^ 3 * ∑ z ∈ Tdiff, (max (supNorm (sitePos n hL z)) (mesh n))⁻¹ ≤
        (2 * Real.sqrt 3) * (r ^ 2 * I₁) := by
      have hx_lt : supNorm (sitePos n hL x) < L / 4 := by linarith
      have hsub_ball : ∀ z ∈ Tdiff, latCell n hL z ⊆ Metric.closedBall (0 : E3) (R_ball * r) := by
        intro z hz p hp
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
        have hyK : supNorm (sitePos n hL y) ≤ K * r := by simpa [T_supp] using hy
        have hsub_eq : sitePos n hL (x - y) = sitePos n hL x - sitePos n hL y :=
          sitePos_sub n hL x y hx_lt (by linarith)
        have hz_sup : supNorm (sitePos n hL (x - y)) ≤ 3 * K * r := by
          rw [hsub_eq]; exact (supNorm_sub_le _ _).trans (by linarith)
        have hd : supNorm (p - sitePos n hL (x - y)) ≤ mesh n / 2 :=
          supNorm_sub_sitePos_le_of_mem_latCellHO n hL (x - y) (latCell_subset_latCellHO _ _ _ hp)
        have hr_le_Kr : r ≤ K * r := by nlinarith
        have hp_sup : supNorm p ≤ 4 * K * r := by
          have htri : supNorm p ≤ supNorm (p - sitePos n hL (x - y)) + supNorm (sitePos n hL (x - y)) := by
            simpa [sub_add_cancel] using supNorm_add_le (p - sitePos n hL (x - y)) (sitePos n hL (x - y))
          linarith
        rw [Metric.mem_closedBall, dist_zero_right]
        calc ‖p‖ ≤ Real.sqrt 3 * supNorm p := norm_le_sqrt_three_mul_supNorm p
          _ ≤ Real.sqrt 3 * (4 * K * r) := mul_le_mul_of_nonneg_left hp_sup (Real.sqrt_nonneg _)
          _ = R_ball * r := by dsimp [R_ball]; ring
      have hne0_ae : ∀ᵐ p : E3 ∂volume, p ≠ (0 : E3) := by
        rw [ae_iff]
        simp
      have hle_ae : ∀ z ∈ Tdiff, ∀ᵐ p ∂(volume.restrict (latCell n hL z)),
          (max (supNorm (sitePos n hL z)) (mesh n))⁻¹ ≤ (2 * Real.sqrt 3) * ‖p‖ ^ (-1 : ℝ) := by
        intro z _
        have hmem_ae : ∀ᵐ p ∂(volume.restrict (latCell n hL z)), p ∈ latCell n hL z :=
          ae_restrict_mem (latCell_measurableSet n hL z)
        filter_upwards [hmem_ae, ae_restrict_of_ae hne0_ae] with p hp hp0
        have hd : supNorm (p - sitePos n hL z) ≤ mesh n / 2 :=
          supNorm_sub_sitePos_le_of_mem_latCellHO n hL z (latCell_subset_latCellHO _ _ _ hp)
        have hp_sup : supNorm p ≤ 2 * max (supNorm (sitePos n hL z)) (mesh n) := by
          have htri : supNorm p ≤ supNorm (p - sitePos n hL z) + supNorm (sitePos n hL z) := by
            simpa [sub_add_cancel] using supNorm_add_le (p - sitePos n hL z) (sitePos n hL z)
          have h1 : supNorm (sitePos n hL z) ≤ max (supNorm (sitePos n hL z)) (mesh n) := le_max_left _ _
          have h2 : mesh n ≤ max (supNorm (sitePos n hL z)) (mesh n) := le_max_right _ _
          linarith
        have hp_norm : ‖p‖ ≤ 2 * Real.sqrt 3 * max (supNorm (sitePos n hL z)) (mesh n) := by
          calc ‖p‖ ≤ Real.sqrt 3 * supNorm p := norm_le_sqrt_three_mul_supNorm p
            _ ≤ Real.sqrt 3 * (2 * max (supNorm (sitePos n hL z)) (mesh n)) :=
                mul_le_mul_of_nonneg_left hp_sup (Real.sqrt_nonneg _)
            _ = 2 * Real.sqrt 3 * max (supNorm (sitePos n hL z)) (mesh n) := by ring
        have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp0
        have hmax_pos : 0 < max (supNorm (sitePos n hL z)) (mesh n) :=
          lt_of_lt_of_le ha_pos (le_max_right _ _)
        rw [Real.rpow_neg (norm_nonneg p), Real.rpow_one, ← div_eq_mul_inv, inv_eq_one_div,
          div_le_div_iff₀ hmax_pos hp_pos]
        linarith
      have hint_ball : IntegrableOn (fun p : E3 => (2 * Real.sqrt 3) * ‖p‖ ^ (-1 : ℝ))
          (Metric.closedBall (0 : E3) (R_ball * r)) volume :=
        (integrableOn_norm_rpow_closedBall (p := 1) (R := R_ball * r)
          (by norm_num) (by norm_num) (by positivity)).const_mul _
      have hInt := latSum_le_setIntegral_ae n hL Tdiff
        (fun z => (max (supNorm (sitePos n hL z)) (mesh n))⁻¹)
        (fun p => (2 * Real.sqrt 3) * ‖p‖ ^ (-1 : ℝ))
        (Metric.closedBall (0 : E3) (R_ball * r)) Metric.isClosed_closedBall.measurableSet
        hint_ball (fun p _ => mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg p) _))
        hsub_ball hle_ae
      rw [integral_const_mul, integral_inv_norm_closedBall_scaling hR_ball hr] at hInt
      exact hInt
    have hr_pow : r ^ (-3 : ℝ) * r ^ 2 = r⁻¹ := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr]
      norm_num
      exact Real.rpow_neg_one r
    have hnear_bound : (mesh n) ^ 3 * ∑ y ∈ T_supp, S.S_lat n hL (x - y) * dilateTest r hr f (sitePos n hL y) ≤
        (2 * Real.sqrt 3 * M * C_S * I₁) / r := by
      calc (mesh n) ^ 3 * ∑ y ∈ T_supp, S.S_lat n hL (x - y) * dilateTest r hr f (sitePos n hL y)
          ≤ (mesh n) ^ 3 * ∑ y ∈ T_supp,
              (C_S / max (supNorm (sitePos n hL (x - y))) (mesh n)) * (M * r ^ (-3 : ℝ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ =>
              mul_le_mul (hSbound _) (hg_le_M _) (hnn_g _) (by positivity)) (pow_pos ha_pos 3).le
        _ = (C_S * M * r ^ (-3 : ℝ)) *
              ((mesh n) ^ 3 * ∑ z ∈ Tdiff, (max (supNorm (sitePos n hL z)) (mesh n))⁻¹) := by
            rw [← hinv_sum_eq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by rw [div_eq_mul_inv]; ring
        _ ≤ (C_S * M * r ^ (-3 : ℝ)) * ((2 * Real.sqrt 3) * (r ^ 2 * I₁)) :=
            mul_le_mul_of_nonneg_left hinv_sum_le (by positivity)
        _ = (2 * Real.sqrt 3 * M * C_S * I₁) * (r ^ (-3 : ℝ) * r ^ 2) := by ring
        _ = (2 * Real.sqrt 3 * M * C_S * I₁) / r := by rw [hr_pow, div_eq_mul_inv]
    have hrx_le : r + supNorm (sitePos n hL x) ≤ (2 * K + 1) * r := by linarith
    have hinv_rx : 1 / r ≤ (2 * K + 1) / (r + supNorm (sitePos n hL x)) := by
      rw [div_le_div_iff₀ hr hrx_pos]; linarith
    calc (mesh n) ^ 3 * ∑ y ∈ T_supp, S.S_lat n hL (x - y) * dilateTest r hr f (sitePos n hL y)
        ≤ (2 * Real.sqrt 3 * M * C_S * I₁) / r := hnear_bound
      _ = (2 * Real.sqrt 3 * M * C_S * I₁) * (1 / r) := by ring
      _ ≤ (2 * Real.sqrt 3 * M * C_S * I₁) * ((2 * K + 1) / (r + supNorm (sitePos n hL x))) :=
          mul_le_mul_of_nonneg_left hinv_rx (by positivity)
      _ = ((2 * K + 1) * (2 * Real.sqrt 3 * M * C_S * I₁)) / (r + supNorm (sitePos n hL x)) := by ring
      _ ≤ B / (r + supNorm (sitePos n hL x)) :=
          div_le_div_of_nonneg_right (le_max_right _ _) hrx_pos.le

/-- Finite-lattice tree upper bound on a single `(n, hL)` for `0 < r < 1`. -/
private lemma lattice_tree_short_upper
    (S : Phi4Setup) (hZ : ZhaoInputs S) (hK : Goel261KInputs S)
    (K r M₁ M₂ M₃ M₄ C_S : ℝ)
    (hK1 : 1 ≤ K) (hr : 0 < r) (hr1 : r < 1)
    (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (hM₃ : 1 ≤ M₃) (hM₄ : 1 ≤ M₄) (hC_S : 0 < C_S)
    (n hL : ℕ) (hn1 : 1 ≤ n) (ha_r4 : mesh n ≤ r / 4) (hL20K : 20 * K ≤ (evenSide hL : ℝ))
    (hSnn : ∀ z : LatSite n hL, 0 ≤ S.S_lat n hL z)
    (hSbound : ∀ z : LatSite n hL,
      S.S_lat n hL z ≤ C_S / max (supNorm (sitePos n hL z)) (mesh n))
    (f₁ f₂ f₃ f₄ : RealTest)
    (hf₁ : IsProfile f₁) (hf₂ : IsProfile f₂) (hf₃ : IsProfile f₃) (hf₄ : IsProfile f₄)
    (hK₁ : tsupport (f₁ : E3 → ℝ) ⊆ cube K) (hK₂ : tsupport (f₂ : E3 → ℝ) ⊆ cube K)
    (hK₃ : tsupport (f₃ : E3 → ℝ) ⊆ cube K) (hK₄ : tsupport (f₄ : E3 → ℝ) ⊆ cube K)
    (hfM₁ : ∀ x, f₁ x ≤ M₁) (hfM₂ : ∀ x, f₂ x ≤ M₂)
    (hfM₃ : ∀ x, f₃ x ≤ M₃) (hfM₄ : ∀ x, f₄ x ≤ M₄) :
    let R_ball : ℝ := 4 * Real.sqrt 3 * K
    let I₁ : ℝ := ∫ q in Metric.closedBall (0 : E3) R_ball, ‖q‖ ^ (-1 : ℝ)
    let I₄ : ℝ := ∫ q : E3, (1 + ‖q‖) ^ (-4 : ℝ)
    let B_fn (M : ℝ) : ℝ := max (3 * C_S * (M * (2 * (K + 1)) ^ 3))
      ((2 * K + 1) * (2 * Real.sqrt 3 * M * C_S * I₁))
    latticeNegHalfCum4 n hL S.lam (S.b_c n)
      (fun x => dilateTest r hr f₁ (sitePos n hL x))
      (fun x => dilateTest r hr f₂ (sitePos n hL x))
      (fun x => dilateTest r hr f₃ (sitePos n hL x))
      (fun x => dilateTest r hr f₄ (sitePos n hL x)) ≤
      (12 * S.lam * (B_fn M₁ * B_fn M₂ * B_fn M₃ * B_fn M₄) * (2 * Real.sqrt 3) ^ 4 * I₄ + 1) * r⁻¹ := by
  dsimp only
  set R_ball : ℝ := 4 * Real.sqrt 3 * K
  set I₁ : ℝ := ∫ q in Metric.closedBall (0 : E3) R_ball, ‖q‖ ^ (-1 : ℝ)
  set I₄ : ℝ := ∫ q : E3, (1 + ‖q‖) ^ (-4 : ℝ)
  let B_fn (M : ℝ) : ℝ := max (3 * C_S * (M * (2 * (K + 1)) ^ 3))
    ((2 * K + 1) * (2 * Real.sqrt 3 * M * C_S * I₁))
  have hB_pos : ∀ M : ℝ, 1 ≤ M → 0 < B_fn M := fun M hM =>
    lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hB1 := hB_pos M₁ hM₁
  have hB2 := hB_pos M₂ hM₂
  have hB3 := hB_pos M₃ hM₃
  have hB4 := hB_pos M₄ hM₄
  have ha_pos : 0 < mesh n := mesh_pos n
  have hnn₁ := (dilateTest_props r hr K f₁ hf₁ hK₁).2.2.1
  have hnn₂ := (dilateTest_props r hr K f₂ hf₂ hK₂).2.2.1
  have hnn₃ := (dilateTest_props r hr K f₃ hf₃ hK₃).2.2.1
  have hnn₄ := (dilateTest_props r hr K f₄ hf₄ hK₄).2.2.1
  have htree := lattice_tree_upper_of_raw S hZ hK n hL hn1
    (fun x => dilateTest r hr f₁ (sitePos n hL x))
    (fun x => dilateTest r hr f₂ (sitePos n hL x))
    (fun x => dilateTest r hr f₃ (sitePos n hL x))
    (fun x => dilateTest r hr f₄ (sitePos n hL x))
    (fun x => hnn₁ _) (fun x => hnn₂ _) (fun x => hnn₃ _) (fun x => hnn₄ _) hSnn
  dsimp only at htree
  have hpt4 : ∀ x : LatSite n hL,
      latticeConv n hL (S.S_lat n hL) (fun y => dilateTest r hr f₁ (sitePos n hL y)) x *
      latticeConv n hL (S.S_lat n hL) (fun y => dilateTest r hr f₂ (sitePos n hL y)) x *
      latticeConv n hL (S.S_lat n hL) (fun y => dilateTest r hr f₃ (sitePos n hL y)) x *
      latticeConv n hL (S.S_lat n hL) (fun y => dilateTest r hr f₄ (sitePos n hL y)) x ≤
      (B_fn M₁ * B_fn M₂ * B_fn M₃ * B_fn M₄) * (r + supNorm (sitePos n hL x)) ^ (-4 : ℝ) := by
    intro x
    obtain ⟨h1n, h1b⟩ := lattice_conv_decay S K r M₁ C_S hK1 hr hr1 hM₁ hC_S n hL ha_r4 hL20K hSnn hSbound f₁ hf₁ hK₁ hfM₁ x
    obtain ⟨h2n, h2b⟩ := lattice_conv_decay S K r M₂ C_S hK1 hr hr1 hM₂ hC_S n hL ha_r4 hL20K hSnn hSbound f₂ hf₂ hK₂ hfM₂ x
    obtain ⟨h3n, h3b⟩ := lattice_conv_decay S K r M₃ C_S hK1 hr hr1 hM₃ hC_S n hL ha_r4 hL20K hSnn hSbound f₃ hf₃ hK₃ hfM₃ x
    obtain ⟨h4n, h4b⟩ := lattice_conv_decay S K r M₄ C_S hK1 hr hr1 hM₄ hC_S n hL ha_r4 hL20K hSnn hSbound f₄ hf₄ hK₄ hfM₄ x
    have hrx_pos : 0 < r + supNorm (sitePos n hL x) := by linarith [supNorm_nonneg (sitePos n hL x)]
    have h12 := mul_le_mul h1b h2b h2n (by positivity)
    have h34 := mul_le_mul h3b h4b h4n (by positivity)
    have h1234 := mul_le_mul h12 h34 (mul_nonneg h3n h4n) (by positivity)
    calc latticeConv n hL (S.S_lat n hL) (fun y => dilateTest r hr f₁ (sitePos n hL y)) x *
            latticeConv n hL (S.S_lat n hL) (fun y => dilateTest r hr f₂ (sitePos n hL y)) x *
            latticeConv n hL (S.S_lat n hL) (fun y => dilateTest r hr f₃ (sitePos n hL y)) x *
            latticeConv n hL (S.S_lat n hL) (fun y => dilateTest r hr f₄ (sitePos n hL y)) x
        = (latticeConv n hL (S.S_lat n hL) (fun y => dilateTest r hr f₁ (sitePos n hL y)) x *
            latticeConv n hL (S.S_lat n hL) (fun y => dilateTest r hr f₂ (sitePos n hL y)) x) *
          (latticeConv n hL (S.S_lat n hL) (fun y => dilateTest r hr f₃ (sitePos n hL y)) x *
            latticeConv n hL (S.S_lat n hL) (fun y => dilateTest r hr f₄ (sitePos n hL y)) x) := by ring
      _ ≤ (B_fn M₁ / (r + supNorm (sitePos n hL x)) * (B_fn M₂ / (r + supNorm (sitePos n hL x)))) *
          (B_fn M₃ / (r + supNorm (sitePos n hL x)) * (B_fn M₄ / (r + supNorm (sitePos n hL x)))) := h1234
      _ = (B_fn M₁ * B_fn M₂ * B_fn M₃ * B_fn M₄) * (r + supNorm (sitePos n hL x)) ^ (-4 : ℝ) := by
          rw [Real.rpow_neg hrx_pos.le, Real.rpow_ofNat]
          field_simp
  have hcell_le : ∀ x : LatSite n hL, ∀ p ∈ latCell n hL x,
      (B_fn M₁ * B_fn M₂ * B_fn M₃ * B_fn M₄) * (r + supNorm (sitePos n hL x)) ^ (-4 : ℝ) ≤
      ((B_fn M₁ * B_fn M₂ * B_fn M₃ * B_fn M₄) * (2 * Real.sqrt 3) ^ 4) *
        (r + ‖p‖) ^ (-4 : ℝ) := by
    intro x p hp
    have hd : supNorm (p - sitePos n hL x) ≤ mesh n / 2 :=
      supNorm_sub_sitePos_le_of_mem_latCellHO n hL x (latCell_subset_latCellHO _ _ _ hp)
    have hp_sup : supNorm p ≤ supNorm (sitePos n hL x) + mesh n / 2 := by
      have htri : supNorm p ≤ supNorm (p - sitePos n hL x) + supNorm (sitePos n hL x) := by
        simpa [sub_add_cancel] using supNorm_add_le (p - sitePos n hL x) (sitePos n hL x)
      linarith
    have h1 : r + ‖p‖ ≤ (2 * Real.sqrt 3) * (r + supNorm (sitePos n hL x)) := by
      have h3 : (1 : ℝ) ≤ Real.sqrt 3 := by
        have : (1 : ℝ) ^ 2 ≤ (Real.sqrt 3) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
        exact (sq_le_sq₀ zero_le_one (Real.sqrt_nonneg 3)).mp this
      have hn_le : ‖p‖ ≤ Real.sqrt 3 * supNorm p := norm_le_sqrt_three_mul_supNorm p
      have hsr : Real.sqrt 3 * supNorm p ≤ Real.sqrt 3 * (supNorm (sitePos n hL x) + mesh n / 2) :=
        mul_le_mul_of_nonneg_left hp_sup (Real.sqrt_nonneg _)
      have hsr2 : Real.sqrt 3 * (mesh n / 2) ≤ Real.sqrt 3 * r :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
      have hsr3 : r ≤ Real.sqrt 3 * r := by
        simpa using mul_le_mul_of_nonneg_right h3 hr.le
      have hsr4 : Real.sqrt 3 * supNorm (sitePos n hL x) ≤ 2 * Real.sqrt 3 * supNorm (sitePos n hL x) := by
        have : 0 ≤ Real.sqrt 3 * supNorm (sitePos n hL x) :=
          mul_nonneg (Real.sqrt_nonneg _) (supNorm_nonneg _)
        linarith
      linarith
    have hrx_pos : 0 < r + supNorm (sitePos n hL x) := by linarith [supNorm_nonneg (sitePos n hL x)]
    have hrp_pos : 0 < r + ‖p‖ := by linarith [norm_nonneg p]
    have hpow : (r + supNorm (sitePos n hL x)) ^ (-4 : ℝ) ≤
        (2 * Real.sqrt 3) ^ 4 * (r + ‖p‖) ^ (-4 : ℝ) := by
      rw [Real.rpow_neg hrx_pos.le, Real.rpow_neg hrp_pos.le, Real.rpow_ofNat, Real.rpow_ofNat]
      have h4 : (r + ‖p‖) ^ 4 ≤ ((2 * Real.sqrt 3) * (r + supNorm (sitePos n hL x))) ^ 4 :=
        pow_le_pow_left₀ hrp_pos.le h1 4
      rw [mul_pow] at h4
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (pow_pos hrx_pos 4) (pow_pos hrp_pos 4)]
      linarith
    calc (B_fn M₁ * B_fn M₂ * B_fn M₃ * B_fn M₄) * (r + supNorm (sitePos n hL x)) ^ (-4 : ℝ)
        ≤ (B_fn M₁ * B_fn M₂ * B_fn M₃ * B_fn M₄) *
            ((2 * Real.sqrt 3) ^ 4 * (r + ‖p‖) ^ (-4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = ((B_fn M₁ * B_fn M₂ * B_fn M₃ * B_fn M₄) * (2 * Real.sqrt 3) ^ 4) *
            (r + ‖p‖) ^ (-4 : ℝ) := by ring
  obtain ⟨hint4, hval4⟩ := integrable_and_integral_inv_add_norm_pow_four hr
  have hInt := latSum_le_setIntegral n hL Finset.univ
    (fun x => (B_fn M₁ * B_fn M₂ * B_fn M₃ * B_fn M₄) * (r + supNorm (sitePos n hL x)) ^ (-4 : ℝ))
    (fun p => ((B_fn M₁ * B_fn M₂ * B_fn M₃ * B_fn M₄) * (2 * Real.sqrt 3) ^ 4) * (r + ‖p‖) ^ (-4 : ℝ))
    Set.univ MeasurableSet.univ (hint4.const_mul _).integrableOn
    (fun p _ => mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith [norm_nonneg p]) _))
    (fun _ _ => subset_univ _) (fun x _ p hp => hcell_le x p hp)
  rw [Measure.restrict_univ, integral_const_mul, hval4] at hInt
  have hsum_F4 := (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hpt4 x) (pow_pos ha_pos 3).le).trans hInt
  calc latticeNegHalfCum4 n hL S.lam (S.b_c n)
        (fun x => dilateTest r hr f₁ (sitePos n hL x))
        (fun x => dilateTest r hr f₂ (sitePos n hL x))
        (fun x => dilateTest r hr f₃ (sitePos n hL x))
        (fun x => dilateTest r hr f₄ (sitePos n hL x))
      ≤ 12 * S.lam * ((mesh n) ^ 3 * ∑ x : LatSite n hL,
          latticeConv n hL (S.S_lat n hL) (fun y => dilateTest r hr f₁ (sitePos n hL y)) x *
          latticeConv n hL (S.S_lat n hL) (fun y => dilateTest r hr f₂ (sitePos n hL y)) x *
          latticeConv n hL (S.S_lat n hL) (fun y => dilateTest r hr f₃ (sitePos n hL y)) x *
          latticeConv n hL (S.S_lat n hL) (fun y => dilateTest r hr f₄ (sitePos n hL y)) x) := by
        linarith [htree]
    _ ≤ 12 * S.lam * ((B_fn M₁ * B_fn M₂ * B_fn M₃ * B_fn M₄) * (2 * Real.sqrt 3) ^ 4 * (r⁻¹ * I₄)) :=
        mul_le_mul_of_nonneg_left hsum_F4 (by have := S.hlam; positivity)
    _ ≤ (12 * S.lam * (B_fn M₁ * B_fn M₂ * B_fn M₃ * B_fn M₄) * (2 * Real.sqrt 3) ^ 4 * I₄ + 1) * r⁻¹ := by
        have hdiff : (12 * S.lam * (B_fn M₁ * B_fn M₂ * B_fn M₃ * B_fn M₄) * (2 * Real.sqrt 3) ^ 4 * I₄ + 1) * r⁻¹ -
            12 * S.lam * ((B_fn M₁ * B_fn M₂ * B_fn M₃ * B_fn M₄) * (2 * Real.sqrt 3) ^ 4 * (r⁻¹ * I₄)) =
            r⁻¹ := by ring
        linarith [inv_pos.mpr hr]

/-- Two-sided fourth-cumulant scaling `(1.2)` (the paper, §1 and §3):
for any reference profile `f_*` and any four profiles `f₁, f₂, f₃, f₄`,
`-cum(X_r(f₁),...,X_r(f₄)) ≍ V_r² min(r, 1)` for all `r > 0`. -/
theorem fourth_cumulant_two_sided
    (S : Phi4Setup)
    (hZ : ZhaoInputs S)
    (hK : Goel261KInputs S)
    (hH : HuangInputs S)
    (hG : Goel287Inputs S)
    (st1 : Step1Result S)
    (fStar : RealTest) (hfStar : IsProfile fStar)
    (f₁ f₂ f₃ f₄ : RealTest)
    (hf₁ : IsProfile f₁) (hf₂ : IsProfile f₂)
    (hf₃ : IsProfile f₃) (hf₄ : IsProfile f₄) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (r : ℝ) (hr : 0 < r),
        let V := fieldVar S.criticalLaw (dilateTest r hr fStar)
        let D := -(fieldFourthCumulant S.criticalLaw
          (dilateTest r hr f₁) (dilateTest r hr f₂)
          (dilateTest r hr f₃) (dilateTest r hr f₄))
        c * V ^ 2 * min r 1 ≤ D ∧ D ≤ C * V ^ 2 * min r 1 := by
  -- Common support radius K ≥ 1 containing tsupport f₁..f₄
  obtain ⟨R₁, hR₁⟩ := hf₁.1.isCompact.isBounded.subset_closedBall (0 : E3)
  obtain ⟨R₂, hR₂⟩ := hf₂.1.isCompact.isBounded.subset_closedBall (0 : E3)
  obtain ⟨R₃, hR₃⟩ := hf₃.1.isCompact.isBounded.subset_closedBall (0 : E3)
  obtain ⟨R₄, hR₄⟩ := hf₄.1.isCompact.isBounded.subset_closedBall (0 : E3)
  let K : ℝ := max 1 (max (max R₁ R₂) (max R₃ R₄))
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hsubK : ∀ (f : RealTest) (R : ℝ), tsupport (f : E3 → ℝ) ⊆ Metric.closedBall (0 : E3) R →
      R ≤ K → tsupport (f : E3 → ℝ) ⊆ cube K := fun f R hR hRK =>
    hR.trans ((Metric.closedBall_subset_closedBall hRK).trans (closedBall_subset_cube K))
  have hK₁ : tsupport (f₁ : E3 → ℝ) ⊆ cube K :=
    hsubK f₁ R₁ hR₁ (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _))
  have hK₂ : tsupport (f₂ : E3 → ℝ) ⊆ cube K :=
    hsubK f₂ R₂ hR₂ (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))
  have hK₃ : tsupport (f₃ : E3 → ℝ) ⊆ cube K :=
    hsubK f₃ R₃ hR₃ (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
  have hK₄ : tsupport (f₄ : E3 → ℝ) ⊆ cube K :=
    hsubK f₄ R₄ hR₄ (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
  -- Lower bound from fourth_cumulant_uniform_lower + st1.hV_comp
  obtain ⟨c_K, hc_K, hlow⟩ := fourth_cumulant_uniform_lower S hZ hK hH hG st1 K hKpos
  obtain ⟨c_V, C_V, hc_V, hC_V, hV_star⟩ := st1.hV_comp fStar hfStar
  obtain ⟨_, C₁, _, hC₁, hV₁⟩ := st1.hV_comp f₁ hf₁
  obtain ⟨_, C₂, _, hC₂, hV₂⟩ := st1.hV_comp f₂ hf₂
  obtain ⟨_, C₃, _, hC₃, hV₃⟩ := st1.hV_comp f₃ hf₃
  obtain ⟨_, C₄, _, hC₄, hV₄⟩ := st1.hV_comp f₄ hf₄
  obtain ⟨c_A, _, hc_A, _, hA_short⟩ := st1.hA_short
  -- Upper-bound constant for r ≥ 1
  let C_ge : ℝ := ((C₁ + C₂) * (C₃ + C₄)) / (2 * c_V ^ 2)
  have hC_ge : 0 < C_ge := by dsimp [C_ge]; positivity
  -- Uniform pointwise bounds M_i ≥ 1 on f_i
  obtain ⟨M₁₀, hM₁₀⟩ := hf₁.1.exists_bound_of_continuous f₁.continuous
  obtain ⟨M₂₀, hM₂₀⟩ := hf₂.1.exists_bound_of_continuous f₂.continuous
  obtain ⟨M₃₀, hM₃₀⟩ := hf₃.1.exists_bound_of_continuous f₃.continuous
  obtain ⟨M₄₀, hM₄₀⟩ := hf₄.1.exists_bound_of_continuous f₄.continuous
  let M₁ : ℝ := max M₁₀ 1
  let M₂ : ℝ := max M₂₀ 1
  let M₃ : ℝ := max M₃₀ 1
  let M₄ : ℝ := max M₄₀ 1
  have hM_le : ∀ (f : RealTest) (M₀ : ℝ), (∀ x, ‖f x‖ ≤ M₀) → ∀ x, f x ≤ max M₀ 1 :=
    fun f M₀ hM x =>
      (le_abs_self (f x)).trans ((show |f x| ≤ M₀ by simpa [Real.norm_eq_abs] using hM x).trans (le_max_left _ _))
  -- Constants for tree upper bound (r < 1)
  let C_S : ℝ := hZ.C_Z * max hZ.C_Z (hZ.C_Z / hZ.c_Z) + hZ.C_Z ^ 2 / (2 * hZ.c_Z)
  have hC_S : 0 < C_S := by
    have := hZ.hc_Z; have := hZ.hC_Z
    have : 0 < max hZ.C_Z (hZ.C_Z / hZ.c_Z) := lt_of_lt_of_le hZ.hC_Z (le_max_left _ _)
    dsimp [C_S]; positivity
  let R_ball : ℝ := 4 * Real.sqrt 3 * K
  have hR_ball : 0 < R_ball := by dsimp [R_ball]; positivity
  let I₁ : ℝ := ∫ q in Metric.closedBall (0 : E3) R_ball, ‖q‖ ^ (-1 : ℝ)
  have hI₁_nn : 0 ≤ I₁ :=
    setIntegral_nonneg Metric.isClosed_closedBall.measurableSet fun q _ => Real.rpow_nonneg (norm_nonneg q) _
  let I₄ : ℝ := ∫ q : E3, (1 + ‖q‖) ^ (-4 : ℝ)
  have hI₄_nn : 0 ≤ I₄ := integral_nonneg fun q => Real.rpow_nonneg (by linarith [norm_nonneg q]) _
  let B_fn (M : ℝ) : ℝ :=
    max (3 * C_S * (M * (2 * (K + 1)) ^ 3))
      ((2 * K + 1) * (2 * Real.sqrt 3 * M * C_S * I₁))
  have hB_pos : ∀ M : ℝ, 1 ≤ M → 0 < B_fn M := fun M hM =>
    lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let C_tree : ℝ := 12 * S.lam * (B_fn M₁ * B_fn M₂ * B_fn M₃ * B_fn M₄) * (2 * Real.sqrt 3) ^ 4 * I₄ + 1
  have hC_tree : 0 < C_tree := by
    have := S.hlam
    have hB1 := hB_pos M₁ (le_max_right _ _)
    have hB2 := hB_pos M₂ (le_max_right _ _)
    have hB3 := hB_pos M₃ (le_max_right _ _)
    have hB4 := hB_pos M₄ (le_max_right _ _)
    dsimp [C_tree]; positivity
  let C_lt : ℝ := 2 * C_tree / (c_V * c_A) ^ 2
  have hC_lt : 0 < C_lt := by dsimp [C_lt]; positivity
  obtain ⟨halfL₀_S, hS_up⟩ := S_lat_pointwise_upper S hZ
  obtain ⟨halfL₀_tc, htc⟩ := torus_comp_sitePos S hZ
  refine ⟨2 * c_K / C_V ^ 2, max C_ge C_lt, by positivity, lt_of_lt_of_le hC_ge (le_max_left _ _), ?_⟩
  intro r hr
  set V := fieldVar S.criticalLaw (dilateTest r hr fStar)
  set D := -(fieldFourthCumulant S.criticalLaw
    (dilateTest r hr f₁) (dilateTest r hr f₂)
    (dilateTest r hr f₃) (dilateTest r hr f₄))
  have hAr_pos : 0 < cubeAverage st1.G r := st1.hA_pos r hr
  obtain ⟨hV_lo, hV_hi⟩ := hV_star r hr
  have hV_pos : 0 < V := lt_of_lt_of_le (mul_pos hc_V hAr_pos) hV_lo
  constructor
  · -- Lower bound
    have hl := hlow f₁ f₂ f₃ f₄ hf₁ hf₂ hf₃ hf₄ hK₁ hK₂ hK₃ hK₄ r hr
    have hD_ge : 2 * c_K * (cubeAverage st1.G r) ^ 2 * min r 1 ≤ D := by
      change 2 * c_K * (cubeAverage st1.G r) ^ 2 * min r 1 ≤ -fieldFourthCumulant _ _ _ _ _
      linarith
    have hV2_le : V ^ 2 ≤ C_V ^ 2 * (cubeAverage st1.G r) ^ 2 := by
      have := pow_le_pow_left₀ hV_pos.le hV_hi 2
      rwa [mul_pow] at this
    have hA2_ge : V ^ 2 / C_V ^ 2 ≤ (cubeAverage st1.G r) ^ 2 :=
      (div_le_iff₀ (sq_pos_of_pos hC_V)).mpr (by linarith)
    have hmin_nn : 0 ≤ min r 1 := le_min hr.le zero_le_one
    calc (2 * c_K / C_V ^ 2) * V ^ 2 * min r 1
        = 2 * c_K * (V ^ 2 / C_V ^ 2) * min r 1 := by ring
      _ ≤ 2 * c_K * (cubeAverage st1.G r) ^ 2 * min r 1 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA2_ge (by positivity)) hmin_nn
      _ ≤ D := hD_ge
  · -- Upper bound: split into r ≥ 1 and r < 1
    by_cases hr1 : 1 ≤ r
    · -- Case 1: r ≥ 1, use st1.hpaired_upper_cont + AM-GM for covariance
      rw [min_eq_right hr1, mul_one]
      have hpair := (st1.hpaired_upper_cont
        (dilateTest r hr f₁) (dilateTest r hr f₂)
        (dilateTest r hr f₃) (dilateTest r hr f₄)
        (dilateTest_props r hr K f₁ hf₁ hK₁).2.2.1
        (dilateTest_props r hr K f₂ hf₂ hK₂).2.2.1
        (dilateTest_props r hr K f₃ hf₃ hK₃).2.2.1
        (dilateTest_props r hr K f₄ hf₄ hK₄).2.2.1).2.1
      have hcov_bound : ∀ g h : RealTest,
          |fieldCov S.criticalLaw g h| ≤ (fieldVar S.criticalLaw g + fieldVar S.criticalLaw h) / 2 := by
        intro g h
        have hg2 : Integrable (fun ξ : TemperedField => (ξ g) ^ 2) S.criticalLaw.toMeasure :=
          (memLp_two_iff_integrable_sq (continuous_eval_const g).aestronglyMeasurable).mp (st1.hmemLp 2 g)
        have hh2 : Integrable (fun ξ : TemperedField => (ξ h) ^ 2) S.criticalLaw.toMeasure :=
          (memLp_two_iff_integrable_sq (continuous_eval_const h).aestronglyMeasurable).mp (st1.hmemLp 2 h)
        have hgh : Integrable (fun ξ : TemperedField => ξ g * ξ h) S.criticalLaw.toMeasure := by
          refine ((hg2.add hh2).div_const 2).mono'
            ((continuous_eval_const g).mul (continuous_eval_const h)).aestronglyMeasurable
            (Eventually.of_forall fun ξ => ?_)
          simp only [Real.norm_eq_abs, abs_mul, Pi.add_apply]
          nlinarith [sq_nonneg (|ξ g| - |ξ h|), sq_abs (ξ g), sq_abs (ξ h)]
        have hm_g := st1.hmean_zero g
        have hm_h := st1.hmean_zero h
        have hcov_eq : fieldCov S.criticalLaw g h = ∫ ξ, ξ g * ξ h ∂S.criticalLaw.toMeasure := by
          unfold fieldCov; simp only [hm_g, hm_h, sub_zero]
        have hvg_eq : fieldVar S.criticalLaw g = ∫ ξ, (ξ g) ^ 2 ∂S.criticalLaw.toMeasure := by
          unfold fieldVar fieldCov; simp only [hm_g, sub_zero, sq]
        have hvh_eq : fieldVar S.criticalLaw h = ∫ ξ, (ξ h) ^ 2 ∂S.criticalLaw.toMeasure := by
          unfold fieldVar fieldCov; simp only [hm_h, sub_zero, sq]
        rw [hcov_eq, hvg_eq, hvh_eq]
        calc |∫ ξ, ξ g * ξ h ∂S.criticalLaw.toMeasure|
            ≤ ∫ ξ, |ξ g * ξ h| ∂S.criticalLaw.toMeasure := abs_integral_le_integral_abs
          _ ≤ ∫ ξ, ((ξ g) ^ 2 + (ξ h) ^ 2) / 2 ∂S.criticalLaw.toMeasure := by
              refine integral_mono hgh.abs ((hg2.add hh2).div_const 2) fun ξ => ?_
              rw [abs_mul]; nlinarith [sq_nonneg (|ξ g| - |ξ h|), sq_abs (ξ g), sq_abs (ξ h)]
          _ = ((∫ ξ, (ξ g) ^ 2 ∂S.criticalLaw.toMeasure) +
                (∫ ξ, (ξ h) ^ 2 ∂S.criticalLaw.toMeasure)) / 2 := by
              rw [integral_div, integral_add hg2 hh2]
      have hc12 : |fieldCov S.criticalLaw (dilateTest r hr f₁) (dilateTest r hr f₂)| ≤
          ((C₁ + C₂) / 2) * cubeAverage st1.G r := by
        have h1 := hcov_bound (dilateTest r hr f₁) (dilateTest r hr f₂)
        have hv1 := (hV₁ r hr).2
        have hv2 := (hV₂ r hr).2
        linarith
      have hc34 : |fieldCov S.criticalLaw (dilateTest r hr f₃) (dilateTest r hr f₄)| ≤
          ((C₃ + C₄) / 2) * cubeAverage st1.G r := by
        have h1 := hcov_bound (dilateTest r hr f₃) (dilateTest r hr f₄)
        have hv3 := (hV₃ r hr).2
        have hv4 := (hV₄ r hr).2
        linarith
      have hhalfD : (1 / 2 : ℝ) * D ≤ (((C₁ + C₂) * (C₃ + C₄)) / 4) * (cubeAverage st1.G r) ^ 2 := by
        have h1 : (1 / 2 : ℝ) * D = (-1 / 2 : ℝ) * fieldFourthCumulant S.criticalLaw
            (dilateTest r hr f₁) (dilateTest r hr f₂)
            (dilateTest r hr f₃) (dilateTest r hr f₄) := by dsimp [D]; ring
        rw [h1]
        calc (-1 / 2 : ℝ) * fieldFourthCumulant S.criticalLaw
              (dilateTest r hr f₁) (dilateTest r hr f₂)
              (dilateTest r hr f₃) (dilateTest r hr f₄)
            ≤ fieldCov S.criticalLaw (dilateTest r hr f₁) (dilateTest r hr f₂) *
                fieldCov S.criticalLaw (dilateTest r hr f₃) (dilateTest r hr f₄) := hpair
          _ ≤ |fieldCov S.criticalLaw (dilateTest r hr f₁) (dilateTest r hr f₂) *
                fieldCov S.criticalLaw (dilateTest r hr f₃) (dilateTest r hr f₄)| := le_abs_self _
          _ = |fieldCov S.criticalLaw (dilateTest r hr f₁) (dilateTest r hr f₂)| *
                |fieldCov S.criticalLaw (dilateTest r hr f₃) (dilateTest r hr f₄)| := abs_mul _ _
          _ ≤ (((C₁ + C₂) / 2) * cubeAverage st1.G r) * (((C₃ + C₄) / 2) * cubeAverage st1.G r) :=
              mul_le_mul hc12 hc34 (abs_nonneg _) (by positivity)
          _ = (((C₁ + C₂) * (C₃ + C₄)) / 4) * (cubeAverage st1.G r) ^ 2 := by ring
      have hA2_le : (cubeAverage st1.G r) ^ 2 ≤ V ^ 2 / c_V ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hc_V)]
        have := pow_le_pow_left₀ (mul_pos hc_V hAr_pos).le hV_lo 2
        rw [mul_pow] at this
        linarith
      calc D = 2 * ((1 / 2 : ℝ) * D) := by ring
        _ ≤ 2 * ((((C₁ + C₂) * (C₃ + C₄)) / 4) * (cubeAverage st1.G r) ^ 2) :=
            mul_le_mul_of_nonneg_left hhalfD (by norm_num)
        _ ≤ 2 * ((((C₁ + C₂) * (C₃ + C₄)) / 4) * (V ^ 2 / c_V ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA2_le (by positivity)) (by norm_num)
        _ = C_ge * V ^ 2 := by dsimp [C_ge]; ring
        _ ≤ max C_ge C_lt * V ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg V)
    · -- Case 2: 0 < r < 1, use lattice_tree_upper_of_raw + two-stage limit
      push Not at hr1
      rw [min_eq_left hr1.le]
      set g₁ := dilateTest r hr f₁
      set g₂ := dilateTest r hr f₂
      set g₃ := dilateTest r hr f₃
      set g₄ := dilateTest r hr f₄
      obtain ⟨hs₁, hsub₁, hnn₁, _⟩ := dilateTest_props r hr K f₁ hf₁ hK₁
      obtain ⟨hs₂, hsub₂, hnn₂, _⟩ := dilateTest_props r hr K f₂ hf₂ hK₂
      obtain ⟨hs₃, hsub₃, hnn₃, _⟩ := dilateTest_props r hr K f₃ hf₃ hK₃
      obtain ⟨hs₄, hsub₄, hnn₄, _⟩ := dilateTest_props r hr K f₄ hf₄ hK₄
      obtain ⟨k_cum, _, hcum_stage1, hcum_stage2⟩ :=
        two_stage_negHalfCum4_tendsto S hZ hH hG g₁ g₂ g₃ g₄ hs₁ hs₂ hs₃ hs₄ hnn₁ hnn₂ hnn₃ hnn₄
      -- Choose k_big so L ≥ 20 * K and dyadicHalf k ≥ max halfL₀_S halfL₀_tc
      have hpow_top : Tendsto (fun k : ℕ => (2 : ℝ) ^ (k + 1)) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).comp (tendsto_add_atTop_nat 1)
      obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp (hpow_top.eventually (eventually_ge_atTop (20 * K)))
      obtain ⟨k₂, hk₂⟩ := eventually_atTop.mp
        ((tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℝ)) (by norm_num)).eventually
          (eventually_ge_atTop ((max halfL₀_S halfL₀_tc : ℕ) + (1 : ℝ))))
      let k_big : ℕ := max k_cum (max k₁ k₂)
      have htor_upper : ∀ k, k_big ≤ k →
          (-1 / 2 : ℝ) * fieldFourthCumulant (S.torusLaw k S.mu_c) g₁ g₂ g₃ g₄ ≤ C_tree * r⁻¹ := by
        intro k hk
        set hL := dyadicHalf k
        set L : ℝ := (evenSide hL : ℝ)
        have hL20K : 20 * K ≤ L := by
          dsimp only [L, hL]; rw [evenSide_dyadicHalf]
          exact hk₁ k (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk)
        have hhL_ge : max halfL₀_S halfL₀_tc ≤ hL := by
          have h1 := hk₂ k (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk)
          have h2 : max halfL₀_S halfL₀_tc + 1 ≤ 2 ^ k := by exact_mod_cast h1
          unfold hL dyadicHalf; omega
        obtain ⟨n₀_S, hn₀_S⟩ := hS_up hL (le_trans (le_max_left _ _) hhL_ge)
        obtain ⟨n₀_tc, hn₀_tc⟩ := htc hL (le_trans (le_max_right _ _) hhL_ge)
        -- For sufficiently large n, latticeNegHalfCum4 ≤ C_tree * r⁻¹
        have hev_n : ∀ᶠ n in atTop,
            latticeNegHalfCum4 n hL S.lam (S.b_c n)
              (fun x => g₁ (sitePos n hL x)) (fun x => g₂ (sitePos n hL x))
              (fun x => g₃ (sitePos n hL x)) (fun x => g₄ (sitePos n hL x)) ≤ C_tree * r⁻¹ := by
          have hmesh_ev : ∀ᶠ n in atTop, mesh n ≤ r / 4 :=
            mesh_tendsto_zero.eventually (ge_mem_nhds (by positivity))
          filter_upwards [eventually_ge_atTop (max 1 (max n₀_S n₀_tc)), hmesh_ev] with n hn hmesh
          have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
          have hnS : max 1 n₀_S ≤ n := max_le hn1 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
          have hntc : max 1 n₀_tc ≤ n := max_le hn1 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
          exact lattice_tree_short_upper S hZ hK K r M₁ M₂ M₃ M₄ C_S
            hK1 hr hr1 (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) hC_S
            n hL hn1 hmesh hL20K (hn₀_tc n hntc).1 (hn₀_S n hnS)
            f₁ f₂ f₃ f₄ hf₁ hf₂ hf₃ hf₄ hK₁ hK₂ hK₃ hK₄
            (hM_le f₁ M₁₀ hM₁₀) (hM_le f₂ M₂₀ hM₂₀) (hM_le f₃ M₃₀ hM₃₀) (hM_le f₄ M₄₀ hM₄₀)
        exact le_of_tendsto (hcum_stage1 k (le_trans (le_max_left _ _) hk)) hev_n
      have hcrit_upper : (-1 / 2 : ℝ) * fieldFourthCumulant S.criticalLaw g₁ g₂ g₃ g₄ ≤ C_tree * r⁻¹ :=
        le_of_tendsto hcum_stage2 (eventually_atTop.mpr ⟨k_big, htor_upper⟩)
      have hD_le : D ≤ 2 * C_tree * r⁻¹ := by
        change -fieldFourthCumulant _ _ _ _ _ ≤ 2 * C_tree * r⁻¹
        linarith
      have hA_lo : c_A * r⁻¹ ≤ cubeAverage st1.G r := (hA_short r hr hr1.le).1
      have hV_ge : (c_V * c_A) * r⁻¹ ≤ V := by
        calc (c_V * c_A) * r⁻¹ = c_V * (c_A * r⁻¹) := by ring
          _ ≤ c_V * cubeAverage st1.G r := mul_le_mul_of_nonneg_left hA_lo hc_V.le
          _ ≤ V := hV_lo
      have hr_inv_le : r⁻¹ ≤ V ^ 2 * r / (c_V * c_A) ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos (mul_pos hc_V hc_A))]
        have hsq := pow_le_pow_left₀ (by positivity) hV_ge 2
        have hsq_eq : ((c_V * c_A) * r⁻¹) ^ 2 * r = r⁻¹ * (c_V * c_A) ^ 2 := by field_simp
        have hmul := mul_le_mul_of_nonneg_right hsq hr.le
        linarith
      calc D ≤ 2 * C_tree * r⁻¹ := hD_le
        _ ≤ 2 * C_tree * (V ^ 2 * r / (c_V * c_A) ^ 2) :=
            mul_le_mul_of_nonneg_left hr_inv_le (by positivity)
        _ = C_lt * V ^ 2 * r := by dsimp [C_lt]; ring
        _ ≤ max C_ge C_lt * V ^ 2 * r :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg V)) hr.le

end Phi4Critical.Proofs.Step2Cumulant
end
