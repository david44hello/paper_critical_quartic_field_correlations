-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Phi4Critical.Model
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

namespace Phi4Critical.Proofs.SiteTorus

open Phi4Critical.Model MeasureTheory Set Filter

set_option autoImplicit false
set_option relaxedAutoImplicit false

private lemma mesh_bounds (n : ℕ) : 0 < mesh n ∧ mesh n ≤ 1 := by
  rw [mesh, zpow_neg, zpow_natCast]
  exact ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))⟩

-- Rounding preserves any interval whose endpoints are sites, including the
-- two representatives of a torus face.
private lemma round_inside {a y : ℝ} (ha : 0 < a) (m : ℤ) (hy : |y| ≤ a * (m : ℝ)) :
    |a * (round (y / a) : ℝ)| ≤ a * (m : ℝ) := by
  have mono : Monotone (round : ℝ → ℤ) := by
    intro u v huv
    rw [round_eq, round_eq]
    exact Int.floor_mono (add_le_add huv le_rfl)
  have h : |y / a| ≤ (m : ℝ) := by
    rw [abs_div, abs_of_pos ha, div_le_iff₀ ha, mul_comm]
    exact hy
  have hlo : -m ≤ round (y / a) := by
    simpa only [round_intCast] using mono (show ((-m : ℤ) : ℝ) ≤ y / a by
      rw [Int.cast_neg]
      exact (abs_le.mp h).1)
  have hhi : round (y / a) ≤ m := by simpa using mono (abs_le.mp h).2
  rw [abs_mul, abs_of_pos ha]
  apply mul_le_mul_of_nonneg_left _ ha.le
  exact abs_le.mpr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

private lemma grid_inside (n halfL : ℕ) {x : E3} (hx : supNorm x ≤ (evenSide halfL : ℝ) / 2) :
    supNorm (gridPoint n (roundedIndex n x)) ≤ (evenSide halfL : ℝ) / 2 := by
  let m : ℤ := ((halfL : ℤ) + 1) * 2 ^ n
  have face : (evenSide halfL : ℝ) / 2 = mesh n * (m : ℝ) := by
    simp only [evenSide, mesh, m, zpow_neg, zpow_natCast]
    push_cast
    field_simp
  rw [face, supNorm, max_le_iff, max_le_iff] at hx
  rw [face]
  have ha := (mesh_bounds n).1
  exact max_le (round_inside ha m hx.1)
    (max_le (round_inside ha m hx.2.1) (round_inside ha m hx.2.2))

private lemma grid_error (n : ℕ) (x : E3) :
    supNorm x ≤ supNorm (gridPoint n (roundedIndex n x)) + mesh n / 2 := by
  let y := gridPoint n (roundedIndex n x)
  have ha := (mesh_bounds n).1
  have coord (i : Fin 3) (hi : |y i| ≤ supNorm y) : |x i| ≤ supNorm y + mesh n / 2 := by
    have h := mul_le_mul_of_nonneg_left
      ((abs_sub_abs_le_abs_sub _ _).trans (abs_sub_round (x i / mesh n))) ha.le
    rw [mul_sub, abs_div, abs_of_pos ha, mul_div_cancel₀ _ ha.ne'] at h
    change |mesh n * (round (x i / mesh n) : ℝ)| ≤ supNorm y at hi
    rw [abs_mul, abs_of_pos ha] at hi
    linarith only [h, hi]
  exact max_le (coord 0 (le_max_left _ _))
    (max_le (coord 1 ((le_max_left _ _).trans (le_max_right _ _)))
      (coord 2 ((le_max_right _ _).trans (le_max_right _ _))))

private def edgeFactor (C : ℝ) : ℝ := C * (C * (20 : ℝ) ^ ((3 : ℝ) / 2))

-- Throughout the outer region the scale ratio in the rough bound is at most 20.
private lemma edge_bound {S : Phi4Data} (h : ZhaoSiteInputs S) {n : ℕ} (hn : 1 ≤ n)
    {L : ℝ} (hL : 40 ≤ L) {z : Fin 3 → ℤ}
    (hlo : L / 20 ≤ supNorm (gridPoint n z)) (hhi : supNorm (gridPoint n z) ≤ L / 2) :
    |S.G_a n z| ≤ edgeFactor h.C * siteAverage S n L := by
  let t := max (supNorm (gridPoint n z)) (mesh n)
  have ht : mesh n ≤ t := le_max_right _ _
  have htpos := (mesh_bounds n).1.trans_le ht
  have htL : t ≤ L := max_le (by linarith only [hhi, hL])
    (by linarith only [(mesh_bounds n).2, hL])
  have hratio : L / t ≤ 20 := by
    apply (div_le_iff₀ htpos).mpr
    linarith only [show L / 20 ≤ t from hlo.trans (le_max_left _ _)]
  obtain ⟨hA, _, hr⟩ := h.rough n hn t L ht htL
  have havg := (div_le_iff₀ hA).mp hr
  have hpow := Real.rpow_le_rpow (div_nonneg (by linarith only [hL]) htpos.le)
    hratio (show 0 ≤ (3 : ℝ) / 2 by norm_num)
  obtain ⟨hl, hu⟩ := h.pair n hn z
  have hg := (mul_pos h.hc (h.rough n hn t t ht le_rfl).1).le.trans hl
  rw [abs_of_nonneg hg]
  calc
    S.G_a n z ≤ h.C * siteAverage S n t := hu
    _ ≤ h.C * (h.C * (20 : ℝ) ^ ((3 : ℝ) / 2) * siteAverage S n L) :=
      mul_le_mul_of_nonneg_left (havg.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow h.hC.le) hA.le)) h.hC.le
    _ = edgeFactor h.C * siteAverage S n L := (mul_assoc _ _ _).symm

/-- Transfer the periodic site estimates to the cell fills, allowing for cells
that straddle the boundary of the inner cube. -/
theorem torus_cells {S : Phi4Data} (h : ZhaoSiteInputs S) (K : ℝ) (hK : 0 < K)
    (hcomp : ∀ n, 1 ≤ n → ∀ r, mesh n ≤ r → siteAverage S n r ≤ K * S.A_a n r) :
    ∃ C : ℝ, 0 < C ∧ ∃ halfL₀ : ℕ, ∀ (halfL : ℕ), halfL₀ ≤ halfL →
    let L : ℝ := (evenSide halfL : ℝ)
    ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n →
      (∀ x : LatSite n halfL, 0 ≤ S.S_lat n halfL x) ∧
      (∀ x : E3, supNorm x ≤ L / 10 →
        |S.S_cell n halfL x - S.G_a_cell n x| ≤ C * S.A_a n L) ∧
      (∀ x : E3, supNorm x < L / 2 → L / 10 < supNorm x →
        S.S_cell n halfL x ≤ C * S.A_a n L) := by
  have he : 0 < edgeFactor h.C := by
    have := h.hC
    unfold edgeFactor
    positivity
  let C := (h.C + edgeFactor h.C) * K
  obtain ⟨h₀, htorus⟩ := h.torus
  refine ⟨C, mul_pos (add_pos h.hC he) hK, max h₀ 19, ?_⟩
  intro halfL hhalf
  let L : ℝ := (evenSide halfL : ℝ)
  have hL : 40 ≤ L := by
    have hnat : 40 ≤ evenSide halfL := by
      unfold evenSide
      omega
    unfold L
    exact_mod_cast hnat
  obtain ⟨n₀, hs⟩ := htorus halfL ((le_max_left _ _).trans hhalf)
  refine ⟨max n₀ 1, ?_⟩
  intro n hn
  obtain ⟨hn₀, hn1⟩ := max_le_iff.mp hn
  obtain ⟨hnonneg, hinner, houter⟩ := hs n hn₀
  have ha := (mesh_bounds n).2
  have haL : mesh n ≤ L := by linarith only [hL, ha]
  have hA := (h.rough n hn1 L L haL le_rfl).1
  have hsum : h.C * siteAverage S n L + edgeFactor h.C * siteAverage S n L ≤
      C * S.A_a n L := by
    unfold C
    rw [← add_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hcomp n hn1 L haL) (add_pos h.hC he).le
  have hbase : h.C * siteAverage S n L ≤ C * S.A_a n L :=
    (le_add_of_nonneg_right (mul_pos he hA).le).trans hsum
  have both (x : E3) (hx : supNorm x < L / 2) :
      |S.S_cell n halfL x - S.G_a_cell n x| ≤ C * S.A_a n L ∧
      (L / 10 < supNorm x → S.S_cell n halfL x ≤ C * S.A_a n L) := by
    let z := roundedIndex n x
    have hz : supNorm (gridPoint n z) ≤ L / 2 := grid_inside n halfL hx.le
    have edge (hd : L / 20 ≤ supNorm (gridPoint n z)) :
        |S.G_a_cell n x| ≤ edgeFactor h.C * siteAverage S n L :=
      edge_bound h hn1 hL hd hz
    rcases le_or_gt (supNorm (gridPoint n z)) (L / 10) with hi | ho
    · have hdiff : |S.S_cell n halfL x - S.G_a_cell n x| ≤ h.C * siteAverage S n L :=
        hinner z hi
      refine ⟨hdiff.trans hbase, ?_⟩
      intro hout
      have herr : supNorm x ≤ supNorm (gridPoint n z) + mesh n / 2 := grid_error n x
      have hg := edge (by linarith only [hout, herr, ha, hL])
      apply le_trans _ hsum
      linarith only [(le_abs_self _).trans hdiff, (le_abs_self _).trans hg]
    · have hsx : S.S_cell n halfL x ≤ h.C * siteAverage S n L := houter z hz ho
      have hpos : 0 ≤ S.S_cell n halfL x := hnonneg _
      have hg := edge (by linarith only [ho, hL])
      refine ⟨?_, fun _ => hsx.trans hbase⟩
      apply (abs_sub _ _).trans
      rw [abs_of_nonneg hpos]
      exact (add_le_add hsx hg).trans hsum
  exact ⟨hnonneg, fun x hx => (both x (by linarith only [hx, hL])).1,
    fun x hx => (both x hx).2⟩

end Phi4Critical.Proofs.SiteTorus
end
