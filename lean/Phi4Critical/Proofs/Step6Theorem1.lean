-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Phi4Critical.Model
public import Phi4Critical.Proofs.Step1Transfer
public import Phi4Critical.Proofs.Step2Cumulant
public import Phi4Critical.Proofs.Step3Tightness
public import Phi4Critical.Proofs.Step4Lemma2
public import Phi4Critical.Proofs.Step5Lemma3
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Step 6 (Section 4): Compactness upgrade, lower power `1 + ε`, and assembly of Theorem 1

Complete proof (all steps proved in this module):
1. `dyadic_lower_power`: dyadic iteration from uniform halving gap `χ(R)/χ(R/2) ≤ 4 - δ`
   plus rough lower bound on bounded ratios/scales -> `c (R/s)^{1 + ε} ≤ A(s) / A(R)`.
2. `lower_power_bound`: compactness (`Step3Tightness.rescaled_compact_A`) +
   `Step4Lemma2.transverse_gaussian_monotonicity` + `Step5Lemma3.lemma_3_proved` ->
   uniform halving gap -> `dyadic_lower_power`.
3. `theorem_1_proved`: assembles all conclusions of `Theorem1Conclusion S.criticalLaw fStar`, including
   the abstract's pointwise a.e. decay corollary at large distances (`1 ≤ ‖x‖`).
-/

@[expose] public section
noncomputable section

namespace Phi4Critical.Proofs.Step6Theorem1

open Filter MeasureTheory Set Phi4Critical.Model
open Phi4Critical.Proofs.Step1Transfer Phi4Critical.Proofs.Step2Cumulant
open Phi4Critical.Proofs.Step3Tightness Phi4Critical.Proofs.Step4Lemma2
open Phi4Critical.Proofs.Step5Lemma3
open scoped Topology BigOperators

/-- Pure dyadic iteration lemma for the lower power bound: if `χ(R) = R³ A(R)` satisfies
`χ(R) / χ(R/2) ≤ 4 - δ` (`0 < δ < 4`) for all `R ≥ R₀ ≥ 1`, and rough bounds hold on
bounded scales/ratios, then `∃ eps c > 0, ∀ 1 ≤ s ≤ R, c * (R/s)^(1+eps) ≤ A(s) / A(R)`. -/
theorem dyadic_lower_power
    {A : ℝ → ℝ} {δ R₀ c_r : ℝ}
    (hδ0 : 0 < δ) (hδ4 : δ < 4) (hR₀ : 1 ≤ R₀) (hcr : 0 < c_r)
    (hA_pos : ∀ R : ℝ, 1 ≤ R → 0 < A R)
    (hrough_lo : ∀ s R : ℝ, 1 ≤ s → s ≤ R → c_r * (R / s) ≤ A s / A R)
    (hgap : ∀ R : ℝ, R₀ ≤ R →
      (R ^ 3 * A R) / ((R / 2) ^ 3 * A (R / 2)) ≤ 4 - δ) :
    ∃ eps c : ℝ, 0 < eps ∧ 0 < c ∧
      ∀ s R : ℝ, 1 ≤ s → s ≤ R → c * (R / s) ^ (1 + eps) ≤ A s / A R := by
  have h4δ : 0 < 4 - δ := by linarith
  have hratio_gt : 1 < 4 / (4 - δ) := by
    rw [one_lt_div h4δ]; linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let eps : ℝ := Real.log (4 / (4 - δ)) / Real.log 2
  have heps : 0 < eps := div_pos (Real.log_pos hratio_gt) hlog2
  have h2pow : (2 : ℝ) ^ (1 + eps) = 8 / (4 - δ) := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    have h2eps : (2 : ℝ) ^ eps = 4 / (4 - δ) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have : Real.log 2 * eps = Real.log (4 / (4 - δ)) := by
        dsimp [eps]; field_simp
      rw [this, Real.exp_log (by positivity)]
    rw [h2eps]; ring
  -- Single halving step: for R ≥ 2 * R₀, A(R/2) / A(R) ≥ 2^(1+eps)
  have hstep : ∀ R : ℝ, 2 * R₀ ≤ R → (2 : ℝ) ^ (1 + eps) ≤ A (R / 2) / A R := by
    intro R hR
    have hR1 : 1 ≤ R := by linarith
    have hR2 : 1 ≤ R / 2 := by linarith
    have hR_R₀ : R₀ ≤ R := by linarith
    have hAR : 0 < A R := hA_pos R hR1
    have hAR2 : 0 < A (R / 2) := hA_pos (R / 2) hR2
    have hRpos : 0 < R := by linarith
    have hg := hgap R hR_R₀
    have hsimp : (R ^ 3 * A R) / ((R / 2) ^ 3 * A (R / 2)) = 8 * (A R / A (R / 2)) := by
      field_simp; ring
    rw [hsimp] at hg
    rw [h2pow]
    have hmul : 8 * A R ≤ (4 - δ) * A (R / 2) := by
      have := (mul_le_mul_of_nonneg_right hg hAR2.le)
      have hne : A (R / 2) ≠ 0 := hAR2.ne'
      have hlhs : 8 * (A R / A (R / 2)) * A (R / 2) = 8 * A R := by field_simp
      linarith
    rw [div_le_div_iff₀ h4δ hAR]
    linarith
  -- Induction on k halving steps: for R ≥ 2^k * R₀, (2^k)^(1+eps) ≤ A(R / 2^k) / A(R)
  have hiter : ∀ k : ℕ, ∀ R : ℝ, (2 : ℝ) ^ k * R₀ ≤ R →
      ((2 : ℝ) ^ k) ^ (1 + eps) ≤ A (R / (2 : ℝ) ^ k) / A R := by
    intro k
    induction k with
    | zero =>
      intro R hR
      have hR1 : 1 ≤ R := by simp at hR; linarith
      have hAR : 0 < A R := hA_pos R hR1
      simp [hAR.ne']
    | succ k ih =>
      intro R hR
      have hR_ge : 2 * R₀ ≤ R := by
        have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
        have : (2 : ℝ) ^ (k + 1) * R₀ = 2 * ((2 : ℝ) ^ k * R₀) := by rw [pow_succ]; ring
        nlinarith
      have hRhalf : (2 : ℝ) ^ k * R₀ ≤ R / 2 := by
        have : (2 : ℝ) ^ (k + 1) * R₀ = 2 * ((2 : ℝ) ^ k * R₀) := by rw [pow_succ]; ring
        linarith
      have h1 := hstep R hR_ge
      have h2 := ih (R / 2) hRhalf
      have hR1 : 1 ≤ R := by linarith
      have hR2 : 1 ≤ R / 2 := by linarith
      have hAR : 0 < A R := hA_pos R hR1
      have hAR2 : 0 < A (R / 2) := hA_pos (R / 2) hR2
      have hdiv : R / 2 / (2 : ℝ) ^ k = R / (2 : ℝ) ^ (k + 1) := by
        rw [pow_succ]; ring
      rw [hdiv] at h2
      have hprod := mul_le_mul h2 h1 (by positivity) (div_nonneg (hA_pos _ (by
        have h2p : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
        rw [le_div_iff₀ h2p]; nlinarith)).le hAR2.le)
      have hcancel : A (R / (2 : ℝ) ^ (k + 1)) / A (R / 2) * (A (R / 2) / A R) =
          A (R / (2 : ℝ) ^ (k + 1)) / A R := by field_simp
      rw [hcancel] at hprod
      have hpow_eq : ((2 : ℝ) ^ (k + 1)) ^ (1 + eps) =
          ((2 : ℝ) ^ k) ^ (1 + eps) * (2 : ℝ) ^ (1 + eps) := by
        rw [pow_succ, Real.mul_rpow (by positivity) (by norm_num)]
      rw [hpow_eq]
      exact hprod
  -- Now cover all 1 ≤ s ≤ R with constant c = c_r / (2 * R₀)^eps
  have h2R0_pos : 0 < 2 * R₀ := by linarith
  refine ⟨eps, c_r / (2 * R₀) ^ eps, heps, by positivity, ?_⟩
  intro s R hs hsR
  let s₀ : ℝ := max s R₀
  have hs_le_s0 : s ≤ s₀ := le_max_left _ _
  have hR0_le_s0 : R₀ ≤ s₀ := le_max_right _ _
  have hs0_pos : 0 < s₀ := by linarith
  by_cases hcase : R ≤ s₀
  · -- R ≤ max(s, R₀) ≤ R₀ * s, so R / s ≤ R₀ ≤ 2 * R₀
    have hRs_le : R / s ≤ 2 * R₀ := by
      rw [div_le_iff₀ (by linarith)]
      have hs0_le : s₀ ≤ R₀ * s := max_le (by nlinarith) (by nlinarith)
      nlinarith
    have hRs_pos : 0 < R / s := div_pos (by linarith) (by linarith)
    have hpow_le : (R / s) ^ eps ≤ (2 * R₀) ^ eps :=
      Real.rpow_le_rpow hRs_pos.le hRs_le heps.le
    have hsplit : (R / s) ^ (1 + eps) = (R / s) * (R / s) ^ eps := by
      rw [Real.rpow_add hRs_pos, Real.rpow_one]
    rw [hsplit]
    calc c_r / (2 * R₀) ^ eps * (R / s * (R / s) ^ eps)
        = c_r * (R / s) * ((R / s) ^ eps / (2 * R₀) ^ eps) := by ring
      _ ≤ c_r * (R / s) * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact (div_le_one (by positivity)).mpr hpow_le
      _ = c_r * (R / s) := mul_one _
      _ ≤ A s / A R := hrough_lo s R hs hsR
  · -- R > s₀ ≥ R₀: pick k = ⌊log₂(R / s₀)⌋ so 2^k s₀ ≤ R < 2^(k+1) s₀
    push Not at hcase
    have hratio_ge1 : 1 ≤ R / s₀ := (one_le_div hs0_pos).mpr hcase.le
    let k : ℕ := Nat.floor (Real.log (R / s₀) / Real.log 2)
    have hk_le : (k : ℝ) ≤ Real.log (R / s₀) / Real.log 2 :=
      Nat.floor_le (div_nonneg (Real.log_nonneg hratio_ge1) hlog2.le)
    have hlt_k1 : Real.log (R / s₀) / Real.log 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2k_le : (2 : ℝ) ^ k ≤ R / s₀ := by
      have h1 : Real.log 2 * (k : ℝ) ≤ Real.log (R / s₀) := by
        have := mul_le_mul_of_nonneg_left hk_le hlog2.le
        rwa [mul_div_cancel₀ _ hlog2.ne'] at this
      have h2 := Real.exp_le_exp.mpr h1
      rw [Real.exp_log (by positivity), ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        Real.rpow_natCast] at h2
      exact h2
    have hlt_2k1 : R / s₀ < (2 : ℝ) ^ (k + 1) := by
      have h1 : Real.log (R / s₀) < Real.log 2 * ((k : ℝ) + 1) := by
        have := mul_lt_mul_of_pos_left hlt_k1 hlog2
        rwa [mul_div_cancel₀ _ hlog2.ne'] at this
      have h2 := Real.exp_lt_exp.mpr h1
      rw [Real.exp_log (by positivity), ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
      have hcast : ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      rwa [hcast, Real.rpow_natCast] at h2
    let R' : ℝ := R / (2 : ℝ) ^ k
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hR'_ge_s0 : s₀ ≤ R' := by
      dsimp [R']; rw [le_div_iff₀ h2k_pos]
      have := (le_div_iff₀ hs0_pos).mp h2k_le
      linarith
    have hR'_lt_2s0 : R' < 2 * s₀ := by
      dsimp [R']; rw [div_lt_iff₀ h2k_pos]
      have := (div_lt_iff₀ hs0_pos).mp hlt_2k1
      rw [pow_succ] at this
      linarith
    have hR'_ge_s : s ≤ R' := le_trans hs_le_s0 hR'_ge_s0
    have hR'_ge_1 : 1 ≤ R' := le_trans hs hR'_ge_s
    have hR'_over_s_le : R' / s ≤ 2 * R₀ := by
      rw [div_le_iff₀ (by linarith)]
      have hs0_le : s₀ ≤ R₀ * s := max_le (by nlinarith) (by nlinarith)
      nlinarith
    have h1 := hiter k R (by
      have := (le_div_iff₀ hs0_pos).mp h2k_le
      nlinarith)
    have h2 := hrough_lo s R' hs hR'_ge_s
    have hAR : 0 < A R := hA_pos R (by linarith)
    have hAR' : 0 < A R' := hA_pos R' hR'_ge_1
    have hR's_pos : 0 < R' / s := div_pos (by linarith) (by linarith)
    have hpow_R's : (R' / s) ^ eps ≤ (2 * R₀) ^ eps :=
      Real.rpow_le_rpow hR's_pos.le hR'_over_s_le heps.le
    have h2' : c_r / (2 * R₀) ^ eps * (R' / s) ^ (1 + eps) ≤ A s / A R' := by
      rw [Real.rpow_add hR's_pos, Real.rpow_one]
      calc c_r / (2 * R₀) ^ eps * (R' / s * (R' / s) ^ eps)
          = c_r * (R' / s) * ((R' / s) ^ eps / (2 * R₀) ^ eps) := by ring
        _ ≤ c_r * (R' / s) * 1 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact (div_le_one (by positivity)).mpr hpow_R's
        _ = c_r * (R' / s) := mul_one _
        _ ≤ A s / A R' := h2
    have hprod := mul_le_mul h2' h1 (by positivity) (div_nonneg (hA_pos s hs).le hAR'.le)
    have hcancel : A s / A R' * (A R' / A R) = A s / A R := by field_simp
    have hlhs : c_r / (2 * R₀) ^ eps * (R' / s) ^ (1 + eps) * ((2 : ℝ) ^ k) ^ (1 + eps) =
        c_r / (2 * R₀) ^ eps * (R / s) ^ (1 + eps) := by
      rw [mul_assoc, ← Real.mul_rpow hR's_pos.le h2k_pos.le]
      congr 2
      dsimp [R']
      field_simp
    rw [hlhs, hcancel] at hprod
    exact hprod

/-- Compactness upgrade and lower infrared power bound `c (R/s)^{1 + ε} ≤ A(s) / A(R)`
for `1 ≤ s ≤ R` (the paper, §4, left-hand side of `(1.1)`). -/
theorem lower_power_bound
    (S : Phi4Setup)
    (hZ : ZhaoInputs S)
    (hK : Goel261KInputs S)
    (hH : HuangInputs S)
    (hG : Goel287Inputs S)
    (hPW : PeroniWeberInputs S hG)
    (hStd : StandardAnalysisInputs)
    (st1 : Step1Result S) :
    ∃ eps c : ℝ, 0 < eps ∧ 0 < c ∧
      ∀ s R : ℝ, 1 ≤ s → s ≤ R →
        c * (R / s) ^ (1 + eps) ≤ cubeAverage st1.G s / cubeAverage st1.G R := by
  let A := cubeAverage st1.G
  -- First prove uniform halving gap by contradiction via compactness + Lemma 2 + H_B + Lemma 3
  have hgap_eta : ∃ η : ℝ, 0 < η ∧ ∃ R₀ : ℝ, 2 ≤ R₀ ∧
      ∀ R : ℝ, R₀ ≤ R → (1 / 4 : ℝ) + η ≤ (1 / 8 : ℝ) * (A (R / 2) / A R) := by
    by_contra hno
    push Not at hno
    have hex : ∀ n : ℕ, ∃ R : ℝ, (n : ℝ) + 2 ≤ R ∧
        (1 / 8 : ℝ) * (A (R / 2) / A R) < 1 / 4 + 1 / ((n : ℝ) + 1) := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact hno (1 / ((n : ℝ) + 1)) hpos ((n : ℝ) + 2) (by linarith)
    choose R hR_ge hR_lt using hex
    have hR1 : ∀ j : ℕ, 1 ≤ R j := fun j => by linarith [hR_ge j]
    have hRtop : Tendsto R atTop atTop :=
      tendsto_atTop_mono hR_ge
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    obtain ⟨φ, ν, hφ_mono, hν_tend⟩ := rescaled_compact_A S hG hStd st1 R hR1 hRtop
    have hRφ1 : ∀ j : ℕ, 1 ≤ R (φ j) := fun j => hR1 (φ j)
    have hRφtop : Tendsto (R ∘ φ) atTop atTop := hRtop.comp hφ_mono.tendsto_atTop
    have hν_acc : IsAccumulationLaw S.criticalLaw (fun r => Real.sqrt (cubeAverage st1.G r)) ν :=
      ⟨R ∘ φ, hRφ1, hRφtop, hν_tend⟩
    obtain ⟨d⟩ := accumulation_limit_data_A S hZ hK hH hG st1 ν (R ∘ φ) hRφ1 hRφtop hν_tend
    have hlem2 := lemma_2_proved S hZ hK hH hG hPW hStd
    obtain ⟨hν_Eucl, hν_RP⟩ := hlem2.2.2 st1.G st1.hrep ν hν_acc
    obtain ⟨k, hk_rep, hk_ae, hk_bound⟩ := exists_radial_cov_density hν_Eucl d.hrep_ν d.hG_ν_bound
    -- Pass A(R_{φ j}/2) / A(R_{φ j}) → cubeAverage d.G_ν (1/2) = 8 * ∫_{Q_{1/2}} k ‖x‖
    have htend_half : Tendsto (fun j => A (R (φ j) / 2) / A (R (φ j))) atTop
        (𝓝 (cubeAverage d.G_ν (1 / 2))) := by
      have h := d.hA_star_tendsto (1 / 2) (by norm_num)
      convert h using 2 with j
      simp [A, Function.comp_apply, div_eq_mul_inv]
    have hle_two : cubeAverage d.G_ν (1 / 2) ≤ 2 := by
      have hbound_seq : ∀ j : ℕ, A (R (φ j) / 2) / A (R (φ j)) ≤
          2 + 8 / ((φ j : ℝ) + 1) := fun j => by
        have h := hR_lt (φ j)
        have hdiv : (8 : ℝ) * (1 / ((φ j : ℝ) + 1)) = 8 / ((φ j : ℝ) + 1) := by ring
        linarith
      have htend_rhs : Tendsto (fun j : ℕ => (2 : ℝ) + 8 / ((φ j : ℝ) + 1)) atTop (𝓝 2) := by
        have h1 : Tendsto (fun j : ℕ => (φ j : ℝ) + 1) atTop atTop :=
          (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
        have h2 : Tendsto (fun j : ℕ => (8 : ℝ) / ((φ j : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop h1
        simpa using tendsto_const_nhds.add h2
      exact le_of_tendsto_of_tendsto htend_half htend_rhs (Eventually.of_forall hbound_seq)
    have hint_half_eq : ∫ x in cube (1 / 2), k ‖x‖ = (1 / 8 : ℝ) * cubeAverage d.G_ν (1 / 2) := by
      have hcongr : ∫ x in cube (1 / 2), d.G_ν x = ∫ x in cube (1 / 2), k ‖x‖ :=
        setIntegral_congr_ae measurableSet_cube_aux (hk_ae.mono fun x hx _ => hx)
      rw [← hcongr]
      simp only [cubeAverage]
      have hpow : (1 / 2 : ℝ) ^ (-3 : ℝ) = 8 := by norm_num
      rw [hpow]
      ring
    have hint_one_eq : ∫ x in cube 1, k ‖x‖ = 1 := by
      have hcongr : ∫ x in cube 1, d.G_ν x = ∫ x in cube 1, k ‖x‖ :=
        setIntegral_congr_ae measurableSet_cube_aux (hk_ae.mono fun x hx _ => hx)
      rw [← hcongr]
      have h1 := d.hA_star_one
      simp only [cubeAverage, Real.one_rpow, one_mul] at h1
      exact h1
    have hmono := transverse_gaussian_monotonicity hν_Eucl hν_RP d.hmean_zero hk_rep hint_one_eq hk_bound
    have hint_le : ∫ x in cube (1 / 2), k ‖x‖ ≤ 1 / 4 := by
      rw [hint_half_eq]; linarith
    have hint_eq : ∫ x in cube (1 / 2), k ‖x‖ = 1 / 4 := le_antisymm hint_le hmono.1
    obtain ⟨a₀, ha₀, hk_coul⟩ := hmono.2 hint_eq
    have hlem3 := lemma_3_proved S hZ hK hH hG hPW hStd st1.G st1.hrep ν hν_acc k hk_rep
    exact hlem3 ⟨a₀, 1, ha₀, zero_lt_one, hk_coul⟩
  -- Deduce χ(R)/χ(R/2) ≤ 4 - δ and apply dyadic_lower_power
  obtain ⟨η, hη, R₀, hR₀2, hgap⟩ := hgap_eta
  obtain ⟨c_r, _, hcr, _, hrough⟩ := st1.hrough
  have hδ0 : 0 < 16 * η / (1 + 4 * η) := by positivity
  have hδ4 : 16 * η / (1 + 4 * η) < 4 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have hχ_gap : ∀ R : ℝ, R₀ ≤ R →
      (R ^ 3 * A R) / ((R / 2) ^ 3 * A (R / 2)) ≤ 4 - 16 * η / (1 + 4 * η) := by
    intro R hR
    have hR1 : 1 ≤ R := by linarith
    have hR2 : 1 ≤ R / 2 := by linarith
    have hAR : 0 < A R := st1.hA_pos R (by linarith)
    have hAR2 : 0 < A (R / 2) := st1.hA_pos (R / 2) (by linarith)
    have hRpos : 0 < R := by linarith
    have hg := hgap R hR
    have hsimp : (R ^ 3 * A R) / ((R / 2) ^ 3 * A (R / 2)) = 8 * (A R / A (R / 2)) := by
      field_simp; ring
    rw [hsimp]
    have h4_eq : 4 - 16 * η / (1 + 4 * η) = 4 / (1 + 4 * η) := by field_simp; ring
    rw [h4_eq]
    have hpos1 : 0 < 1 + 4 * η := by linarith
    have hmul : (1 + 4 * η) * (2 * A R) ≤ A (R / 2) := by
      have := mul_le_mul_of_nonneg_right hg hAR.le
      have : (1 / 8 : ℝ) * (A (R / 2) / A R) * A R = A (R / 2) / 8 := by field_simp
      linarith
    rw [le_div_iff₀ hpos1]
    have : 8 * (A R / A (R / 2)) * (1 + 4 * η) = 4 * ((1 + 4 * η) * (2 * A R)) / A (R / 2) := by
      ring
    rw [this, div_le_iff₀ hAR2]
    linarith
  exact dyadic_lower_power hδ0 hδ4 (by linarith : 1 ≤ R₀) hcr
    (fun R hR => st1.hA_pos R (by linarith))
    (fun s R hs hsR => (hrough s R (by linarith) hsR).1)
    hχ_gap
where
  measurableSet_cube_aux {r : ℝ} : MeasurableSet (cube r) := by
    have hcont : Continuous supNorm := by
      unfold supNorm
      fun_prop
    exact isClosed_le hcont continuous_const |>.measurableSet

/-- **Theorem 1** (`\label{main}`): complete assembly of all conclusions of Theorem 1
from Steps 1–6. -/
theorem theorem_1_proved
    (S : Phi4Setup)
    (hZ : ZhaoInputs S)
    (hK : Goel261KInputs S)
    (hH : HuangInputs S)
    (hG : Goel287Inputs S)
    (hPW : PeroniWeberInputs S hG)
    (hStd : StandardAnalysisInputs)
    (fStar : RealTest) (hfStar : IsProfile fStar) :
    Theorem1Conclusion S.criticalLaw fStar := by
  obtain ⟨st1⟩ := step1_transfer S hZ hK hH hG
  refine ⟨st1.G, st1.hrep, ?_, st1.hG_comp, st1.hV_comp fStar hfStar, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 0 < A(r), 0 < V_r, MemLp 2
    obtain ⟨cV, CV, hcV, _, hV⟩ := st1.hV_comp fStar hfStar
    intro r hr
    have hAr := st1.hA_pos r hr
    have hVr : 0 < fieldVar S.criticalLaw (dilateTest r hr fStar) :=
      lt_of_lt_of_le (mul_pos hcV hAr) (hV r hr).1
    exact ⟨hAr, hVr, st1.hmemLp 2 (dilateTest r hr fStar)⟩
  · -- Two-sided strict powers (1) + abstract pointwise a.e. decay for 1 ≤ ‖x‖
    obtain ⟨eps, c_lo, heps, hclo, hlo⟩ := lower_power_bound S hZ hK hH hG hPW hStd st1
    obtain ⟨xi, C_hi, hxi, hChi, hhi⟩ := st1.hupper_power
    obtain ⟨cG, CG, hcG, hCG, hGcomp⟩ := st1.hG_comp
    have hA1 : 0 < cubeAverage st1.G 1 := st1.hA_pos 1 zero_lt_one
    refine ⟨eps, xi, c_lo, C_hi, cG * cubeAverage st1.G 1 / C_hi,
      CG * cubeAverage st1.G 1 / c_lo,
      heps, hxi, hclo, hChi, by positivity, by positivity, ?_, ?_⟩
    · intro s R hs hsR
      exact ⟨hlo s R hs hsR, hhi s R hs hsR⟩
    · filter_upwards [hGcomp] with x hx h1x
      have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one h1x
      have hAx_pos : 0 < cubeAverage st1.G ‖x‖ := st1.hA_pos ‖x‖ hx_pos
      have hlo_x := hlo 1 ‖x‖ le_rfl h1x
      have hhi_x := hhi 1 ‖x‖ le_rfl h1x
      rw [div_one] at hlo_x hhi_x
      constructor
      · have h1 : cubeAverage st1.G 1 / (C_hi * ‖x‖ ^ ((3 : ℝ) / 2 - xi)) ≤
            cubeAverage st1.G ‖x‖ := by
          rw [div_le_iff₀ (mul_pos hChi (Real.rpow_pos_of_pos hx_pos _))]
          have hhi' := (div_le_iff₀ hAx_pos).mp hhi_x
          linarith
        have h2 : cG * cubeAverage st1.G 1 / C_hi * ‖x‖ ^ (-((3 : ℝ) / 2 - xi)) =
            cG * (cubeAverage st1.G 1 / (C_hi * ‖x‖ ^ ((3 : ℝ) / 2 - xi))) := by
          rw [Real.rpow_neg hx_pos.le]
          ring
        rw [h2]
        exact le_trans (mul_le_mul_of_nonneg_left h1 hcG.le) hx.1
      · have h1 : cubeAverage st1.G ‖x‖ ≤
            cubeAverage st1.G 1 / (c_lo * ‖x‖ ^ (1 + eps)) := by
          rw [le_div_iff₀ (mul_pos hclo (Real.rpow_pos_of_pos hx_pos _))]
          have hlo' := (le_div_iff₀ hAx_pos).mp hlo_x
          linarith
        have h2 : CG * cubeAverage st1.G 1 / c_lo * ‖x‖ ^ (-(1 + eps)) =
            CG * (cubeAverage st1.G 1 / (c_lo * ‖x‖ ^ (1 + eps))) := by
          rw [Real.rpow_neg hx_pos.le]
          ring
        rw [h2]
        exact le_trans hx.2 (mul_le_mul_of_nonneg_left h1 hCG.le)
  · -- Shape-uniform lower bound (7)
    intro K hKpos
    exact fourth_cumulant_uniform_lower S hZ hK hH hG st1 K hKpos
  · -- Two-sided fourth-cumulant scaling (2)
    intro f₁ f₂ f₃ f₄ hf₁ hf₂ hf₃ hf₄
    exact fourth_cumulant_two_sided S hZ hK hH hG st1 fStar hfStar f₁ f₂ f₃ f₄ hf₁ hf₂ hf₃ hf₄
  · -- Tightness of X_r / √V_r for r ≥ 1
    exact (rescaled_tight_V S hG hStd st1 fStar hfStar).1
  · -- These laws have at least one accumulation law at diverging scales.
    exact (rescaled_tight_V S hG hStd st1 fStar hfStar).2
  · -- Strict non-Gaussianity of every accumulation law of X_r / √V_r
    intro ν hν g₁ g₂ g₃ g₄ hg₁ hg₂ hg₃ hg₄
    exact accumulation_nongaussian_V S hZ hK hH hG st1 fStar hfStar ν hν g₁ g₂ g₃ g₄ hg₁ hg₂ hg₃ hg₄

end Phi4Critical.Proofs.Step6Theorem1
end
