-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Phi4Critical.Model
public import Phi4Critical.Witness
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finsupp.Encodable
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Shared three-dimensional real analysis and uniform-integrability helpers

Pure Mathlib foundations used across Steps 1–5:
1. `cube_measurableSet`, `cube_isCompact`, `cube_volume`: basic geometry of `Q_r = [-r, r]³`.
2. `integrableOn_norm_rpow_closedBall`: `‖x‖^(-p)` is integrable on `closedBall 0 R ⊆ E3`
   for every `0 ≤ p < 3` and `R > 0` (covering `p = 1, 3/2, 2`).
3. `integrableOn_norm_rpow_compl_closedBall`: `‖x‖^(-p)` is integrable on `(closedBall 0 R)ᶜ ⊆ E3`
   for every `p > 3` and `R > 0`.
4. `exists_smooth_nonneg_split`: every compactly supported `f : RealTest` splits as
   `f = g₁ - g₂` with compactly supported nonnegative `g₁, g₂ : RealTest`.
5. `tendsto_integral_of_uniform_L2`: weak convergence of bounded continuous truncations
   plus a uniform `L²` moment bound implies `Integrable` and convergence of expectations.
-/

@[expose] public section
noncomputable section

namespace Phi4Critical.Proofs.Analysis3D

open Filter MeasureTheory Set Phi4Critical.Model Phi4Critical.Witness
open scoped Topology BigOperators

theorem continuous_supNorm : Continuous supNorm := by
  unfold supNorm
  fun_prop

theorem cube_isClosed (r : ℝ) : IsClosed (cube r) :=
  isClosed_le continuous_supNorm continuous_const

theorem cube_measurableSet (r : ℝ) : MeasurableSet (cube r) :=
  (cube_isClosed r).measurableSet

theorem supNorm_le_norm (x : E3) : supNorm x ≤ ‖x‖ := by
  unfold supNorm
  have hcoord : ∀ i : Fin 3, |x i| ≤ ‖x‖ := fun i => by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  exact max_le (hcoord 0) (max_le (hcoord 1) (hcoord 2))

theorem norm_le_sqrt_three_mul_supNorm (x : E3) : ‖x‖ ≤ Real.sqrt 3 * supNorm x := by
  have hnn : 0 ≤ supNorm x := by
    unfold supNorm
    exact le_trans (abs_nonneg (x 0)) (le_max_left _ _)
  have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt 3 * supNorm x) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      Fin.sum_univ_three]
    have h0 : |x 0| ≤ supNorm x := le_max_left _ _
    have h1 : |x 1| ≤ supNorm x := le_trans (le_max_left _ _) (le_max_right _ _)
    have h2 : |x 2| ≤ supNorm x := le_trans (le_max_right _ _) (le_max_right _ _)
    simp only [Real.norm_eq_abs]
    have s0 : |x 0| ^ 2 ≤ (supNorm x) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h0 2
    have s1 : |x 1| ^ 2 ≤ (supNorm x) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    have s2 : |x 2| ^ 2 ≤ (supNorm x) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hnn)).mp hsq

theorem cube_subset_closedBall (r : ℝ) (hr : 0 ≤ r) :
    cube r ⊆ Metric.closedBall (0 : E3) (Real.sqrt 3 * r) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_sqrt_three_mul_supNorm x).trans
    (mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg _))

theorem closedBall_subset_cube (r : ℝ) :
    Metric.closedBall (0 : E3) r ⊆ cube r := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  exact (supNorm_le_norm x).trans hx

theorem cube_isCompact (r : ℝ) : IsCompact (cube r) := by
  by_cases hr : 0 ≤ r
  · exact (isCompact_closedBall (0 : E3) (Real.sqrt 3 * r)).of_isClosed_subset
      (cube_isClosed r) (cube_subset_closedBall r hr)
  · push Not at hr
    have hempty : cube r = ∅ := by
      ext x
      simp only [cube, mem_setOf_eq, mem_empty_iff_false, iff_false, not_le]
      have hnn : 0 ≤ supNorm x := le_trans (abs_nonneg (x 0)) (le_max_left _ _)
      linarith
    rw [hempty]; exact isCompact_empty

theorem cube_volume {r : ℝ} (hr : 0 ≤ r) :
    volume (cube r) = ENNReal.ofReal ((2 * r) ^ 3) := by
  have hmp : MeasurePreserving (@WithLp.ofLp 2 (Fin 3 → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 3)
  let box : Set (Fin 3 → ℝ) := Set.univ.pi fun _ => Icc (-r) r
  have hpre : cube r = (@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹' box := by
    ext x
    simp only [cube, supNorm, mem_ofPred_eq, mem_preimage, box, mem_univ_pi, mem_Icc,
      max_le_iff, abs_le]
    constructor
    · rintro ⟨h0, h1, h2⟩ i
      fin_cases i <;> assumption
    · intro h
      exact ⟨h 0, h 1, h 2⟩
  rw [hpre, hmp.measure_preimage (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet]
  change Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)) (Set.univ.pi fun _ => Icc (-r) r) = _
  rw [Measure.pi_pi]
  simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by linarith)]

/-- Local integrability of `‖x‖^(-p)` on any ball `closedBall 0 R ⊆ E3` for `0 ≤ p < 3`. -/
theorem integrableOn_norm_rpow_closedBall {p R : ℝ} (hp0 : 0 ≤ p) (hp3 : p < 3) (hR : 0 < R) :
    IntegrableOn (fun x : E3 => ‖x‖ ^ (-p)) (Metric.closedBall (0 : E3) R) volume := by
  have hmeas : AEStronglyMeasurable (fun x : E3 => ‖x‖ ^ (-p))
      (volume.restrict (Metric.closedBall (0 : E3) R)) :=
    ((continuous_norm.measurable.pow_const (-p)).aestronglyMeasurable)
  refine ⟨hmeas, ?_⟩
  -- Decompose closedBall 0 R \ {0} into dyadic shells S_k = {R * 2^{-(k+1)} < ‖x‖ ≤ R * 2^{-k}}
  let shell (k : ℕ) : Set E3 :=
    {x : E3 | R * (2 : ℝ) ^ (-(k + 1 : ℤ)) < ‖x‖ ∧ ‖x‖ ≤ R * (2 : ℝ) ^ (-(k : ℤ))}
  have hcover : Metric.closedBall (0 : E3) R \ {(0 : E3)} ⊆ ⋃ k : ℕ, shell k := by
    intro x ⟨hxB, hx0⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hxB
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hratio : 1 ≤ R / ‖x‖ := (one_le_div hnx).mpr hxB
    let k : ℕ := Nat.floor (Real.log (R / ‖x‖) / Real.log 2)
    refine mem_iUnion.mpr ⟨k, ?_, ?_⟩
    · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlt : Real.log (R / ‖x‖) / Real.log 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      have h1 : Real.log (R / ‖x‖) < Real.log 2 * ((k : ℝ) + 1) := by
        have := mul_lt_mul_of_pos_left hlt hlog2
        rwa [mul_div_cancel₀ _ hlog2.ne'] at this
      have h2 := Real.exp_lt_exp.mpr h1
      rw [Real.exp_log (by positivity), ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
      have hpow : (2 : ℝ) ^ (-(k + 1 : ℤ)) = ((2 : ℝ) ^ ((k : ℝ) + 1))⁻¹ := by
        rw [zpow_neg, ← Real.rpow_intCast]; push_cast; rfl
      rw [hpow, ← div_eq_mul_inv, div_lt_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
      have := (div_lt_iff₀ hnx).mp h2
      linarith
    · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hle : (k : ℝ) ≤ Real.log (R / ‖x‖) / Real.log 2 :=
        Nat.floor_le (div_nonneg (Real.log_nonneg hratio) hlog2.le)
      have h1 : Real.log 2 * (k : ℝ) ≤ Real.log (R / ‖x‖) := by
        have := mul_le_mul_of_nonneg_left hle hlog2.le
        rwa [mul_div_cancel₀ _ hlog2.ne'] at this
      have h2 := Real.exp_le_exp.mpr h1
      rw [Real.exp_log (by positivity), ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
      have hpow : (2 : ℝ) ^ (-(k : ℤ)) = ((2 : ℝ) ^ (k : ℝ))⁻¹ := by
        rw [zpow_neg, ← Real.rpow_intCast]; rfl
      rw [hpow, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
      have := (le_div_iff₀ hnx).mp h2
      linarith
  have hzero_vol : volume ({(0 : E3)} : Set E3) = 0 := measure_singleton (0 : E3)
  have hsub_ae : Metric.closedBall (0 : E3) R =ᵐ[volume] Metric.closedBall (0 : E3) R \ {(0 : E3)} := by
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null (fun x hx => ?_) hzero_vol
      simp only [Set.mem_sdiff, mem_singleton_iff, not_and, not_not] at hx
      exact hx.2 hx.1
    · exact measure_mono_null (sdiff_subset_sdiff_left sdiff_subset |>.trans (by simp)) measure_empty
  have hfin : (∫⁻ x in Metric.closedBall (0 : E3) R, ‖‖x‖ ^ (-p)‖ₑ) < ⊤ := by
    rw [setLIntegral_congr hsub_ae]
    calc ∫⁻ x in Metric.closedBall (0 : E3) R \ {(0 : E3)}, ‖‖x‖ ^ (-p)‖ₑ
        ≤ ∫⁻ x in ⋃ k : ℕ, shell k, ‖‖x‖ ^ (-p)‖ₑ := lintegral_mono_set hcover
      _ ≤ ∑' k : ℕ, ∫⁻ x in shell k, ‖‖x‖ ^ (-p)‖ₑ := lintegral_iUnion_le _ _
      _ < ⊤ := by
        let q : ℝ := (2 : ℝ) ^ (p - 3)
        have hq0 : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
        have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
        let C₀ : ℝ := (4 / 3 : ℝ) * Real.pi * R ^ (3 - p) * (2 : ℝ) ^ p
        have hC₀ : 0 ≤ C₀ := by positivity
        have hterm : ∀ k : ℕ, ∫⁻ x in shell k, ‖‖x‖ ^ (-p)‖ₑ ≤ ENNReal.ofReal (C₀ * q ^ k) := by
          intro k
          have hbound : ∀ x ∈ shell k,
              ‖‖x‖ ^ (-p)‖ₑ ≤ ENNReal.ofReal ((R * (2 : ℝ) ^ (-(k + 1 : ℤ))) ^ (-p)) := by
            intro x hx
            rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]
            apply ENNReal.ofReal_le_ofReal
            have hrpos : 0 < R * (2 : ℝ) ^ (-(k + 1 : ℤ)) := by positivity
            rw [Real.rpow_neg (norm_nonneg _), Real.rpow_neg hrpos.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hrpos p)
              (Real.rpow_le_rpow hrpos.le hx.1.le hp0)
          have hshell_sub : shell k ⊆ Metric.closedBall (0 : E3) (R * (2 : ℝ) ^ (-(k : ℤ))) := by
            intro x hx; rw [Metric.mem_closedBall, dist_zero_right]; exact hx.2
          calc ∫⁻ x in shell k, ‖‖x‖ ^ (-p)‖ₑ
              ≤ ∫⁻ _ in shell k, ENNReal.ofReal ((R * (2 : ℝ) ^ (-(k + 1 : ℤ))) ^ (-p)) :=
                setLIntegral_mono_ae' (measurableSet_lt continuous_const.measurable continuous_norm.measurable |>.inter
                  (measurableSet_le continuous_norm.measurable continuous_const.measurable))
                  (Eventually.of_forall hbound)
            _ = ENNReal.ofReal ((R * (2 : ℝ) ^ (-(k + 1 : ℤ))) ^ (-p)) * volume (shell k) :=
                setLIntegral_const _ _
            _ ≤ ENNReal.ofReal ((R * (2 : ℝ) ^ (-(k + 1 : ℤ))) ^ (-p)) *
                  volume (Metric.closedBall (0 : E3) (R * (2 : ℝ) ^ (-(k : ℤ)))) := by
                gcongr
            _ = ENNReal.ofReal (C₀ * q ^ k) := by
                rw [EuclideanSpace.volume_closedBall_fin_three]
                have hrk_nn : 0 ≤ R * (2 : ℝ) ^ (-(k : ℤ)) := by positivity
                rw [← ENNReal.ofReal_pow hrk_nn, ← ENNReal.ofReal_mul (pow_nonneg hrk_nn 3),
                  ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
                congr 1
                have h2pos : (0 : ℝ) < 2 := by norm_num
                rw [Real.mul_rpow hR.le (by positivity), mul_pow]
                have hp1 : ((2 : ℝ) ^ (-(k + 1 : ℤ))) ^ (-p) = (2 : ℝ) ^ p * ((2 : ℝ) ^ p) ^ k := by
                  rw [← Real.rpow_intCast (2 : ℝ), ← Real.rpow_mul h2pos.le]
                  push_cast
                  rw [show (-((k : ℝ) + 1)) * -p = p + (k : ℝ) * p by ring,
                    Real.rpow_add h2pos, ← Real.rpow_natCast ((2 : ℝ) ^ p) k,
                    ← Real.rpow_mul h2pos.le, mul_comm p (k : ℝ)]
                have hp2 : ((2 : ℝ) ^ (-(k : ℤ))) ^ 3 = ((2 : ℝ) ^ (-3 : ℝ)) ^ k := by
                  rw [← Real.rpow_intCast (2 : ℝ), ← Real.rpow_natCast _ 3,
                    ← Real.rpow_mul h2pos.le, ← Real.rpow_natCast ((2 : ℝ) ^ (-3 : ℝ)) k,
                    ← Real.rpow_mul h2pos.le]
                  push_cast; congr 1; ring
                have hRpow : R ^ (-p) * R ^ 3 = R ^ (3 - p) := by
                  rw [← Real.rpow_natCast R 3, ← Real.rpow_add hR]; congr 1; ring
                have hqk : q ^ k = ((2 : ℝ) ^ p) ^ k * ((2 : ℝ) ^ (-3 : ℝ)) ^ k := by
                  rw [← mul_pow]; congr 1
                  dsimp [q]; rw [← Real.rpow_add h2pos, sub_eq_add_neg]
                rw [hp1, hp2, hqk]
                dsimp [C₀]
                calc R ^ (-p) * ((2 : ℝ) ^ p * ((2 : ℝ) ^ p) ^ k) *
                      (R ^ 3 * ((2 : ℝ) ^ (-3 : ℝ)) ^ k * (Real.pi * 4 / 3))
                    = (4 / 3 * Real.pi * (R ^ (-p) * R ^ 3) * (2 : ℝ) ^ p) *
                      (((2 : ℝ) ^ p) ^ k * ((2 : ℝ) ^ (-3 : ℝ)) ^ k) := by ring
                  _ = (4 / 3 * Real.pi * R ^ (3 - p) * (2 : ℝ) ^ p) *
                      (((2 : ℝ) ^ p) ^ k * ((2 : ℝ) ^ (-3 : ℝ)) ^ k) := by rw [hRpow]
        calc ∑' k : ℕ, ∫⁻ x in shell k, ‖‖x‖ ^ (-p)‖ₑ
            ≤ ∑' k : ℕ, ENNReal.ofReal (C₀ * q ^ k) := tsum_le_tsum hterm
          _ = ENNReal.ofReal (∑' k : ℕ, C₀ * q ^ k) :=
              (ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg hC₀ (pow_nonneg hq0 k))
                ((summable_geometric_of_lt_one hq0 hq1).mul_left C₀)).symm
          _ < ⊤ := ENNReal.ofReal_lt_top
  exact hfin

/-- Every compactly supported `f : RealTest` splits as `f = g₁ - g₂` with compactly supported
nonnegative `g₁, g₂ : RealTest`. -/
theorem exists_smooth_nonneg_split (f : RealTest) (hf : HasCompactSupport (f : E3 → ℝ)) :
    ∃ g₁ g₂ : RealTest,
      HasCompactSupport (g₁ : E3 → ℝ) ∧ HasCompactSupport (g₂ : E3 → ℝ) ∧
      (∀ x : E3, 0 ≤ g₁ x) ∧ (∀ x : E3, 0 ≤ g₂ x) ∧
      f = g₁ - g₂ := by
  obtain ⟨R, hR⟩ := hf.isCompact.isBounded.subset_closedBall (0 : E3)
  let R₁ : ℝ := max R 1
  have hR₁ : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  let b : ContDiffBump (0 : E3) :=
    { rIn := R₁
      rOut := R₁ + 1
      rIn_pos := hR₁
      rIn_lt_rOut := by linarith }
  let ψ : RealTest := ofSmoothCompact b.contDiff b.hasCompactSupport
  have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : E3, |f x| ≤ M := by
    obtain ⟨M, hM⟩ := hf.exists_bound_of_continuous f.continuous
    exact ⟨max M 0, le_max_right _ _, fun x => (hM x).trans (le_max_left _ _)⟩
  obtain ⟨M, hM0, hMb⟩ := hbdd
  refine ⟨f + M • ψ, M • ψ, ?_, ?_, ?_, ?_, by abel⟩
  · exact hf.add (b.hasCompactSupport.mul_left)
  · exact b.hasCompactSupport.mul_left
  · intro x
    change 0 ≤ f x + M * (b : E3 → ℝ) x
    by_cases hx : x ∈ tsupport (f : E3 → ℝ)
    · have hxB : x ∈ Metric.closedBall (0 : E3) R₁ :=
        Metric.closedBall_subset_closedBall (le_max_left R 1) (hR hx)
      have hb1 : (b : E3 → ℝ) x = 1 := b.one_of_mem_closedBall hxB
      rw [hb1, mul_one]
      linarith [(abs_le.mp (hMb x)).1]
    · have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [hfx, zero_add]
      exact mul_nonneg hM0 (b.nonneg' x)
  · intro x
    change 0 ≤ M * (b : E3 → ℝ) x
    exact mul_nonneg hM0 (b.nonneg' x)

/-- Uniform `L²` integrability transfer: if real-valued random variables `X_n` (under
probability measures `μ_n`) satisfy `∫ Φ(X_n) ∂μ_n → ∫ Φ(X) ∂μ` for every bounded continuous
`Φ : ℝ → ℝ` and `sup_n ∫ (X_n)^2 ∂μ_n ≤ C`, then `Integrable X μ`, `∫ X^2 ∂μ ≤ C`, and
`∫ X_n ∂μ_n → ∫ X ∂μ`. -/
theorem tendsto_integral_of_uniform_L2
    {Ω : Type*} [MeasurableSpace Ω]
    {μ_n : ℕ → Measure Ω} {μ : Measure Ω}
    [∀ n, IsProbabilityMeasure (μ_n n)] [IsProbabilityMeasure μ]
    {X_n : ℕ → Ω → ℝ} {X : Ω → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hmeas_n : ∀ n, Measurable (X_n n)) (hmeas : Measurable X)
    (hL2_int : ∀ n, Integrable (fun ω => (X_n n ω) ^ 2) (μ_n n))
    (hL2_bdd : ∀ n, ∫ ω, (X_n n ω) ^ 2 ∂(μ_n n) ≤ C)
    (hweak : ∀ Φ : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun n => ∫ ω, Φ (X_n n ω) ∂(μ_n n)) atTop (𝓝 (∫ ω, Φ (X ω) ∂μ))) :
    Integrable X μ ∧
    Integrable (fun ω => (X ω) ^ 2) μ ∧
    ∫ ω, (X ω) ^ 2 ∂μ ≤ C ∧
    Tendsto (fun n => ∫ ω, X_n n ω ∂(μ_n n)) atTop (𝓝 (∫ ω, X ω ∂μ)) := by
  -- Helper: bounded continuous truncation T_M(t) = max (-M) (min M t)
  let trunc (M : ℝ) (hM : 0 ≤ M) : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun t => max (-M) (min M t), by fun_prop⟩ (2 * M) (fun t y => by
        rw [Real.dist_eq, abs_le]
        dsimp only [ContinuousMap.coe_mk]
        have ht1 : -M ≤ max (-M) (min M t) := le_max_left _ _
        have ht2 : max (-M) (min M t) ≤ M := max_le (by linarith) (min_le_left _ _)
        have hy1 : -M ≤ max (-M) (min M y) := le_max_left _ _
        have hy2 : max (-M) (min M y) ≤ M := max_le (by linarith) (min_le_left _ _)
        constructor <;> linarith)
  -- Helper: bounded continuous squared truncation S_M(t) = min M (t^2)
  let sqTrunc (M : ℝ) (hM : 0 ≤ M) : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun t => min M (t ^ 2), by fun_prop⟩ M (fun t y => by
        rw [Real.dist_eq, abs_le]
        dsimp only [ContinuousMap.coe_mk]
        have ht1 : 0 ≤ min M (t ^ 2) := le_min hM (sq_nonneg t)
        have ht2 : min M (t ^ 2) ≤ M := min_le_left _ _
        have hy1 : 0 ≤ min M (y ^ 2) := le_min hM (sq_nonneg y)
        have hy2 : min M (y ^ 2) ≤ M := min_le_left _ _
        constructor <;> linarith)
  have bcf_int : ∀ (Φ : BoundedContinuousFunction ℝ ℝ) {ν : Measure Ω} [IsProbabilityMeasure ν]
      {Y : Ω → ℝ}, Measurable Y → Integrable (fun ω => Φ (Y ω)) ν := fun Φ _ _ Y hY =>
    (integrable_const ‖Φ‖).mono' (Φ.continuous.measurable.comp hY).aestronglyMeasurable
      (Eventually.of_forall fun ω => Φ.norm_coe_le_norm (Y ω))
  -- Step 1: ∫ min M (X^2) ∂μ ≤ C for every M ≥ 0
  have hsq_trunc_le : ∀ (M : ℝ) (hM : 0 ≤ M), ∫ ω, min M ((X ω) ^ 2) ∂μ ≤ C := by
    intro M hM
    have hlim := hweak (sqTrunc M hM)
    have hle : ∀ n, ∫ ω, sqTrunc M hM (X_n n ω) ∂(μ_n n) ≤ C := fun n => by
      have h1 : ∫ ω, min M ((X_n n ω) ^ 2) ∂(μ_n n) ≤ ∫ ω, (X_n n ω) ^ 2 ∂(μ_n n) :=
        integral_mono (bcf_int (sqTrunc M hM) (hmeas_n n)) (hL2_int n)
          (fun ω => min_le_right _ _)
      exact h1.trans (hL2_bdd n)
    exact le_of_tendsto hlim (Eventually.of_forall hle)
  -- Step 2: By monotone convergence, ∫⁻ (X ω)^2 ≤ ofReal C < ⊤, hence X^2 is integrable & ≤ C
  have hX2_int : Integrable (fun ω => (X ω) ^ 2) μ := by
    refine ⟨(hmeas.pow_const 2).aestronglyMeasurable, ?_⟩
    have hmono : Monotone (fun k : ℕ => fun ω => ENNReal.ofReal (min (k : ℝ) ((X ω) ^ 2))) :=
      fun i j hij ω => ENNReal.ofReal_le_ofReal (min_le_min_right _ (Nat.cast_le.mpr hij))
    have hsup : (fun ω => ‖(X ω) ^ 2‖ₑ) = fun ω => ⨆ k : ℕ, ENNReal.ofReal (min (k : ℝ) ((X ω) ^ 2)) := by
      funext ω
      rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
      refine le_antisymm ?_ (iSup_le fun k => ENNReal.ofReal_le_ofReal (min_le_right _ _))
      obtain ⟨k, hk⟩ := exists_nat_ge ((X ω) ^ 2)
      exact le_iSup_of_le k (ENNReal.ofReal_le_ofReal (by rw [min_eq_right hk]))
    unfold HasFiniteIntegral
    rw [hsup, lintegral_iSup (f := fun k ω => ENNReal.ofReal (min (k : ℝ) ((X ω) ^ 2)))
      (fun k => ENNReal.measurable_ofReal.comp (measurable_const.min (hmeas.pow_const 2))) hmono]
    refine lt_of_le_of_lt (iSup_le fun k => ?_) (ENNReal.ofReal_lt_top (r := C))
    have hint_k : Integrable (fun ω => min (k : ℝ) ((X ω) ^ 2)) μ :=
      bcf_int (sqTrunc (k : ℝ) (Nat.cast_nonneg k)) hmeas
    rw [← ofReal_integral_eq_lintegral_ofReal hint_k
      (Eventually.of_forall fun ω => le_min (Nat.cast_nonneg k) (sq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (hsq_trunc_le (k : ℝ) (Nat.cast_nonneg k))
  have hX2_le : ∫ ω, (X ω) ^ 2 ∂μ ≤ C := by
    have hlim : Tendsto (fun k : ℕ => ∫ ω, min (k : ℝ) ((X ω) ^ 2) ∂μ) atTop
        (𝓝 (∫ ω, (X ω) ^ 2 ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun ω => (X ω) ^ 2)
        (fun k => (measurable_const.min (hmeas.pow_const 2)).aestronglyMeasurable)
        hX2_int
        (fun k => Eventually.of_forall fun ω => by
          rw [Real.norm_of_nonneg (le_min (Nat.cast_nonneg k) (sq_nonneg _))]
          exact min_le_right _ _)
        (Eventually.of_forall fun ω => ?_)
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil ((X ω) ^ 2)) fun k hk => ?_
      exact min_eq_right (le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hk))
    exact le_of_tendsto hlim (Eventually.of_forall fun k => hsq_trunc_le (k : ℝ) (Nat.cast_nonneg k))
  -- Step 3: X is integrable (|X| ≤ 1 + X^2)
  have hX_int : Integrable X μ := by
    refine ((integrable_const (1 : ℝ)).add hX2_int).mono' hmeas.aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    change |X ω| ≤ 1 + (X ω) ^ 2
    have : 0 ≤ (|X ω| - 1) ^ 2 := sq_nonneg _
    nlinarith [sq_abs (X ω)]
  have hXn_int : ∀ n, Integrable (X_n n) (μ_n n) := fun n => by
    refine ((integrable_const (1 : ℝ)).add (hL2_int n)).mono' (hmeas_n n).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    change |X_n n ω| ≤ 1 + (X_n n ω) ^ 2
    have : 0 ≤ (|X_n n ω| - 1) ^ 2 := sq_nonneg _
    nlinarith [sq_abs (X_n n ω)]
  -- Step 4: Tail bound |t - trunc M t| ≤ t^2 / M for M > 0
  have htail : ∀ (M : ℝ) (hM : 0 < M), ∀ t : ℝ, |t - trunc M hM.le t| ≤ t ^ 2 / M := by
    intro M hM t
    change |t - max (-M) (min M t)| ≤ t ^ 2 / M
    by_cases h1 : |t| ≤ M
    · obtain ⟨hl, hr⟩ := abs_le.mp h1
      rw [min_eq_right hr, max_eq_right hl, sub_self, abs_zero]
      positivity
    · push Not at h1
      have hdiff : |t - max (-M) (min M t)| ≤ |t| := by
        rcases le_total 0 t with ht | ht
        · have hM_lt : M < t := by rwa [abs_of_nonneg ht] at h1
          rw [min_eq_left hM_lt.le, max_eq_right (by linarith), abs_of_nonneg (by linarith),
            abs_of_nonneg ht]
          linarith
        · have ht_lt : t < -M := by rw [abs_of_nonpos ht] at h1; linarith
          rw [min_eq_right (by linarith), max_eq_left ht_lt.le, sub_neg_eq_add,
            abs_of_nonpos (by linarith), abs_of_nonpos ht]
          linarith
      have hsq : |t| ≤ t ^ 2 / M := by
        rw [le_div_iff₀ hM]
        have : |t| ^ 2 = t ^ 2 := sq_abs t
        nlinarith
      exact hdiff.trans hsq
  refine ⟨hX_int, hX2_int, hX2_le, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := max 1 (3 * (C + 1) / ε)
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have htail_bound : C / M < ε / 3 := by
    have hMge : 3 * (C + 1) / ε ≤ M := le_max_right _ _
    rw [div_lt_iff₀ hM]
    have h1 : (ε / 3) * (3 * (C + 1) / ε) = C + 1 := by field_simp
    have h2 : (ε / 3) * (3 * (C + 1) / ε) ≤ (ε / 3) * M :=
      mul_le_mul_of_nonneg_left hMge (by positivity)
    linarith
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hweak (trunc M hM.le)) (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hmid := hN n hn
  rw [Real.dist_eq] at hmid ⊢
  have herr_n : |∫ ω, X_n n ω ∂(μ_n n) - ∫ ω, trunc M hM.le (X_n n ω) ∂(μ_n n)| ≤ C / M := by
    rw [← integral_sub (hXn_int n) (bcf_int (trunc M hM.le) (hmeas_n n))]
    calc |∫ ω, (X_n n ω - trunc M hM.le (X_n n ω)) ∂(μ_n n)|
        ≤ ∫ ω, |X_n n ω - trunc M hM.le (X_n n ω)| ∂(μ_n n) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ ω, (X_n n ω) ^ 2 / M ∂(μ_n n) :=
          integral_mono (((hXn_int n).sub (bcf_int (trunc M hM.le) (hmeas_n n))).abs)
            ((hL2_int n).div_const M) (fun ω => htail M hM (X_n n ω))
      _ = (∫ ω, (X_n n ω) ^ 2 ∂(μ_n n)) / M := integral_div M _
      _ ≤ C / M := div_le_div_of_nonneg_right (hL2_bdd n) hM.le
  have herr_lim : |∫ ω, X ω ∂μ - ∫ ω, trunc M hM.le (X ω) ∂μ| ≤ C / M := by
    rw [← integral_sub hX_int (bcf_int (trunc M hM.le) hmeas)]
    calc |∫ ω, (X ω - trunc M hM.le (X ω)) ∂μ|
        ≤ ∫ ω, |X ω - trunc M hM.le (X ω)| ∂μ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ ω, (X ω) ^ 2 / M ∂μ :=
          integral_mono ((hX_int.sub (bcf_int (trunc M hM.le) hmeas)).abs)
            (hX2_int.div_const M) (fun ω => htail M hM (X ω))
      _ = (∫ ω, (X ω) ^ 2 ∂μ) / M := integral_div M _
      _ ≤ C / M := div_le_div_of_nonneg_right hX2_le hM.le
  have htri : |∫ ω, X_n n ω ∂(μ_n n) - ∫ ω, X ω ∂μ| ≤
      |∫ ω, X_n n ω ∂(μ_n n) - ∫ ω, trunc M hM.le (X_n n ω) ∂(μ_n n)| +
      |∫ ω, trunc M hM.le (X_n n ω) ∂(μ_n n) - ∫ ω, trunc M hM.le (X ω) ∂μ| +
      |∫ ω, X ω ∂μ - ∫ ω, trunc M hM.le (X ω) ∂μ| := by
    have h1 := abs_sub_le (∫ ω, X_n n ω ∂(μ_n n)) (∫ ω, trunc M hM.le (X_n n ω) ∂(μ_n n)) (∫ ω, X ω ∂μ)
    have h2 := abs_sub_le (∫ ω, trunc M hM.le (X_n n ω) ∂(μ_n n)) (∫ ω, trunc M hM.le (X ω) ∂μ) (∫ ω, X ω ∂μ)
    rw [abs_sub_comm (∫ ω, trunc M hM.le (X ω) ∂μ) (∫ ω, X ω ∂μ)] at h2
    linarith
  linarith

/-- Cantor diagonal subsequence extraction for a countable family of bounded real sequences. -/
theorem exists_subseq_forall_tendsto_of_bdd
    {a : ℕ → ℕ → ℝ} {B : ℕ → ℝ} (hB : ∀ k, 0 ≤ B k)
    (hbdd : ∀ k n, |a k n| ≤ B k) :
    ∃ (φ : ℕ → ℕ) (L : ℕ → ℝ), StrictMono φ ∧
      ∀ k, Tendsto (fun n => a k (φ n)) atTop (𝓝 (L k)) := by
  -- Step-by-step nested subsequence extraction via Bolzano-Weierstrass on Icc (-B k) (B k)
  have hstep : ∀ (k : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ (σ : ℕ → ℕ) (l : ℝ), StrictMono σ ∧
        Tendsto (fun n => a k (ψ (σ n))) atTop (𝓝 l) := by
    intro k ψ _
    have hcomp : IsCompact (Icc (-B k) (B k)) := isCompact_Icc
    have hmem : ∀ n, a k (ψ n) ∈ Icc (-B k) (B k) := fun n => abs_le.mp (hbdd k (ψ n))
    obtain ⟨l, _, σ, hσ, hlim⟩ := hcomp.tendsto_subseq hmem
    exact ⟨σ, l, hσ, hlim⟩
  -- Build nested sequences ψ_k recursively via Nat.rec so build (k+1) unfolds definitionally
  let stepFn : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} → {ψ : ℕ → ℕ // StrictMono ψ} :=
    fun k prev =>
      let σ := Classical.choose (hstep k prev.1 prev.2)
      have hσ : StrictMono σ := (Classical.choose_spec (Classical.choose_spec (hstep k prev.1 prev.2))).1
      ⟨prev.1 ∘ σ, prev.2.comp hσ⟩
  let build : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} :=
    fun k => Nat.rec ⟨id, strictMono_id⟩ stepFn k
  have hbuild_succ : ∀ k, (build (k + 1)).1 =
      (build k).1 ∘ Classical.choose (hstep k (build k).1 (build k).2) := fun _ => rfl
  have hbuild_tend : ∀ k : ℕ, ∃ l : ℝ, Tendsto (fun n => a k ((build (k + 1)).1 n)) atTop (𝓝 l) := by
    intro k
    rw [hbuild_succ k]
    exact ⟨Classical.choose (Classical.choose_spec (hstep k (build k).1 (build k).2)),
      (Classical.choose_spec (Classical.choose_spec (hstep k (build k).1 (build k).2))).2⟩
  -- Each build (k + m) is a subsequence of build k
  have hsub : ∀ k m : ℕ, ∃ τ : ℕ → ℕ, StrictMono τ ∧ (build (k + m)).1 = (build k).1 ∘ τ := by
    intro k m
    induction m with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ m ih =>
      obtain ⟨τ, hτ, hEq⟩ := ih
      let σ := Classical.choose (hstep (k + m) (build (k + m)).1 (build (k + m)).2)
      have hσ : StrictMono σ :=
        (Classical.choose_spec (Classical.choose_spec (hstep (k + m) (build (k + m)).1 (build (k + m)).2))).1
      refine ⟨τ ∘ σ, hτ.comp hσ, ?_⟩
      change (build (k + m + 1)).1 = (build k).1 ∘ (τ ∘ σ)
      rw [hbuild_succ (k + m)]
      funext n
      exact congrFun hEq (σ n)
  -- Diagonal φ n := (build n).1 n
  let φ : ℕ → ℕ := fun n => (build n).1 n
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    change (build n).1 n < (build (n + 1)).1 (n + 1)
    rw [hbuild_succ n]
    let σ := Classical.choose (hstep n (build n).1 (build n).2)
    have hσ : StrictMono σ :=
      (Classical.choose_spec (Classical.choose_spec (hstep n (build n).1 (build n).2))).1
    have hge : n + 1 ≤ σ (n + 1) := hσ.id_le (n + 1)
    exact (build n).2 (lt_of_lt_of_le (Nat.lt_succ_self n) hge)
  choose L hL using hbuild_tend
  refine ⟨φ, L, hφ_mono, fun k => ?_⟩
  -- For n ≥ k + 1, φ n = (build (k + 1)).1 (τ_n n) with τ_n n ≥ n
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hL k) ε hε
  refine ⟨max N (k + 1), fun n hn => ?_⟩
  have hge_k1 : k + 1 ≤ n := le_trans (le_max_right _ _) hn
  have hge_N : N ≤ n := le_trans (le_max_left _ _) hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hge_k1
  obtain ⟨τ, hτ, hEq⟩ := hsub (k + 1) m
  have hφ_eq : φ (k + 1 + m) = (build (k + 1)).1 (τ (k + 1 + m)) := by
    change (build (k + 1 + m)).1 (k + 1 + m) = _
    rw [hEq]; rfl
  rw [hφ_eq]
  exact hN (τ (k + 1 + m)) (le_trans hge_N (hτ.id_le _))

/-- Weak sequential compactness and weak lower semicontinuity in any separable real Hilbert space
(proved directly via Cantor diagonalization + Riesz representation theorem). -/
theorem hilbert_weak_subseq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {u : ℕ → H} {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ n, ‖u n‖ ≤ M) :
    ∃ (v : H) (φ : ℕ → ℕ), StrictMono φ ∧
      ‖v‖ ≤ M ∧
      (∀ x : H, Tendsto (fun n => inner ℝ (u (φ n)) x) atTop (𝓝 (inner ℝ v x))) := by
  by_cases hne : Nonempty H
  · obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq H
    have hcs : ∀ k n, |inner ℝ (u n) (d k)| ≤ M * ‖d k‖ := fun k n =>
      (abs_real_inner_le_norm (u n) (d k)).trans (mul_le_mul_of_nonneg_right (hbdd n) (norm_nonneg _))
    obtain ⟨φ, L, hφ, hL⟩ := exists_subseq_forall_tendsto_of_bdd (a := fun k n => inner ℝ (u n) (d k))
      (fun k => mul_nonneg hM (norm_nonneg _)) hcs
    -- By equicontinuity, fun n => ⟪u (φ n), x⟫ is Cauchy for every x : H
    have hcauchy : ∀ x : H, CauchySeq (fun n => inner ℝ (u (φ n)) x) := by
      intro x
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hδ : 0 < ε / (3 * (M + 1)) := by positivity
      obtain ⟨y, hy_range, hy_dist⟩ := Metric.mem_closure_iff.mp (hd x) (ε / (3 * (M + 1))) hδ
      obtain ⟨k, rfl⟩ := hy_range
      have hk := hy_dist
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hL k).cauchySeq (ε / 3) (by positivity)
      refine ⟨N, fun m hm n hn => ?_⟩
      have h1 : |inner ℝ (u (φ m)) x - inner ℝ (u (φ m)) (d k)| ≤ M * ‖x - d k‖ := by
        rw [← inner_sub_right]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hbdd _) (norm_nonneg _))
      have h2 : |inner ℝ (u (φ n)) x - inner ℝ (u (φ n)) (d k)| ≤ M * ‖x - d k‖ := by
        rw [← inner_sub_right]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hbdd _) (norm_nonneg _))
      have hdist : ‖x - d k‖ < ε / (3 * (M + 1)) := by rwa [← dist_eq_norm]
      have hMdist : M * ‖x - d k‖ < ε / 3 := by
        have hlt : M * ‖x - d k‖ ≤ M * (ε / (3 * (M + 1))) :=
          mul_le_mul_of_nonneg_left hdist.le hM
        have hlt2 : M * (ε / (3 * (M + 1))) < ε / 3 := by
          have : M * (ε / (3 * (M + 1))) = (M / (M + 1)) * (ε / 3) := by field_simp
          rw [this]
          have hfrac : M / (M + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
          nlinarith
        exact lt_of_le_of_lt hlt hlt2
      have hmid : |inner ℝ (u (φ m)) (d k) - inner ℝ (u (φ n)) (d k)| < ε / 3 := by
        simpa [Real.dist_eq] using hN m hm n hn
      rw [Real.dist_eq]
      have htri1 := abs_sub_le (inner ℝ (u (φ m)) x) (inner ℝ (u (φ m)) (d k)) (inner ℝ (u (φ n)) x)
      have htri2 := abs_sub_le (inner ℝ (u (φ m)) (d k)) (inner ℝ (u (φ n)) (d k)) (inner ℝ (u (φ n)) x)
      rw [abs_sub_comm (inner ℝ (u (φ n)) (d k)) (inner ℝ (u (φ n)) x)] at htri2
      linarith
    have hex_lim : ∀ x : H, ∃ l : ℝ, Tendsto (fun n => inner ℝ (u (φ n)) x) atTop (𝓝 l) :=
      fun x => cauchySeq_tendsto_of_complete (hcauchy x)
    choose Λ_fun hΛ using hex_lim
    have hΛ_add : ∀ x y : H, Λ_fun (x + y) = Λ_fun x + Λ_fun y := fun x y => by
      have h1 : Tendsto (fun n => inner ℝ (u (φ n)) (x + y)) atTop (𝓝 (Λ_fun x + Λ_fun y)) := by
        simpa [inner_add_right] using (hΛ x).add (hΛ y)
      exact tendsto_nhds_unique (hΛ (x + y)) h1
    have hΛ_smul : ∀ (c : ℝ) (x : H), Λ_fun (c • x) = c * Λ_fun x := fun c x => by
      have h1 : Tendsto (fun n => inner ℝ (u (φ n)) (c • x)) atTop (𝓝 (c * Λ_fun x)) := by
        simpa [inner_smul_right] using (hΛ x).const_mul c
      exact tendsto_nhds_unique (hΛ (c • x)) h1
    have hΛ_bdd : ∀ x : H, ‖Λ_fun x‖ ≤ M * ‖x‖ := fun x => by
      rw [Real.norm_eq_abs]
      refine le_of_tendsto (hΛ x).abs (Eventually.of_forall fun n => ?_)
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hbdd _) (norm_nonneg _))
    let Λ : H →L[ℝ] ℝ := LinearMap.mkContinuous
      { toFun := Λ_fun
        map_add' := hΛ_add
        map_smul' := hΛ_smul } M hΛ_bdd
    let v : H := (InnerProductSpace.toDual ℝ H).symm Λ
    have hv_inner : ∀ x : H, inner ℝ v x = Λ_fun x := fun x => by
      simp [v, Λ]
    have hv_norm : ‖v‖ ≤ M := by
      have h1 : ‖v‖ = ‖Λ‖ := (InnerProductSpace.toDual ℝ H).symm.norm_map Λ
      rw [h1]
      exact LinearMap.mkContinuous_norm_le _ hM hΛ_bdd
    refine ⟨v, φ, hφ, hv_norm, fun x => ?_⟩
    rw [hv_inner x]
    exact hΛ x
  · exact ⟨0, id, strictMono_id, by simpa using hM, fun x => (hne ⟨x⟩).elim⟩

/-- Exterior integrability of `‖x‖^(-p)` on `(closedBall 0 R)ᶜ ⊆ E3` for `p > 3` and `R > 0`. -/
theorem integrableOn_norm_rpow_compl_closedBall {p R : ℝ} (hp3 : 3 < p) (hR : 0 < R) :
    IntegrableOn (fun x : E3 => ‖x‖ ^ (-p)) (Metric.closedBall (0 : E3) R)ᶜ volume := by
  have hmeas : AEStronglyMeasurable (fun x : E3 => ‖x‖ ^ (-p))
      (volume.restrict (Metric.closedBall (0 : E3) R)ᶜ) :=
    (continuous_norm.measurable.pow_const (-p)).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  let shell (k : ℕ) : Set E3 :=
    {x : E3 | R * (2 : ℝ) ^ k < ‖x‖ ∧ ‖x‖ ≤ R * (2 : ℝ) ^ (k + 1)}
  have hcover : (Metric.closedBall (0 : E3) R)ᶜ ⊆ ⋃ k : ℕ, shell k := by
    intro x hx
    rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
    have hratio : 1 < ‖x‖ / R := (one_lt_div hR).mpr hx
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let k : ℕ := Nat.floor (Real.log (‖x‖ / R) / Real.log 2)
    have hle : (k : ℝ) ≤ Real.log (‖x‖ / R) / Real.log 2 :=
      Nat.floor_le (div_nonneg (Real.log_nonneg hratio.le) hlog2.le)
    have hlt : Real.log (‖x‖ / R) / Real.log 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    -- Handle exact power of 2 cleanly: use k if 2^k < ‖x‖/R else k - 1 (or strict inequality on right)
    -- Wait: if R * 2^k = ‖x‖ then k ≥ 1 (since R < ‖x‖) and x ∈ shell (k - 1)!
    have h2k_le : (2 : ℝ) ^ k ≤ ‖x‖ / R := by
      have h1 : Real.log 2 * (k : ℝ) ≤ Real.log (‖x‖ / R) := by
        have := mul_le_mul_of_nonneg_left hle hlog2.le
        rwa [mul_div_cancel₀ _ hlog2.ne'] at this
      have h2 := Real.exp_le_exp.mpr h1
      rwa [Real.exp_log (by positivity), ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        Real.rpow_natCast] at h2
    have hlt_2k1 : ‖x‖ / R < (2 : ℝ) ^ (k + 1) := by
      have h1 : Real.log (‖x‖ / R) < Real.log 2 * ((k : ℝ) + 1) := by
        have := mul_lt_mul_of_pos_left hlt hlog2
        rwa [mul_div_cancel₀ _ hlog2.ne'] at this
      have h2 := Real.exp_lt_exp.mpr h1
      rw [Real.exp_log (by positivity), ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
      have hcast : ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      rwa [hcast, Real.rpow_natCast] at h2
    by_cases heq : R * (2 : ℝ) ^ k < ‖x‖
    · refine mem_iUnion.mpr ⟨k, heq, ?_⟩
      exact ((div_lt_iff₀ hR).mp hlt_2k1).le.trans_eq (mul_comm _ _)
    · have heq' : ‖x‖ = R * (2 : ℝ) ^ k :=
        le_antisymm (not_lt.mp heq) (by have := (le_div_iff₀ hR).mp h2k_le; linarith)
      have hk_pos : 0 < k := by
        by_contra hk0
        have hk0' : k = 0 := Nat.eq_zero_of_not_pos hk0
        rw [hk0', pow_zero, mul_one] at heq'
        linarith
      refine mem_iUnion.mpr ⟨k - 1, ?_, ?_⟩
      · rw [heq']
        have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk_pos
        have hpow : (2 : ℝ) ^ (k - 1) < (2 : ℝ) ^ k := by
          have : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by
            conv_lhs => rw [← hk1, pow_succ]
          linarith [pow_pos (by norm_num : (0 : ℝ) < 2) (k - 1)]
        nlinarith
      · rw [heq', Nat.sub_add_cancel hk_pos]
  show (∫⁻ x in (Metric.closedBall (0 : E3) R)ᶜ, ‖‖x‖ ^ (-p)‖ₑ) < ⊤
  calc ∫⁻ x in (Metric.closedBall (0 : E3) R)ᶜ, ‖‖x‖ ^ (-p)‖ₑ
      ≤ ∫⁻ x in ⋃ k : ℕ, shell k, ‖‖x‖ ^ (-p)‖ₑ := lintegral_mono_set hcover
    _ ≤ ∑' k : ℕ, ∫⁻ x in shell k, ‖‖x‖ ^ (-p)‖ₑ := lintegral_iUnion_le _ _
    _ < ⊤ := by
      let q : ℝ := (2 : ℝ) ^ (3 - p)
      have hq0 : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
      have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      let C₀ : ℝ := (4 / 3 : ℝ) * Real.pi * 8 * R ^ (3 - p)
      have hC₀ : 0 ≤ C₀ := by positivity
      have hterm : ∀ k : ℕ, ∫⁻ x in shell k, ‖‖x‖ ^ (-p)‖ₑ ≤ ENNReal.ofReal (C₀ * q ^ k) := by
        intro k
        have hbound : ∀ x ∈ shell k,
            ‖‖x‖ ^ (-p)‖ₑ ≤ ENNReal.ofReal ((R * (2 : ℝ) ^ k) ^ (-p)) := by
          intro x hx
          rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]
          apply ENNReal.ofReal_le_ofReal
          have hrpos : 0 < R * (2 : ℝ) ^ k := by positivity
          rw [Real.rpow_neg (norm_nonneg _), Real.rpow_neg hrpos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hrpos p)
            (Real.rpow_le_rpow hrpos.le hx.1.le (by linarith))
        have hshell_sub : shell k ⊆ Metric.closedBall (0 : E3) (R * (2 : ℝ) ^ (k + 1)) := by
          intro x hx; rw [Metric.mem_closedBall, dist_zero_right]; exact hx.2
        calc ∫⁻ x in shell k, ‖‖x‖ ^ (-p)‖ₑ
            ≤ ∫⁻ _ in shell k, ENNReal.ofReal ((R * (2 : ℝ) ^ k) ^ (-p)) :=
              setLIntegral_mono_ae' (measurableSet_lt continuous_const.measurable continuous_norm.measurable |>.inter
                (measurableSet_le continuous_norm.measurable continuous_const.measurable))
                (Eventually.of_forall hbound)
          _ = ENNReal.ofReal ((R * (2 : ℝ) ^ k) ^ (-p)) * volume (shell k) :=
              setLIntegral_const _ _
          _ ≤ ENNReal.ofReal ((R * (2 : ℝ) ^ k) ^ (-p)) *
                volume (Metric.closedBall (0 : E3) (R * (2 : ℝ) ^ (k + 1))) := by gcongr
          _ = ENNReal.ofReal (C₀ * q ^ k) := by
              rw [EuclideanSpace.volume_closedBall_fin_three]
              have hrk_nn : 0 ≤ R * (2 : ℝ) ^ (k + 1) := by positivity
              rw [← ENNReal.ofReal_pow hrk_nn, ← ENNReal.ofReal_mul (pow_nonneg hrk_nn 3),
                ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
              congr 1
              have h2pos : (0 : ℝ) < 2 := by norm_num
              rw [Real.mul_rpow hR.le (by positivity), mul_pow]
              have hp1 : ((2 : ℝ) ^ k) ^ (-p) = ((2 : ℝ) ^ (-p)) ^ k := by
                rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul h2pos.le,
                  ← Real.rpow_natCast ((2 : ℝ) ^ (-p)) k, ← Real.rpow_mul h2pos.le,
                  mul_comm (k : ℝ)]
              have hp2 : ((2 : ℝ) ^ (k + 1)) ^ 3 = 8 * ((2 : ℝ) ^ (3 : ℝ)) ^ k := by
                rw [Real.rpow_ofNat]
                have h1 : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k * 2 := pow_succ 2 k
                have h2 : ((2 : ℝ) ^ k) ^ 3 = ((2 : ℝ) ^ 3) ^ k := by
                  rw [← pow_mul, ← pow_mul, mul_comm]
                rw [h1]; linear_combination 8 * h2
              have hRpow : R ^ (-p) * R ^ 3 = R ^ (3 - p) := by
                rw [← Real.rpow_natCast R 3, ← Real.rpow_add hR]; congr 1; ring
              have hqk : q ^ k = ((2 : ℝ) ^ (-p)) ^ k * ((2 : ℝ) ^ (3 : ℝ)) ^ k := by
                rw [← mul_pow]; congr 1
                dsimp [q]; rw [← Real.rpow_add h2pos]; congr 1; ring
              rw [hp1, hp2, hqk]
              dsimp [C₀]
              calc R ^ (-p) * ((2 : ℝ) ^ (-p)) ^ k *
                    (R ^ 3 * (8 * ((2 : ℝ) ^ (3 : ℝ)) ^ k) * (Real.pi * 4 / 3))
                  = (4 / 3 * Real.pi * 8 * (R ^ (-p) * R ^ 3)) *
                    (((2 : ℝ) ^ (-p)) ^ k * ((2 : ℝ) ^ (3 : ℝ)) ^ k) := by ring
                _ = (4 / 3 * Real.pi * 8 * R ^ (3 - p)) *
                    (((2 : ℝ) ^ (-p)) ^ k * ((2 : ℝ) ^ (3 : ℝ)) ^ k) := by rw [hRpow]
      calc ∑' k : ℕ, ∫⁻ x in shell k, ‖‖x‖ ^ (-p)‖ₑ
          ≤ ∑' k : ℕ, ENNReal.ofReal (C₀ * q ^ k) := tsum_le_tsum hterm
        _ = ENNReal.ofReal (∑' k : ℕ, C₀ * q ^ k) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg hC₀ (pow_nonneg hq0 k))
              ((summable_geometric_of_lt_one hq0 hq1).mul_left C₀)).symm
        _ < ⊤ := ENNReal.ofReal_lt_top

/-- Separability of `L²(ℝ³, ℝ)` proved directly via rational dyadic step functions. -/
instance separableSpace_Lp_E3 :
    TopologicalSpace.SeparableSpace (Lp ℝ 2 (volume : Measure E3)) := by
  let dyadBox (k : ℕ) (a : Fin 3 → ℤ) : Set E3 :=
    {x : E3 | ∀ i : Fin 3, (a i : ℝ) / (2 : ℝ) ^ k ≤ x i ∧ x i < ((a i : ℝ) + 1) / (2 : ℝ) ^ k}
  have hbox_meas : ∀ k a, MeasurableSet (dyadBox k a) := fun k a => by
    have : dyadBox k a = ⋂ i : Fin 3, {x : E3 | (a i : ℝ) / (2 : ℝ) ^ k ≤ x i} ∩
        {x : E3 | x i < ((a i : ℝ) + 1) / (2 : ℝ) ^ k} := by
      ext x; simp [dyadBox]
    rw [this]
    refine MeasurableSet.iInter fun i => MeasurableSet.inter ?_ ?_
    · exact measurableSet_le measurable_const ((PiLp.continuous_apply 2 _ i).measurable)
    · exact measurableSet_lt ((PiLp.continuous_apply 2 _ i).measurable) measurable_const
  have hbox_vol : ∀ k a, volume (dyadBox k a) < ⊤ := fun k a => by
    have hsub : dyadBox k a ⊆ Metric.closedBall (0 : E3)
        (Real.sqrt 3 * (max (|((a 0 : ℝ))| + 1) (max (|((a 1 : ℝ))| + 1) (|((a 2 : ℝ))| + 1)))) := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      refine (norm_le_sqrt_three_mul_supNorm x).trans ?_
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      have hcoord : ∀ i : Fin 3, |x i| ≤ |((a i : ℝ))| + 1 := fun i => by
        have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        have h2p : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        obtain ⟨hl, hr⟩ := hx i
        rw [abs_le]
        have hab1 : -(|(a i : ℝ)| + 1) ≤ (a i : ℝ) / (2 : ℝ) ^ k := by
          rw [le_div_iff₀ h2p]
          have : -|(a i : ℝ)| ≤ (a i : ℝ) := neg_abs_le _
          nlinarith [abs_nonneg (a i : ℝ)]
        have hab2 : ((a i : ℝ) + 1) / (2 : ℝ) ^ k ≤ |(a i : ℝ)| + 1 := by
          rw [div_le_iff₀ h2p]
          have : (a i : ℝ) ≤ |(a i : ℝ)| := le_abs_self _
          nlinarith [abs_nonneg (a i : ℝ)]
        constructor <;> linarith
      unfold supNorm
      exact max_le (le_trans (hcoord 0) (le_max_left _ _))
        (max_le (le_trans (hcoord 1) (le_trans (le_max_left _ _) (le_max_right _ _)))
          (le_trans (hcoord 2) (le_trans (le_max_right _ _) (le_max_right _ _))))
    exact lt_of_le_of_lt (measure_mono hsub) measure_closedBall_lt_top
  let stepFun (p : ℕ × ((Fin 3 → ℤ) →₀ ℚ)) : E3 → ℝ :=
    fun x => p.2.sum fun a q => (dyadBox p.1 a).indicator (fun _ => (q : ℝ)) x
  have hstep_mem : ∀ p, MemLp (stepFun p) 2 (volume : Measure E3) := fun p => by
    change MemLp (fun x => ∑ a ∈ p.2.support, (dyadBox p.1 a).indicator (fun _ => (p.2 a : ℝ)) x) 2 volume
    have heq : (fun x => ∑ a ∈ p.2.support, (dyadBox p.1 a).indicator (fun _ => (p.2 a : ℝ)) x) =
        ∑ a ∈ p.2.support, (dyadBox p.1 a).indicator (fun _ => (p.2 a : ℝ)) := by
      ext x; simp
    rw [heq]
    induction p.2.support using Finset.cons_induction with
    | empty => simp
    | cons a s has ih =>
      rw [Finset.sum_cons]
      exact (memLp_indicator_const 2 (hbox_meas p.1 a).nullMeasurableSet (p.2 a : ℝ) (Or.inr (hbox_vol p.1 a).ne)).add ih
  let Φ : ℕ × ((Fin 3 → ℤ) →₀ ℚ) → Lp ℝ 2 (volume : Measure E3) :=
    fun p => (hstep_mem p).toLp (stepFun p)
  refine ⟨Set.range Φ, Set.countable_range Φ, ?_⟩
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro f
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hε2 : ENNReal.ofReal (ε / 2) ≠ 0 := by simp [half_pos hε]
  obtain ⟨g, hg_supp, hg_dist, hg_cont, hg_mem⟩ :=
    (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num : (2 : ENNReal) ≠ ⊤) hε2
  obtain ⟨R, hR⟩ := hg_supp.isCompact.isBounded.subset_closedBall (0 : E3)
  let N : ℕ := Nat.ceil (max R 1) + 1
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    have : (1 : ℝ) ≤ (Nat.ceil (max R 1) : ℝ) := le_trans (le_max_right R 1) (Nat.le_ceil _)
    push_cast [N]; linarith
  have hRN_lt : R < (N : ℝ) := by
    have : R ≤ (Nat.ceil (max R 1) : ℝ) := le_trans (le_max_left R 1) (Nat.le_ceil _)
    push_cast [N]; linarith
  have hg_zero_of_ge : ∀ x : E3, (∃ i : Fin 3, (N : ℝ) ≤ |x i|) → g x = 0 := by
    intro x ⟨i, hi⟩
    refine image_eq_zero_of_notMem_tsupport fun hx => ?_
    have hnorm := Metric.mem_closedBall.mp (hR hx)
    rw [dist_zero_right] at hnorm
    have hci : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    linarith
  have hg_uc : UniformContinuous g := hg_supp.uniformContinuous_of_continuous hg_cont
  -- Volume of cube N
  have hvol_pos : (0 : ℝ) < ((2 * (N : ℝ)) ^ 3) := by positivity
  let δ : ℝ := ε / (8 * Real.sqrt ((2 * (N : ℝ)) ^ 3))
  have hδ : 0 < δ := by positivity
  obtain ⟨r, hr, huc⟩ := Metric.uniformContinuous_iff.mp hg_uc δ hδ
  -- Choose k so √3 / 2^k < min r 1
  obtain ⟨k, hk⟩ : ∃ k : ℕ, Real.sqrt 3 / (2 : ℝ) ^ k < min r 1 := by
    have ht : Tendsto (fun k : ℕ => Real.sqrt 3 / (2 : ℝ) ^ k) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => (2 : ℝ) ^ k) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
      exact tendsto_const_nhds.div_atTop h1
    obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds (lt_min hr zero_lt_one))).exists
    exact ⟨k, hk⟩
  -- Finite index set of dyadic boxes covering [-N, N)³: a_i ∈ [-N*2^k, N*2^k)
  let M : ℕ := N * 2 ^ k
  let I : Finset ℤ := Finset.Ico (-(M : ℤ)) (M : ℤ)
  let F : Finset (Fin 3 → ℤ) := Fintype.piFinset fun _ : Fin 3 => I
  -- For each a ∈ F, pick q_a ∈ ℚ with |g(corner a) - q_a| < δ
  let corner (a : Fin 3 → ℤ) : E3 := WithLp.toLp 2 fun i => (a i : ℝ) / (2 : ℝ) ^ k
  have hex_q : ∀ a : Fin 3 → ℤ, ∃ q : ℚ, |g (corner a) - (q : ℝ)| < δ := fun a => by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self (g (corner a)) hδ)
    refine ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose q_fn hq_fn using hex_q
  let c : (Fin 3 → ℤ) →₀ ℚ := Finsupp.onFinset F (fun a => if a ∈ F then q_fn a else 0) (fun a ha => by
    by_contra hnot; exact ha (if_neg hnot))
  have hc_apply : ∀ a ∈ F, c a = q_fn a := fun a ha => if_pos ha
  have hc_sub : c.support ⊆ F := Finsupp.support_onFinset_subset
  -- Every dyadBox k a for a ∈ F lies in [-N, N)³ ⊆ cube N
  have hbox_sub : ∀ a ∈ F, ∀ x ∈ dyadBox k a, ∀ i : Fin 3, -(N : ℝ) ≤ x i ∧ x i < (N : ℝ) := by
    intro a ha x hx i
    have hai := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp ha i)
    have h2p : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have h1 : -((M : ℤ) : ℝ) ≤ (a i : ℝ) := by exact_mod_cast hai.1
    have h2 : (a i : ℝ) + 1 ≤ ((M : ℤ) : ℝ) := by
      have : a i + 1 ≤ (M : ℤ) := hai.2
      exact_mod_cast this
    constructor
    · refine le_trans ?_ (hx i).1
      rw [le_div_iff₀ h2p]; push_cast [M] at h1; linarith
    · refine lt_of_lt_of_le (hx i).2 ?_
      rw [div_le_iff₀ h2p]; push_cast [M] at h2; linarith
  -- Show |g x - stepFun (k, c) x| ≤ (cube N).indicator (2 * δ) x for all x : E3
  have hpoint : ∀ x : E3, |g x - stepFun (k, c) x| ≤
      (cube (N : ℝ)).indicator (fun _ => 2 * δ) x := by
    intro x
    have hdisj : ∀ a b : Fin 3 → ℤ, x ∈ dyadBox k a → x ∈ dyadBox k b → a = b := by
      intro a b ha hb
      ext i
      have h2p : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have ha1 := (div_le_iff₀ h2p).mp (ha i).1
      have ha2 := (lt_div_iff₀ h2p).mp (ha i).2
      have hb1 := (div_le_iff₀ h2p).mp (hb i).1
      have hb2 := (lt_div_iff₀ h2p).mp (hb i).2
      have h1 : (a i : ℝ) < (b i : ℝ) + 1 := by linarith
      have h2 : (b i : ℝ) < (a i : ℝ) + 1 := by linarith
      have h1' : a i < b i + 1 := by exact_mod_cast h1
      have h2' : b i < a i + 1 := by exact_mod_cast h2
      omega
    by_cases hstrict : ∀ i : Fin 3, -(N : ℝ) ≤ x i ∧ x i < (N : ℝ)
    · have hx : x ∈ cube (N : ℝ) := by
        have hcoord : ∀ i : Fin 3, |x i| ≤ (N : ℝ) := fun i =>
          abs_le.mpr ⟨(hstrict i).1, (hstrict i).2.le⟩
        exact max_le (hcoord 0) (max_le (hcoord 1) (hcoord 2))
      rw [Set.indicator_of_mem hx]
      let ax : Fin 3 → ℤ := fun i => Int.floor (x i * (2 : ℝ) ^ k)
      have hax_mem : x ∈ dyadBox k ax := fun i => by
        have h2p : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        constructor
        · rw [div_le_iff₀ h2p]; exact Int.floor_le _
        · rw [lt_div_iff₀ h2p]; exact Int.lt_floor_add_one _
      have hax_F : ax ∈ F := by
        rw [Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_Ico]
        have h2p : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        have hlo : (((-(M : ℤ)) : ℤ) : ℝ) ≤ x i * (2 : ℝ) ^ k := by
          push_cast [M]; nlinarith [(hstrict i).1]
        have hhi : x i * (2 : ℝ) ^ k < ((M : ℤ) : ℝ) := by
          push_cast [M]; nlinarith [(hstrict i).2]
        exact ⟨Int.le_floor.mpr hlo, Int.floor_lt.mpr hhi⟩
      have hstep_val : stepFun (k, c) x = (q_fn ax : ℝ) := by
        change ∑ a ∈ c.support, (dyadBox k a).indicator (fun _ => (c a : ℝ)) x = (q_fn ax : ℝ)
        by_cases hax_supp : ax ∈ c.support
        · rw [Finset.sum_eq_single ax]
          · rw [Set.indicator_of_mem hax_mem, hc_apply ax hax_F]
          · intro b _ hba
            exact Set.indicator_of_notMem (fun hb => hba (hdisj b ax hb hax_mem)) _
          · intro h; exact (h hax_supp).elim
        · have hq0 : q_fn ax = 0 := by
            have hc0 : c ax = 0 := Finsupp.notMem_support_iff.mp hax_supp
            rwa [hc_apply ax hax_F] at hc0
          rw [hq0, Rat.cast_zero]
          exact Finset.sum_eq_zero fun b _ =>
            Set.indicator_of_notMem (fun hbx => hax_supp (by rwa [← hdisj b ax hbx hax_mem])) _
      rw [hstep_val]
      have hdist_c : dist x (corner ax) < r := by
        rw [dist_eq_norm]
        have hsup : supNorm (x - corner ax) ≤ 1 / (2 : ℝ) ^ k := by
          have hcoord : ∀ i : Fin 3, |(x - corner ax) i| ≤ 1 / (2 : ℝ) ^ k := fun i => by
            change |x i - (ax i : ℝ) / (2 : ℝ) ^ k| ≤ 1 / (2 : ℝ) ^ k
            obtain ⟨hl, hr'⟩ := hax_mem i
            rw [abs_of_nonneg (sub_nonneg.mpr hl)]
            have : ((ax i : ℝ) + 1) / (2 : ℝ) ^ k - (ax i : ℝ) / (2 : ℝ) ^ k = 1 / (2 : ℝ) ^ k := by ring
            linarith
          unfold supNorm
          exact max_le (hcoord 0) (max_le (hcoord 1) (hcoord 2))
        calc ‖x - corner ax‖ ≤ Real.sqrt 3 * supNorm (x - corner ax) :=
              norm_le_sqrt_three_mul_supNorm _
          _ ≤ Real.sqrt 3 * (1 / (2 : ℝ) ^ k) :=
              mul_le_mul_of_nonneg_left hsup (Real.sqrt_nonneg _)
          _ = Real.sqrt 3 / (2 : ℝ) ^ k := by ring
          _ < min r 1 := hk
          _ ≤ r := min_le_left _ _
      have h1 : |g x - g (corner ax)| < δ := by
        simpa [Real.dist_eq] using huc hdist_c
      have h2 : |g (corner ax) - (q_fn ax : ℝ)| < δ := hq_fn ax
      have htri := abs_sub_le (g x) (g (corner ax)) (q_fn ax : ℝ)
      linarith
    · -- Outside [-N, N)³: both g x = 0 and stepFun (k, c) x = 0!
      push Not at hstrict
      obtain ⟨i, hi⟩ := hstrict
      have hge : (N : ℝ) ≤ |x i| := by
        by_cases h1 : -(N : ℝ) ≤ x i
        · exact le_trans (hi h1) (le_abs_self _)
        · push Not at h1
          have : (N : ℝ) ≤ -x i := by linarith
          exact this.trans (neg_le_abs _)
      have hgx : g x = 0 := hg_zero_of_ge x ⟨i, hge⟩
      have hsx : stepFun (k, c) x = 0 := by
        change ∑ a ∈ c.support, (dyadBox k a).indicator (fun _ => (c a : ℝ)) x = 0
        refine Finset.sum_eq_zero fun a ha => Set.indicator_of_notMem (fun hax => ?_) _
        have hbi := hbox_sub a (hc_sub ha) x hax i
        linarith [hi hbi.1, hbi.2]
      rw [hgx, hsx, sub_zero, abs_zero]
      exact Set.indicator_nonneg (fun _ _ => by linarith) x
  -- Compute L² distance between g and stepFun (k, c)
  have hL2_gh : eLpNorm (g - stepFun (k, c)) 2 volume ≤ ENNReal.ofReal (ε / 4) := by
    have hmono : eLpNorm (g - stepFun (k, c)) 2 volume ≤
        eLpNorm ((cube (N : ℝ)).indicator (fun _ => 2 * δ)) 2 volume :=
      eLpNorm_mono_eNorm (hg_mem.aestronglyMeasurable.sub (hstep_mem (k, c)).aestronglyMeasurable) fun x => by
        rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal (Set.indicator_nonneg (fun _ _ => by positivity) x)]
        exact ENNReal.ofReal_le_ofReal (hpoint x)
    refine hmono.trans ?_
    rw [eLpNorm_indicator_const (cube_measurableSet (N : ℝ)).nullMeasurableSet
      (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num : (2 : ENNReal) ≠ ⊤),
      cube_volume (by positivity)]
    simp only [Real.eNorm_eq_ofReal (by positivity : 0 ≤ 2 * δ)]
    rw [show (2 : ENNReal).toReal = (2 : ℝ) by norm_num, one_div]
    rw [ENNReal.ofReal_rpow_of_nonneg hvol_pos.le (by positivity : (0 : ℝ) ≤ 2⁻¹),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [← one_div, ← Real.sqrt_eq_rpow]
    dsimp [δ]
    have hsq_pos : 0 < Real.sqrt ((2 * (N : ℝ)) ^ 3) := Real.sqrt_pos.mpr hvol_pos
    have hcalc : 2 * (ε / (8 * Real.sqrt ((2 * (N : ℝ)) ^ 3))) * Real.sqrt ((2 * (N : ℝ)) ^ 3) =
        ε / 4 := by field_simp; ring
    linarith
  -- Conclude dist (Φ (k, c)) f < ε
  refine ⟨Φ (k, c), ⟨(k, c), rfl⟩, ?_⟩
  rw [dist_comm, Lp.dist_edist]
  refine ENNReal.toReal_lt_of_lt_ofReal ?_
  rw [edist_comm]
  -- edist f (Φ (k, c)) = eLpNorm (f - stepFun (k, c)) 2 volume ≤ ε/2 + ε/4 < ε
  have hed : edist f (Φ (k, c)) = eLpNorm ((f : E3 → ℝ) - stepFun (k, c)) 2 volume := by
    rw [Lp.edist_def]
    refine eLpNorm_congr_ae ?_
    filter_upwards [(hstep_mem (k, c)).coeFn_toLp] with x hx
    simp [Φ, Pi.sub_apply, hx]
  rw [hed]
  have hsplit : ((f : E3 → ℝ) - stepFun (k, c)) = ((f : E3 → ℝ) - g) + (g - stepFun (k, c)) := by
    ext x; simp
  rw [hsplit]
  have htri := eLpNorm_add_le (f := (f : E3 → ℝ) - g) (g := g - stepFun (k, c)) (μ := volume)
    (by norm_num : (1 : ENNReal) ≤ 2)
  calc eLpNorm (((f : E3 → ℝ) - g) + (g - stepFun (k, c))) 2 volume
      ≤ eLpNorm ((f : E3 → ℝ) - g) 2 volume + eLpNorm (g - stepFun (k, c)) 2 volume := htri
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 4) := add_le_add hg_dist hL2_gh
    _ = ENNReal.ofReal (3 * ε / 4) := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
    _ < ENNReal.ofReal ε := ENNReal.ofReal_lt_ofReal_iff hε |>.mpr (by linarith)

/-- Uniqueness of a locally integrable displacement kernel from its bilinear form on compactly
supported Schwartz test functions. -/
theorem ae_eq_of_double_integral_eq
    {G₁ G₂ : E3 → ℝ}
    (hG₁ : LocallyIntegrable G₁ volume) (hG₂ : LocallyIntegrable G₂ volume)
    (heq : ∀ f h : RealTest,
      HasCompactSupport (f : E3 → ℝ) → HasCompactSupport (h : E3 → ℝ) →
      ∫ x : E3, ∫ y : E3, f x * h y * G₁ (x - y) =
        ∫ x : E3, ∫ y : E3, f x * h y * G₂ (x - y)) :
    ∀ᵐ x : E3 ∂volume, G₁ x = G₂ x := by
  refine ae_eq_of_integral_contDiff_smul_eq hG₁ hG₂ fun g hg_diff hg_supp => ?_
  let f : RealTest := ofSmoothCompact hg_diff hg_supp
  -- Mollifiers h_n = dilateTest (1/(n+1)) standardProfile
  have hε_pos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  let h_seq (n : ℕ) : RealTest := dilateTest (1 / ((n : ℝ) + 1)) (hε_pos n) standardProfile
  have hh_nonneg : ∀ n x, 0 ≤ h_seq n x := fun n x => by
    rw [dilateTest_apply]
    exact mul_nonneg (Real.rpow_nonneg (hε_pos n).le _) (standardProfile_isProfile.2.1 _)
  have hh_supp_ball : ∀ n, tsupport (h_seq n : E3 → ℝ) ⊆ Metric.closedBall (0 : E3) (1 / ((n : ℝ) + 1)) := by
    intro n
    refine closure_minimal ?_ Metric.isClosed_closedBall
    intro x hx
    rw [Function.mem_support, dilateTest_apply] at hx
    have hsp : standardProfile ((1 / ((n : ℝ) + 1))⁻¹ • x) ≠ 0 := fun h => hx (by rw [h, mul_zero])
    have hb : (unitBump : E3 → ℝ) ((1 / ((n : ℝ) + 1))⁻¹ • x) ≠ 0 := by
      intro h; apply hsp
      change (∫ y : E3, (unitBump : E3 → ℝ) y)⁻¹ * (unitBump : E3 → ℝ) ((1 / ((n : ℝ) + 1))⁻¹ • x) = 0
      rw [h, mul_zero]
    have hmem : (1 / ((n : ℝ) + 1))⁻¹ • x ∈ Metric.closedBall (0 : E3) 1 := by
      by_contra hnot
      have hlt : 1 < ‖(1 / ((n : ℝ) + 1))⁻¹ • x‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hnot
      exact hb (unitBump.zero_of_le_dist (by simpa [unitBump, dist_zero_right] using hlt.le))
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hε_pos n).le)] at hmem
    rw [Metric.mem_closedBall, dist_zero_right]
    have := mul_le_mul_of_nonneg_left hmem (hε_pos n).le
    rwa [← mul_assoc, mul_inv_cancel₀ (hε_pos n).ne', one_mul, mul_one] at this
  have hh_supp : ∀ n, HasCompactSupport (h_seq n : E3 → ℝ) := fun n =>
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) (1 / ((n : ℝ) + 1)))
      (subset_tsupport _ |>.trans (hh_supp_ball n))
  have hh_int : ∀ n, ∫ y : E3, h_seq n y = 1 := fun n => by
    have h1 : (fun y : E3 => h_seq n y) =
        fun y => (1 / ((n : ℝ) + 1)) ^ (-3 : ℝ) * standardProfile ((1 / ((n : ℝ) + 1))⁻¹ • y) := by
      ext y; exact dilateTest_apply _ _ _ _
    rw [h1, integral_const_mul, Measure.integral_comp_smul]
    have hdim : Module.finrank ℝ E3 = 3 := by simp [E3]
    rw [hdim, inv_pow, inv_inv, smul_eq_mul, abs_of_nonneg (pow_nonneg (hε_pos n).le 3),
      standardProfile_isProfile.2.2, mul_one]
    rw [← Real.rpow_natCast (1 / ((n : ℝ) + 1)) 3, ← Real.rpow_add (hε_pos n)]
    norm_num
  -- Rewrite double integral for any locally integrable G as ∫ z, ψ_n(z) * G(z)
  let ψ (n : ℕ) (z : E3) : ℝ := ∫ y : E3, f (z + y) * h_seq n y
  obtain ⟨Rf, hRf⟩ := hg_supp.isCompact.isBounded.subset_closedBall (0 : E3)
  let R₀ : ℝ := max Rf 0 + 1
  have hRf_le : Rf ≤ R₀ - 1 := by dsimp [R₀]; linarith [le_max_left Rf 0]
  have hR₀_pos : 0 < R₀ := by dsimp [R₀]; linarith [le_max_right Rf 0]
  have hMf : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : E3, |f x| ≤ M := by
    obtain ⟨M, hM⟩ := hg_supp.exists_bound_of_continuous f.continuous
    exact ⟨max M 0, le_max_right _ _, fun x => (hM x).trans (le_max_left _ _)⟩
  obtain ⟨Mf, hMf0, hMf_bdd⟩ := hMf
  have hdouble_eq : ∀ (G : E3 → ℝ), LocallyIntegrable G volume → ∀ n : ℕ,
      ∫ x : E3, ∫ y : E3, f x * h_seq n y * G (x - y) = ∫ z : E3, ψ n z * G z := by
    intro G hG n
    -- Support of (x, y) ↦ f x * h_seq n y * G (x - y) lies in closedBall 0 R₀ × closedBall 0 1,
    -- so x - y ∈ closedBall 0 (R₀ + 1), where G is integrable!
    have hprod_int : Integrable (fun p : E3 × E3 => f p.1 * h_seq n p.2 * G (p.1 - p.2))
        (volume.prod volume) := by
      have hmeas : AEStronglyMeasurable (fun p : E3 × E3 => f p.1 * h_seq n p.2 * G (p.1 - p.2))
          (volume.prod volume) := by
        have hGmeas : AEStronglyMeasurable (fun p : E3 × E3 => G (p.1 - p.2)) (volume.prod volume) := by
          have hmp : MeasurePreserving (fun p : E3 × E3 => (p.1 - p.2, p.2))
              (volume.prod volume) (volume.prod volume) := by
            have := (measurePreserving_sub_right (volume : Measure E3) (0 : E3))
            exact MeasureTheory.measurePreserving_sub_prod volume volume
          exact hG.aestronglyMeasurable.comp_quasiMeasurePreserving
            (Measure.quasiMeasurePreserving_fst.comp hmp.quasiMeasurePreserving)
        exact ((f.continuous.measurable.comp measurable_fst).aestronglyMeasurable.mul
          ((h_seq n).continuous.measurable.comp measurable_snd).aestronglyMeasurable).mul hGmeas
      -- Change variables (x, y) ↦ (z = x - y, y) to bound lintegral directly!
      have hmp : MeasurePreserving (fun p : E3 × E3 => (p.1 + p.2, p.2))
          (volume.prod volume) (volume.prod volume) :=
        MeasureTheory.measurePreserving_add_prod volume volume
      refine ⟨hmeas, ?_⟩
      unfold HasFiniteIntegral
      -- Bound via lintegral_prod + translation invariance
      have hl : (∫⁻ p : E3 × E3, ‖f p.1 * h_seq n p.2 * G (p.1 - p.2)‖ₑ ∂(volume.prod volume)) =
          ∫⁻ q : E3 × E3, ‖f (q.1 + q.2) * h_seq n q.2 * G q.1‖ₑ ∂(volume.prod volume) := by
        rw [lintegral_prod_symm _ hmeas.enorm, lintegral_prod_symm _ (by
          have hGmeas : AEStronglyMeasurable (fun q : E3 × E3 => G q.1) (volume.prod volume) :=
            hG.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
          exact (((f.continuous.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable.mul
            ((h_seq n).continuous.comp continuous_snd).aestronglyMeasurable).mul hGmeas).enorm)]
        congr 1; ext y
        rw [← lintegral_add_right_eq_self (fun z => ‖f (z + y) * h_seq n y * G z‖ₑ) (-y)]
        simp [sub_eq_add_neg]
      rw [hl]
      -- For q.2 ∈ closedBall 0 1 and q.1 + q.2 ∈ closedBall 0 Rf, we have q.1 ∈ closedBall 0 R₀!
      have hdom : ∀ q : E3 × E3,
          ‖f (q.1 + q.2) * h_seq n q.2 * G q.1‖ₑ ≤
            (Metric.closedBall (0 : E3) R₀).indicator (fun z => ENNReal.ofReal Mf * ‖G z‖ₑ) q.1 *
              ‖h_seq n q.2‖ₑ := by
        intro q
        by_cases hq2 : q.2 ∈ Metric.closedBall (0 : E3) (1 / ((n : ℝ) + 1))
        · by_cases hq12 : q.1 + q.2 ∈ tsupport (f : E3 → ℝ)
          · have hq1_mem : q.1 ∈ Metric.closedBall (0 : E3) R₀ := by
              rw [Metric.mem_closedBall, dist_zero_right] at hq2 ⊢
              have h12 : ‖q.1 + q.2‖ ≤ Rf := by simpa [Metric.mem_closedBall, dist_zero_right] using hRf hq12
              have h21 : ‖q.2‖ ≤ 1 := hq2.trans (div_le_one_of_le₀ (by linarith) (by positivity))
              have htri : ‖q.1‖ ≤ ‖q.1 + q.2‖ + ‖q.2‖ := by
                calc ‖q.1‖ = ‖(q.1 + q.2) - q.2‖ := by simp
                  _ ≤ ‖q.1 + q.2‖ + ‖q.2‖ := norm_sub_le _ _
              linarith
            rw [Set.indicator_of_mem hq1_mem]
            simp only [eNorm_mul]
            calc ‖f (q.1 + q.2)‖ₑ * ‖h_seq n q.2‖ₑ * ‖G q.1‖ₑ
                = ‖f (q.1 + q.2)‖ₑ * ‖G q.1‖ₑ * ‖h_seq n q.2‖ₑ := by ring
              _ ≤ ENNReal.ofReal Mf * ‖G q.1‖ₑ * ‖h_seq n q.2‖ₑ := by
                  gcongr
                  rw [Real.eNorm_eq_ofReal_abs]
                  exact ENNReal.ofReal_le_ofReal (hMf_bdd _)
          · have hf0 : f (q.1 + q.2) = 0 := image_eq_zero_of_notMem_tsupport hq12
            simp [hf0]
        · have hh0 : h_seq n q.2 = 0 :=
            image_eq_zero_of_notMem_tsupport (fun hm => hq2 (hh_supp_ball n hm))
          simp [hh0]
      calc ∫⁻ q : E3 × E3, ‖f (q.1 + q.2) * h_seq n q.2 * G q.1‖ₑ ∂(volume.prod volume)
          ≤ ∫⁻ q : E3 × E3,
              (Metric.closedBall (0 : E3) R₀).indicator (fun z => ENNReal.ofReal Mf * ‖G z‖ₑ) q.1 *
                ‖h_seq n q.2‖ₑ ∂(volume.prod volume) := lintegral_mono hdom
        _ = (∫⁻ z : E3, (Metric.closedBall (0 : E3) R₀).indicator
              (fun z => ENNReal.ofReal Mf * ‖G z‖ₑ) z) *
            (∫⁻ y : E3, ‖h_seq n y‖ₑ) := lintegral_prod_mul
              ((aemeasurable_const.mul hG.aestronglyMeasurable.eNorm).indicator Metric.isClosed_closedBall.measurableSet)
              ((h_seq n).continuous.aestronglyMeasurable.eNorm)
        _ < ⊤ := by
            refine ENNReal.mul_lt_top ?_ ?_
            · rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
                (hG.integrableOn_isCompact (isCompact_closedBall (0 : E3) R₀)).2
            · exact ((h_seq n).integrable).2
    rw [integral_integral_swap hprod_int]
    -- Inner integral: ∫ x, f x * h_seq n y * G (x - y) = ∫ z, f (z + y) * h_seq n y * G z
    have hshift : ∀ y : E3,
        (∫ x : E3, f x * h_seq n y * G (x - y)) = ∫ z : E3, f (z + y) * h_seq n y * G z := by
      intro y
      rw [← integral_add_right_eq_self (fun z => f (z + y) * h_seq n y * G z) (-y)]
      simp [sub_eq_add_neg]
    simp_rw [hshift]
    have hprod_int2 : Integrable (fun q : E3 × E3 => f (q.2 + q.1) * h_seq n q.1 * G q.2)
        (volume.prod volume) := by
      have hmp : MeasurePreserving (fun q : E3 × E3 => (q.2 + q.1, q.1))
          (volume.prod volume) (volume.prod volume) := by
        have h1 := MeasureTheory.measurePreserving_add_prod (volume : Measure E3) (volume : Measure E3)
        have h2 := Measure.measurePreserving_swap (μ := (volume : Measure E3)) (ν := (volume : Measure E3))
        exact h1.comp h2
      have hcomp := hmp.integrable_comp_of_integrable hprod_int
      refine hcomp.congr (Eventually.of_forall fun q => ?_)
      simp [Function.comp_apply]
    rw [integral_integral_swap hprod_int2]
    congr 1; ext z
    dsimp [ψ]
    rw [← integral_mul_const]
  -- Now pass n → ∞ via dominated convergence on closedBall 0 R₀ for each G_i
  have htend : ∀ (G : E3 → ℝ), LocallyIntegrable G volume →
      Tendsto (fun n => ∫ z : E3, ψ n z * G z) atTop (𝓝 (∫ z : E3, g z * G z)) := by
    intro G hG
    have hG_int : IntegrableOn G (Metric.closedBall (0 : E3) R₀) volume :=
      hG.integrableOn_isCompact (isCompact_closedBall (0 : E3) R₀)
    have hbound_func : Integrable (fun z : E3 =>
        (Metric.closedBall (0 : E3) R₀).indicator (fun z => Mf * |G z|) z) volume := by
      rw [integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
      exact hG_int.abs.const_mul Mf
    have hψ_cont : ∀ n, Continuous (ψ n) := fun n => by
      refine continuous_of_dominated (bound := fun y => Mf * |h_seq n y|) ?_ ?_ ?_ ?_
      · intro z; exact ((f.continuous.comp (continuous_const.add continuous_id)).mul (h_seq n).continuous).aestronglyMeasurable
      · intro z; exact Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hMf_bdd _) (abs_nonneg _)
      · exact ((h_seq n).integrable.abs).const_mul Mf
      · exact Eventually.of_forall fun y => (f.continuous.comp (continuous_id.add continuous_const)).mul continuous_const
    refine tendsto_integral_of_dominated_convergence
      (fun z => (Metric.closedBall (0 : E3) R₀).indicator (fun z => Mf * |G z|) z)
      (fun n => (hψ_cont n).aestronglyMeasurable.mul hG.aestronglyMeasurable)
      hbound_func ?_ ?_
    · intro n
      refine Eventually.of_forall fun z => ?_
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hz : z ∈ Metric.closedBall (0 : E3) R₀
      · rw [Set.indicator_of_mem hz]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        calc |∫ y : E3, f (z + y) * h_seq n y|
            ≤ ∫ y : E3, |f (z + y) * h_seq n y| := abs_integral_le_integral_abs
          _ ≤ ∫ y : E3, Mf * h_seq n y := by
              refine integral_mono ?_ ((h_seq n).integrable.const_mul Mf) (fun y => ?_)
              · refine ((h_seq n).integrable.const_mul Mf).mono'
                  (((f.continuous.comp (continuous_const.add continuous_id)).mul (h_seq n).continuous).abs.aestronglyMeasurable)
                  (Eventually.of_forall fun y => ?_)
                rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg (hh_nonneg n y)]
                exact mul_le_mul_of_nonneg_right (hMf_bdd _) (hh_nonneg n y)
              · rw [abs_mul, abs_of_nonneg (hh_nonneg n y)]
                exact mul_le_mul_of_nonneg_right (hMf_bdd _) (hh_nonneg n y)
          _ = Mf := by rw [integral_const_mul, hh_int n, mul_one]
      · rw [Set.indicator_of_notMem hz]
        have hψ0 : ψ n z = 0 := by
          dsimp [ψ]
          refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
          by_cases hy : y ∈ Metric.closedBall (0 : E3) (1 / ((n : ℝ) + 1))
          · have hnot : z + y ∉ tsupport (f : E3 → ℝ) := fun hm => hz <| by
              rw [Metric.mem_closedBall, dist_zero_right] at hy ⊢
              have h1 : ‖z + y‖ ≤ Rf := by simpa [Metric.mem_closedBall, dist_zero_right] using hRf hm
              have h2 : ‖y‖ ≤ 1 := hy.trans (div_le_one_of_le₀ (by linarith) (by positivity))
              have htri : ‖z‖ ≤ ‖z + y‖ + ‖y‖ := by
                calc ‖z‖ = ‖(z + y) - y‖ := by simp
                  _ ≤ ‖z + y‖ + ‖y‖ := norm_sub_le _ _
              linarith
            simp [image_eq_zero_of_notMem_tsupport hnot]
          · simp [image_eq_zero_of_notMem_tsupport (fun hm => hy (hh_supp_ball n hm))]
        simp [hψ0]
    · refine Eventually.of_forall fun z => ?_
      have hψ_tend : Tendsto (fun n => ψ n z) atTop (𝓝 (g z)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hf_cont := Metric.continuousAt_iff.mp (f.continuous.continuousAt (x := z)) (ε / 2) (half_pos hε)
        obtain ⟨δ, hδ, hball⟩ := hf_cont
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
        refine ⟨N, fun n hn => ?_⟩
        rw [Real.dist_eq]
        have hdiff : ψ n z - g z = ∫ y : E3, (f (z + y) - f z) * h_seq n y := by
          dsimp [ψ]
          have h1 : g z = ∫ y : E3, f z * h_seq n y := by
            rw [integral_const_mul, hh_int n, mul_one]; rfl
          rw [h1, ← integral_sub]
          · congr 1; ext y; ring
          · refine ((h_seq n).integrable.const_mul Mf).mono'
              ((f.continuous.comp (continuous_const.add continuous_id)).mul (h_seq n).continuous).aestronglyMeasurable
              (Eventually.of_forall fun y => ?_)
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hh_nonneg n y)]
            exact mul_le_mul_of_nonneg_right (hMf_bdd _) (hh_nonneg n y)
          · exact (h_seq n).integrable.const_mul _
        rw [hdiff]
        have h1n_lt : 1 / ((n : ℝ) + 1) < δ := by
          rw [div_lt_iff₀ (by positivity)]
          have h1 : 1 / δ < (n : ℝ) + 1 := lt_of_lt_of_le hN (by exact_mod_cast (Nat.le_succ_of_le hn))
          have := (div_lt_iff₀ hδ).mp h1
          linarith
        have hle_eps : ∀ y : E3, |(f (z + y) - f z) * h_seq n y| ≤ (ε / 2) * h_seq n y := fun y => by
          by_cases hy : y ∈ Metric.closedBall (0 : E3) (1 / ((n : ℝ) + 1))
          · rw [abs_mul, abs_of_nonneg (hh_nonneg n y)]
            refine mul_le_mul_of_nonneg_right ?_ (hh_nonneg n y)
            have hdist : dist (z + y) z < δ := by
              rw [dist_eq_norm, add_sub_cancel_left]
              rw [Metric.mem_closedBall, dist_zero_right] at hy
              exact hy.trans_lt h1n_lt
            exact (by simpa [Real.dist_eq] using hball hdist : |f (z + y) - f z| < ε / 2).le
          · have hh0 : h_seq n y = 0 :=
              image_eq_zero_of_notMem_tsupport (fun hm => hy (hh_supp_ball n hm))
            simp [hh0]
        have hint_diff : Integrable (fun y : E3 => (f (z + y) - f z) * h_seq n y) volume := by
          refine ((h_seq n).integrable.const_mul (ε / 2)).mono'
            (((f.continuous.comp (continuous_const.add continuous_id)).sub continuous_const).mul
              (h_seq n).continuous).aestronglyMeasurable
            (Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hle_eps y)
        calc |∫ y : E3, (f (z + y) - f z) * h_seq n y|
            ≤ ∫ y : E3, |(f (z + y) - f z) * h_seq n y| := abs_integral_le_integral_abs
          _ ≤ ∫ y : E3, (ε / 2) * h_seq n y :=
              integral_mono hint_diff.abs ((h_seq n).integrable.const_mul (ε / 2)) hle_eps
          _ = ε / 2 := by rw [integral_const_mul, hh_int n, mul_one]
          _ < ε := half_lt_self hε
      exact hψ_tend.mul_const (G z)
  -- Wait: let's finish the ε/2 line cleanly below!
  have h1 := htend G₁ hG₁
  have h2 := htend G₂ hG₂
  have hsame : (fun n => ∫ z : E3, ψ n z * G₁ z) = (fun n => ∫ z : E3, ψ n z * G₂ z) := by
    funext n
    rw [← hdouble_eq G₁ hG₁ n, ← hdouble_eq G₂ hG₂ n]
    exact heq f (h_seq n) hg_supp (hh_supp n)
  rw [hsame] at h1
  simpa [smul_eq_mul] using tendsto_nhds_unique h1 h2

end Phi4Critical.Proofs.Analysis3D
end
