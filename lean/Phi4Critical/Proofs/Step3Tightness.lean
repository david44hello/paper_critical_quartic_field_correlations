-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Phi4Critical.Model
public import Phi4Critical.Proofs.Minlos
public import Phi4Critical.Proofs.Analysis3D
public import Phi4Critical.Proofs.Step1Transfer
public import Phi4Critical.Proofs.Step2Cumulant
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Step 3 (Section 3): Normalized `L¹ + L²` variance bound, tightness, and non-Gaussian limits

Proves:
1. `rescaled_variance_L1_L2_bound_A`: from `G(rx)/A(r) ≤ C |x|^{-3/2}` (`|x| ≤ 1`) and `C/|x|`
   (`|x| > 1`), proves `fieldVar (X_r / √A(r)) f ≤ C (‖f‖₁² + ‖f‖₂²)` for all `r ≥ 1` and
   `f : RealTest`.
2. `rescaled_tight_V` & `rescaled_compact_A`: tightness of `{X_r / √V_r : r ≥ 1}` and
   subsequential weak compactness of `{X_R / √A(R) : R ≥ 1}` via `minlos_variance`.
3. `accumulation_nongaussian_V`: every accumulation law of `X_r / √V_r` has strictly negative
   fourth cumulant on every quadruple of nonzero nonnegative compactly supported smooth tests.
4. `accumulation_limit_data_A`: for every accumulation law `ν` of `X_R / √A(R)` along
   `R_j → ∞`, passes all smeared moments, paired upper bounds, the uniform fourth-cumulant
   lower bound `(8)`, and the covariance density `G_ν` with its local bounds and cube averages.
-/

@[expose] public section
noncomputable section

namespace Phi4Critical.Proofs.Step3Tightness

open Filter MeasureTheory Set Phi4Critical.Model Phi4Critical.Witness
open Phi4Critical.Proofs.Analysis3D Phi4Critical.Proofs.Step1Transfer
open Phi4Critical.Proofs.Step2Cumulant
open scoped Topology BigOperators Pointwise

/-! ### 0. Small local utility lemmas -/

private lemma realTest_integrable_sq (f : RealTest) :
    Integrable (fun x : E3 => (f x) ^ 2) volume := by
  let M : ℝ := ‖f.toBoundedContinuousFunction‖
  refine (f.integrable.abs.const_mul M).mono'
    (f.continuous.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (f x), sq]
  have hle : |f x| ≤ M := by
    simpa [Real.norm_eq_abs, M] using f.toBoundedContinuousFunction.norm_coe_le_norm x
  exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)

private lemma quasiMeasurePreserving_smul_E3 {r : ℝ} (hr : 0 < r) :
    QuasiMeasurePreserving (fun z : E3 => r • z) volume volume := by
  refine ⟨(continuous_const_smul r).measurable.aemeasurable, ?_⟩
  have hsmul : Measure.map (fun z : E3 => r • z) (volume : Measure E3) =
      ENNReal.ofReal |(r ^ Module.finrank ℝ E3)⁻¹| • (volume : Measure E3) := by
    ext s hs
    rw [Measure.map_apply (continuous_const_smul r).measurable hs]
    have hpre : (fun z : E3 => r • z) ⁻¹' s = r⁻¹ • s := by
      ext z
      rw [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hr.ne'), inv_inv]
    rw [hpre, Measure.addHaar_smul, smul_apply, smul_eq_mul, inv_pow, abs_inv,
      abs_of_nonneg (pow_nonneg hr.le _)]
  rw [hsmul]
  exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _

private lemma continuous_finset_sum_aux {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_prod_aux {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
      ext x; exact Finset.prod_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self _ _)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum_aux {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω => ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (integrable_zero Ω ℝ μ)
  | insert a s ha ih =>
    have h1 : (fun ω => ∑ i ∈ insert a s, f i ω) = fun ω => f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun ω => ∑ i ∈ insert a s, f i ω) = fun ω => f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [h1, Finset.sum_insert ha, integral_add (hf a (Finset.mem_insert_self _ _))
      (integrable_finset_sum_aux s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-! ### 1. Basic rescaling and evaluation identities -/

lemma continuous_eval_field (f : RealTest) : Continuous (fun ξ : TemperedField => ξ f) :=
  continuous_eval_const f

lemma scaleFieldMap_apply (r : ℝ) (hr : 0 < r) (s : ℝ) (ξ : TemperedField) (f : RealTest) :
    scaleFieldMap r hr s ξ f = s⁻¹ * ξ (dilateTest r hr f) :=
  rfl

lemma fieldMean_rescaled (μ : FieldLaw) (r : ℝ) (hr : 0 < r) (s : ℝ) (f : RealTest) :
    fieldMean (rescaledFieldLaw μ r hr s) f = s⁻¹ * fieldMean μ (dilateTest r hr f) := by
  unfold fieldMean rescaledFieldLaw
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map (scaleFieldMap r hr s).continuous.measurable.aemeasurable
      (continuous_eval_field f).aestronglyMeasurable]
  simp only [scaleFieldMap_apply, integral_const_mul]

lemma memLp_rescaled {μ : FieldLaw} {r : ℝ} (hr : 0 < r) {s : ℝ} {p : ENNReal} {f : RealTest}
    (h : MemLp (fun ξ : TemperedField => ξ (dilateTest r hr f)) p μ.toMeasure) :
    MemLp (fun ξ : TemperedField => ξ f) p (rescaledFieldLaw μ r hr s).toMeasure := by
  unfold rescaledFieldLaw
  rw [ProbabilityMeasure.toMeasure_map]
  refine (memLp_map_measure_iff (continuous_eval_field f).aestronglyMeasurable
    (scaleFieldMap r hr s).continuous.measurable.aemeasurable).mpr ?_
  simpa [Function.comp_def, scaleFieldMap_apply] using h.const_mul s⁻¹

lemma fieldCov_rescaled {μ : FieldLaw} (hmean : ∀ f : RealTest, fieldMean μ f = 0)
    (r : ℝ) (hr : 0 < r) (s : ℝ) (f h : RealTest) :
    fieldCov (rescaledFieldLaw μ r hr s) f h =
      s⁻¹ ^ 2 * fieldCov μ (dilateTest r hr f) (dilateTest r hr h) := by
  unfold fieldCov
  simp only [fieldMean_rescaled, hmean, mul_zero, sub_zero]
  unfold rescaledFieldLaw
  rw [ProbabilityMeasure.toMeasure_map]
  have hmeas : AEStronglyMeasurable (fun ξ : TemperedField => ξ f * ξ h)
      (Measure.map (scaleFieldMap r hr s) μ.toMeasure) :=
    ((continuous_eval_field f).mul (continuous_eval_field h)).aestronglyMeasurable
  rw [integral_map (scaleFieldMap r hr s).continuous.measurable.aemeasurable hmeas]
  have hfn : (fun ξ : TemperedField =>
      scaleFieldMap r hr s ξ f * scaleFieldMap r hr s ξ h) =
      fun ξ => s⁻¹ ^ 2 * (ξ (dilateTest r hr f) * ξ (dilateTest r hr h)) := by
    ext ξ; simp only [scaleFieldMap_apply]; ring
  rw [hfn, integral_const_mul]

lemma fieldVar_rescaled {μ : FieldLaw} (hmean : ∀ f : RealTest, fieldMean μ f = 0)
    (r : ℝ) (hr : 0 < r) (s : ℝ) (f : RealTest) :
    fieldVar (rescaledFieldLaw μ r hr s) f = s⁻¹ ^ 2 * fieldVar μ (dilateTest r hr f) :=
  fieldCov_rescaled hmean r hr s f f

lemma fieldFourthCumulant_rescaled {μ : FieldLaw} (hmean : ∀ f : RealTest, fieldMean μ f = 0)
    (r : ℝ) (hr : 0 < r) (s : ℝ) (f₁ f₂ f₃ f₄ : RealTest) :
    fieldFourthCumulant (rescaledFieldLaw μ r hr s) f₁ f₂ f₃ f₄ =
      s⁻¹ ^ 4 * fieldFourthCumulant μ (dilateTest r hr f₁) (dilateTest r hr f₂)
        (dilateTest r hr f₃) (dilateTest r hr f₄) := by
  unfold fieldFourthCumulant
  simp only [fieldMean_rescaled, hmean, mul_zero, sub_zero, fieldCov_rescaled hmean]
  have h4 : (∫ ξ : TemperedField, ξ f₁ * ξ f₂ * ξ f₃ * ξ f₄
      ∂(rescaledFieldLaw μ r hr s).toMeasure) =
      s⁻¹ ^ 4 * ∫ ξ : TemperedField,
        ξ (dilateTest r hr f₁) * ξ (dilateTest r hr f₂) *
        ξ (dilateTest r hr f₃) * ξ (dilateTest r hr f₄) ∂μ.toMeasure := by
    unfold rescaledFieldLaw
    rw [ProbabilityMeasure.toMeasure_map]
    have hmeas : AEStronglyMeasurable (fun ξ : TemperedField => ξ f₁ * ξ f₂ * ξ f₃ * ξ f₄)
        (Measure.map (scaleFieldMap r hr s) μ.toMeasure) :=
      ((((continuous_eval_field f₁).mul (continuous_eval_field f₂)).mul
        (continuous_eval_field f₃)).mul (continuous_eval_field f₄)).aestronglyMeasurable
    rw [integral_map (scaleFieldMap r hr s).continuous.measurable.aemeasurable hmeas]
    have hfn : (fun ξ : TemperedField =>
        scaleFieldMap r hr s ξ f₁ * scaleFieldMap r hr s ξ f₂ *
        scaleFieldMap r hr s ξ f₃ * scaleFieldMap r hr s ξ f₄) =
        fun ξ => s⁻¹ ^ 4 * (ξ (dilateTest r hr f₁) * ξ (dilateTest r hr f₂) *
          ξ (dilateTest r hr f₃) * ξ (dilateTest r hr f₄)) := by
      ext ξ; simp only [scaleFieldMap_apply]; ring
    rw [hfn, integral_const_mul]
  rw [h4]
  ring

lemma dilateTest_dilateTest (r : ℝ) (hr : 0 < r) (d : ℝ) (hd : 0 < d) (f : RealTest) :
    dilateTest r hr (dilateTest d hd f) = dilateTest (r * d) (mul_pos hr hd) f := by
  ext x
  simp only [dilateTest_apply, smul_smul, ← mul_assoc, ← Real.mul_rpow hr.le hd.le, mul_inv]
  rw [mul_comm d⁻¹ r⁻¹]

lemma dilateTest_nonneg {r : ℝ} (hr : 0 < r) {f : RealTest} (hf : ∀ x, 0 ≤ f x) (x : E3) :
    0 ≤ dilateTest r hr f x := by
  rw [dilateTest_apply]
  exact mul_nonneg (Real.rpow_nonneg hr.le _) (hf _)

lemma dilateTest_integral {r : ℝ} (hr : 0 < r) (f : RealTest) :
    ∫ x : E3, dilateTest r hr f x = ∫ x : E3, f x := by
  have h1 : (fun x : E3 => dilateTest r hr f x) = fun x => r ^ (-3 : ℝ) * f (r⁻¹ • x) := by
    ext x; exact dilateTest_apply r hr f x
  rw [h1, integral_const_mul, Measure.integral_comp_smul]
  have hdim : Module.finrank ℝ E3 = 3 := by simp [E3]
  rw [hdim, inv_pow, inv_inv, smul_eq_mul, abs_of_nonneg (pow_nonneg hr.le 3), ← mul_assoc,
    ← Real.rpow_natCast r 3, ← Real.rpow_add hr]
  norm_num

lemma dilateTest_hasCompactSupport {r : ℝ} (hr : 0 < r) {f : RealTest}
    (hf : HasCompactSupport (f : E3 → ℝ)) :
    HasCompactSupport (dilateTest r hr f : E3 → ℝ) := by
  obtain ⟨R, hR⟩ := hf.isCompact.isBounded.subset_closedBall (0 : E3)
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : E3) (r * max R 0)) fun x hx => ?_
  rw [Function.mem_support, dilateTest_apply] at hx
  have hfx : f (r⁻¹ • x) ≠ 0 := fun h => hx (by rw [h, mul_zero])
  have hmem : r⁻¹ • x ∈ Metric.closedBall (0 : E3) R := hR (subset_tsupport _ hfx)
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)] at hmem
  rw [Metric.mem_closedBall, dist_zero_right]
  have h1 := mul_le_mul_of_nonneg_left (hmem.trans (le_max_left R 0)) hr.le
  rwa [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at h1

lemma dilateTest_isProfile {r : ℝ} (hr : 0 < r) {f : RealTest} (hf : IsProfile f) :
    IsProfile (dilateTest r hr f) :=
  ⟨dilateTest_hasCompactSupport hr hf.1, dilateTest_nonneg hr hf.2.1,
    (dilateTest_integral hr f).trans hf.2.2⟩

lemma dilateTest_tsupport_cube {r K : ℝ} (hr : 0 < r) {f : RealTest}
    (hf : tsupport (f : E3 → ℝ) ⊆ cube K) :
    tsupport (dilateTest r hr f : E3 → ℝ) ⊆ cube (r * K) := by
  refine closure_minimal (fun x hx => ?_) (cube_isClosed (r * K))
  rw [Function.mem_support, dilateTest_apply] at hx
  have hfx : f (r⁻¹ • x) ≠ 0 := fun h => hx (by rw [h, mul_zero])
  have hmem : supNorm (r⁻¹ • x) ≤ K := hf (subset_tsupport _ hfx)
  have hsup : supNorm (r⁻¹ • x) = r⁻¹ * supNorm x := by
    unfold supNorm
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hr.le)]
    rw [mul_max_of_nonneg _ _ (inv_nonneg.mpr hr.le), mul_max_of_nonneg _ _ (inv_nonneg.mpr hr.le)]
  rw [hsup] at hmem
  show supNorm x ≤ r * K
  have h1 := mul_le_mul_of_nonneg_left hmem hr.le
  rwa [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at h1

lemma double_integral_dilate (G : E3 → ℝ) (r : ℝ) (hr : 0 < r) (f h : RealTest) :
    ∫ x : E3, ∫ y : E3, dilateTest r hr f x * dilateTest r hr h y * G (x - y) =
      ∫ u : E3, ∫ v : E3, f u * h v * G (r • (u - v)) := by
  have hdim : Module.finrank ℝ E3 = 3 := by simp [E3]
  have hr3 : r ^ (-3 : ℝ) * r ^ (3 : ℕ) = 1 := by
    rw [← Real.rpow_natCast r 3, ← Real.rpow_add hr]; norm_num
  have hchange : ∀ (F : E3 → ℝ), (∫ x : E3, F x) = r ^ 3 * ∫ u : E3, F (r • u) := fun F => by
    have h1 := Measure.integral_comp_smul (volume : Measure E3) F r
    rw [hdim, smul_eq_mul, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hr.le 3))] at h1
    rw [h1, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 hr.ne'), one_mul]
  rw [hchange]
  conv_lhs =>
    arg 2; arg 2; ext u
    rw [hchange]
  simp only [dilateTest_apply, smul_smul, inv_mul_cancel₀ hr.ne', one_smul, ← smul_sub]
  rw [integral_const_mul]
  have hpull : ∀ u : E3,
      (∫ v : E3, r ^ (-3 : ℝ) * f u * (r ^ (-3 : ℝ) * h v) * G (r • (u - v))) =
      r ^ (-3 : ℝ) * r ^ (-3 : ℝ) * ∫ v : E3, f u * h v * G (r • (u - v)) := fun u => by
    rw [← integral_const_mul]
    congr 1; ext v; ring
  simp_rw [hpull, integral_const_mul]
  calc r ^ 3 * (r ^ 3 * (r ^ (-3 : ℝ) * r ^ (-3 : ℝ) *
          ∫ u : E3, ∫ v : E3, f u * h v * G (r • (u - v))))
      = (r ^ (-3 : ℝ) * r ^ 3) * (r ^ (-3 : ℝ) * r ^ 3) *
          ∫ u : E3, ∫ v : E3, f u * h v * G (r • (u - v)) := by ring
    _ = ∫ u : E3, ∫ v : E3, f u * h v * G (r • (u - v)) := by rw [hr3, one_mul, one_mul]

lemma rescaled_cov_eq_integral {μ : FieldLaw} {G : E3 → ℝ}
    (hmean : ∀ f : RealTest, fieldMean μ f = 0)
    (hrep : RepresentsCovDensity μ G)
    (r : ℝ) (hr : 0 < r) (s : ℝ) (_hs : 0 < s) (f h : RealTest) :
    fieldCov (rescaledFieldLaw μ r hr s) f h =
      ∫ u : E3, ∫ v : E3, f u * h v * (G (r • (u - v)) / s ^ 2) := by
  rw [fieldCov_rescaled hmean r hr s f h, hrep.2, double_integral_dilate G r hr f h]
  rw [← integral_const_mul]
  congr 1; ext u
  rw [← integral_const_mul]
  congr 1; ext v
  rw [inv_pow, div_eq_inv_mul]; ring

lemma cubeAverage_rescaled (G : E3 → ℝ) (r : ℝ) (hr : 0 < r) (a d : ℝ) (hd : 0 < d) :
    cubeAverage (fun x => G (r • x) / a) d = cubeAverage G (r * d) / a := by
  unfold cubeAverage
  have hdim : Module.finrank ℝ E3 = 3 := by simp [E3]
  have hset : (fun x : E3 => r • x) ⁻¹' cube (r * d) = cube d := by
    ext x
    change supNorm (r • x) ≤ r * d ↔ supNorm x ≤ d
    have hsup : supNorm (r • x) = r * supNorm x := by
      unfold supNorm
      simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hr.le]
      rw [mul_max_of_nonneg _ _ hr.le, mul_max_of_nonneg _ _ hr.le]
    rw [hsup]
    exact mul_le_mul_iff_right₀ hr
  have hint : ∫ x in cube d, G (r • x) = r ^ (-3 : ℝ) * ∫ y in cube (r * d), G y := by
    have h1 := Measure.integral_comp_smul (volume : Measure E3)
      ((cube (r * d)).indicator G) r
    rw [hdim, smul_eq_mul, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hr.le 3))] at h1
    have hlhs : (fun x : E3 => (cube (r * d)).indicator G (r • x)) =
        (cube d).indicator (fun x => G (r • x)) := by
      ext x
      by_cases hx : x ∈ cube d
      · have hrx : r • x ∈ cube (r * d) := by rwa [← hset] at hx
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hrx]
      · have hrx : r • x ∉ cube (r * d) := by rwa [← hset] at hx
        rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hrx]
    rw [hlhs, integral_indicator (cube_measurableSet d),
      integral_indicator (cube_measurableSet (r * d))] at h1
    rw [h1]
    congr 1
    rw [Real.rpow_neg hr.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [integral_div, hint, Real.mul_rpow hr.le hd.le]
  ring

/-! ### 2. Pointwise a.e. rescaled kernel bound and `L¹ + L²` variance bound -/

lemma rescaled_kernel_bound (S : Phi4Setup) (st1 : Step1Result S) :
    ∃ C_ker : ℝ, 0 < C_ker ∧ ∀ (r : ℝ) (hr : 0 < r),
      ∀ᵐ z : E3 ∂volume,
        0 ≤ st1.G (r • z) / cubeAverage st1.G r ∧
        (‖z‖ ≤ 1 → st1.G (r • z) / cubeAverage st1.G r ≤ C_ker * ‖z‖ ^ (-(3 / 2 : ℝ))) ∧
        (1 ≤ ‖z‖ → st1.G (r • z) / cubeAverage st1.G r ≤ C_ker / ‖z‖) := by
  obtain ⟨cG, CG, hcG, hCG, hGcomp⟩ := st1.hG_comp
  obtain ⟨cr, Cr, hcr, hCr, hrough⟩ := st1.hrough
  refine ⟨max (CG * Cr) (CG / cr), lt_of_lt_of_le (by positivity) (le_max_left _ _), fun r hr => ?_⟩
  have hAr : 0 < cubeAverage st1.G r := st1.hA_pos r hr
  have hqmp : QuasiMeasurePreserving (fun z : E3 => r • z) volume volume :=
    quasiMeasurePreserving_smul_E3 hr
  have hcomp_r : ∀ᵐ z : E3 ∂volume,
      cG * cubeAverage st1.G ‖r • z‖ ≤ st1.G (r • z) ∧
      st1.G (r • z) ≤ CG * cubeAverage st1.G ‖r • z‖ :=
    hqmp.ae hGcomp
  have hnn_r : ∀ᵐ z : E3 ∂volume, 0 ≤ st1.G (r • z) := hqmp.ae st1.hG_nonneg_ae
  have hnz : ∀ᵐ z : E3 ∂volume, z ≠ 0 := by
    rw [ae_iff]; simp
  filter_upwards [hcomp_r, hnn_r, hnz] with z hcomp hnn hz0
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hnorm_rz : ‖r • z‖ = r * ‖z‖ := by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
  refine ⟨div_nonneg hnn hAr.le, ?_, ?_⟩
  · intro hz1
    have hru := (hrough (r * ‖z‖) r (mul_pos hr hzn) (by nlinarith)).2
    have hA_le : cubeAverage st1.G (r * ‖z‖) / cubeAverage st1.G r ≤
        Cr * ‖z‖ ^ (-(3 / 2 : ℝ)) := by
      refine hru.trans_eq ?_
      congr 1
      have hdiv : r / (r * ‖z‖) = ‖z‖⁻¹ := by field_simp
      rw [hdiv, Real.inv_rpow hzn.le, Real.rpow_neg hzn.le]
    calc st1.G (r • z) / cubeAverage st1.G r
        ≤ CG * cubeAverage st1.G (r * ‖z‖) / cubeAverage st1.G r := by
          rw [← hnorm_rz]; exact div_le_div_of_nonneg_right hcomp.2 hAr.le
      _ = CG * (cubeAverage st1.G (r * ‖z‖) / cubeAverage st1.G r) := by ring
      _ ≤ CG * (Cr * ‖z‖ ^ (-(3 / 2 : ℝ))) := mul_le_mul_of_nonneg_left hA_le hCG.le
      _ = (CG * Cr) * ‖z‖ ^ (-(3 / 2 : ℝ)) := by ring
      _ ≤ max (CG * Cr) (CG / cr) * ‖z‖ ^ (-(3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hzn.le _)
  · intro hz1
    have hrl := (hrough r (r * ‖z‖) hr (by nlinarith)).1
    have hArz : 0 < cubeAverage st1.G (r * ‖z‖) := st1.hA_pos (r * ‖z‖) (mul_pos hr hzn)
    have hdiv : (r * ‖z‖) / r = ‖z‖ := by field_simp
    rw [hdiv] at hrl
    have hA_le : cubeAverage st1.G (r * ‖z‖) / cubeAverage st1.G r ≤ cr⁻¹ / ‖z‖ := by
      have h1 : cr * ‖z‖ * cubeAverage st1.G (r * ‖z‖) ≤ cubeAverage st1.G r :=
        (le_div_iff₀ hArz).mp hrl
      rw [div_le_iff₀ hAr]
      have h2 : cr⁻¹ / ‖z‖ * cubeAverage st1.G r = cubeAverage st1.G r / (cr * ‖z‖) := by
        field_simp
      rw [h2, le_div_iff₀ (mul_pos hcr hzn)]
      linarith
    calc st1.G (r • z) / cubeAverage st1.G r
        ≤ CG * cubeAverage st1.G (r * ‖z‖) / cubeAverage st1.G r := by
          rw [← hnorm_rz]; exact div_le_div_of_nonneg_right hcomp.2 hAr.le
      _ = CG * (cubeAverage st1.G (r * ‖z‖) / cubeAverage st1.G r) := by ring
      _ ≤ CG * (cr⁻¹ / ‖z‖) := mul_le_mul_of_nonneg_left hA_le hCG.le
      _ = (CG / cr) / ‖z‖ := by ring
      _ ≤ max (CG * Cr) (CG / cr) / ‖z‖ :=
          div_le_div_of_nonneg_right (le_max_right _ _) hzn.le

/-- Uniform `L¹ + L²` variance bound for `X_r / √A(r)` (`r ≥ 1`) on all Schwartz tests. -/
theorem rescaled_variance_L1_L2_bound_A
    (S : Phi4Setup) (st1 : Step1Result S) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℝ) (hr : 1 ≤ r) (f : RealTest),
      fieldVar (rescaledFieldLaw S.criticalLaw r (lt_of_lt_of_le zero_lt_one hr)
          (Real.sqrt (cubeAverage st1.G r))) f ≤
        C * ((∫ x : E3, |f x|) ^ 2 + ∫ x : E3, (f x) ^ 2) := by
  obtain ⟨C_ker, hC_ker, hker⟩ := rescaled_kernel_bound S st1
  let h_sing : E3 → ℝ := (Metric.closedBall (0 : E3) 1).indicator (fun z => ‖z‖ ^ (-(3 / 2 : ℝ)))
  have hh_sing_int : Integrable h_sing volume := by
    rw [integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
    exact integrableOn_norm_rpow_closedBall (by norm_num) (by norm_num) zero_lt_one
  have hh_sing_nn : ∀ z, 0 ≤ h_sing z := fun z =>
    Set.indicator_nonneg (fun y _ => Real.rpow_nonneg (norm_nonneg y) _) z
  let I₁ : ℝ := ∫ z : E3, h_sing z
  have hI₁_nn : 0 ≤ I₁ := integral_nonneg hh_sing_nn
  refine ⟨C_ker * (1 + I₁), by positivity, fun r hr f => ?_⟩
  have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hAr : 0 < cubeAverage st1.G r := st1.hA_pos r hrpos
  have hsq : Real.sqrt (cubeAverage st1.G r) ^ 2 = cubeAverage st1.G r :=
    Real.sq_sqrt hAr.le
  unfold fieldVar
  rw [rescaled_cov_eq_integral st1.hmean_zero st1.hrep r hrpos
    (Real.sqrt (cubeAverage st1.G r)) (Real.sqrt_pos.mpr hAr) f f]
  simp_rw [hsq]
  let G_r (z : E3) : ℝ := st1.G (r • z) / cubeAverage st1.G r
  have hG_r_meas : AEStronglyMeasurable G_r volume :=
    (st1.hrep.1.aestronglyMeasurable.comp_quasiMeasurePreserving (quasiMeasurePreserving_smul_E3 hrpos)).mul_const _
  have hG_r_dom : ∀ᵐ z : E3 ∂volume, 0 ≤ G_r z ∧ G_r z ≤ C_ker * (1 + h_sing z) := by
    filter_upwards [hker r hrpos] with z ⟨hnn, hlo, hhi⟩
    refine ⟨hnn, ?_⟩
    by_cases hz : ‖z‖ ≤ 1
    · have hmem : z ∈ Metric.closedBall (0 : E3) 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      dsimp [h_sing]
      rw [Set.indicator_of_mem hmem]
      calc G_r z ≤ C_ker * ‖z‖ ^ (-(3 / 2 : ℝ)) := hlo hz
        _ ≤ C_ker * (1 + ‖z‖ ^ (-(3 / 2 : ℝ))) := by nlinarith
    · push Not at hz
      have hdiv : C_ker / ‖z‖ ≤ C_ker := div_le_self hC_ker.le hz.le
      calc G_r z ≤ C_ker / ‖z‖ := hhi hz.le
        _ ≤ C_ker := hdiv
        _ ≤ C_ker * (1 + h_sing z) := by nlinarith [hh_sing_nn z]
  have hf_int : Integrable (fun x : E3 => |f x|) volume := f.integrable.abs
  have hf2_int : Integrable (fun x : E3 => (f x) ^ 2) volume := realTest_integrable_sq f
  let Mf : ℝ := ‖f.toBoundedContinuousFunction‖
  have hMf : ∀ x : E3, |f x| ≤ Mf := fun x => by
    simpa [Real.norm_eq_abs, Mf] using f.toBoundedContinuousFunction.norm_coe_le_norm x
  have hprod_sing : Integrable (fun p : E3 × E3 => (f p.2) ^ 2 * h_sing (p.1 - p.2))
      (volume.prod volume) := by
    have hmp : MeasurePreserving (fun p : E3 × E3 => (p.1 - p.2, p.2))
        (volume.prod volume) (volume.prod volume) :=
      MeasureTheory.measurePreserving_sub_prod volume volume
    have hbase : Integrable (fun q : E3 × E3 => (f q.2) ^ 2 * h_sing q.1) (volume.prod volume) := by
      have h := hh_sing_int.mul_prod hf2_int
      exact h.congr (Eventually.of_forall fun q => by simp [mul_comm])
    exact (hmp.integrable_comp_of_integrable hbase).congr (Eventually.of_forall fun _ => rfl)
  -- For each x, bound |∫ y, f x * f y * G_r (x - y)|
  have hinner_abs : ∀ x : E3,
      |∫ y : E3, f x * f y * G_r (x - y)| ≤
        C_ker * (|f x| * (∫ y : E3, |f y|) +
          (1 / 2 : ℝ) * (f x) ^ 2 * I₁ +
          (1 / 2 : ℝ) * ∫ y : E3, (f y) ^ 2 * h_sing (x - y)) := by
    intro x
    have hdom_y : ∀ᵐ y : E3 ∂volume,
        |f x * f y * G_r (x - y)| ≤
          C_ker * (|f x| * |f y| + (1 / 2 : ℝ) * (f x) ^ 2 * h_sing (x - y) +
            (1 / 2 : ℝ) * (f y) ^ 2 * h_sing (x - y)) := by
      filter_upwards [(Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae hG_r_dom] with y ⟨hnn, hle⟩
      rw [abs_mul, abs_mul, abs_of_nonneg hnn]
      have hxy : |f x| * |f y| ≤ (1 / 2 : ℝ) * ((f x) ^ 2 + (f y) ^ 2) := by
        have : 0 ≤ (|f x| - |f y|) ^ 2 := sq_nonneg _
        nlinarith [sq_abs (f x), sq_abs (f y)]
      calc |f x| * |f y| * G_r (x - y)
          ≤ |f x| * |f y| * (C_ker * (1 + h_sing (x - y))) :=
            mul_le_mul_of_nonneg_left hle (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = C_ker * (|f x| * |f y| + |f x| * |f y| * h_sing (x - y)) := by ring
        _ ≤ C_ker * (|f x| * |f y| + (1 / 2 : ℝ) * ((f x) ^ 2 + (f y) ^ 2) * h_sing (x - y)) := by
            gcongr; exact hh_sing_nn (x - y)
        _ = C_ker * (|f x| * |f y| + (1 / 2 : ℝ) * (f x) ^ 2 * h_sing (x - y) +
              (1 / 2 : ℝ) * (f y) ^ 2 * h_sing (x - y)) := by ring
    have hshift_sing : Integrable (fun y : E3 => h_sing (x - y)) volume :=
      (Measure.measurePreserving_sub_left volume x).integrable_comp_of_integrable hh_sing_int
    have hshift_sing_eq : ∫ y : E3, h_sing (x - y) = I₁ :=
      integral_sub_left_eq_self h_sing volume x
    have hfy2_sing_int : Integrable (fun y : E3 => (f y) ^ 2 * h_sing (x - y)) volume := by
      refine (hshift_sing.const_mul (Mf ^ 2)).mono'
        ((f.continuous.pow 2).aestronglyMeasurable.mul hshift_sing.aestronglyMeasurable)
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (hh_sing_nn _)]
      refine mul_le_mul_of_nonneg_right ?_ (hh_sing_nn _)
      rw [← sq_abs (f y)]; exact pow_le_pow_left₀ (abs_nonneg _) (hMf y) 2
    have h1_int : Integrable (fun y : E3 => |f x| * |f y|) volume := hf_int.const_mul |f x|
    have h2_int : Integrable (fun y : E3 => (1 / 2 : ℝ) * (f x) ^ 2 * h_sing (x - y)) volume :=
      hshift_sing.const_mul ((1 / 2 : ℝ) * (f x) ^ 2)
    have h3_int : Integrable (fun y : E3 => (1 / 2 : ℝ) * (f y) ^ 2 * h_sing (x - y)) volume := by
      simpa [mul_assoc] using hfy2_sing_int.const_mul (1 / 2 : ℝ)
    have hrhs_int : Integrable (fun y : E3 =>
        C_ker * (|f x| * |f y| + (1 / 2 : ℝ) * (f x) ^ 2 * h_sing (x - y) +
          (1 / 2 : ℝ) * (f y) ^ 2 * h_sing (x - y))) volume :=
      ((h1_int.add h2_int).add h3_int).const_mul C_ker
    have hG_xy_meas : AEStronglyMeasurable (fun y : E3 => G_r (x - y)) volume :=
      hG_r_meas.comp_quasiMeasurePreserving (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
    have hlhs_abs_int : Integrable (fun y : E3 => |f x * f y * G_r (x - y)|) volume :=
      hrhs_int.mono' (continuous_abs.comp_aestronglyMeasurable
          ((continuous_const.mul f.continuous).aestronglyMeasurable.mul hG_xy_meas))
        (hdom_y.mono fun y hy => by simpa [Real.norm_eq_abs, abs_abs] using hy)
    calc |∫ y : E3, f x * f y * G_r (x - y)|
        ≤ ∫ y : E3, |f x * f y * G_r (x - y)| := abs_integral_le_integral_abs
      _ ≤ ∫ y : E3, C_ker * (|f x| * |f y| + (1 / 2 : ℝ) * (f x) ^ 2 * h_sing (x - y) +
            (1 / 2 : ℝ) * (f y) ^ 2 * h_sing (x - y)) :=
          integral_mono_ae hlhs_abs_int hrhs_int hdom_y
      _ = C_ker * (|f x| * (∫ y : E3, |f y|) + (1 / 2 : ℝ) * (f x) ^ 2 * I₁ +
            (1 / 2 : ℝ) * ∫ y : E3, (f y) ^ 2 * h_sing (x - y)) := by
          rw [integral_const_mul]
          congr 1
          have ha1 := integral_add (h1_int.add h2_int) h3_int
          have ha2 := integral_add h1_int h2_int
          dsimp only [Pi.add_apply] at ha1 ha2
          rw [ha1, ha2, integral_const_mul, integral_const_mul, hshift_sing_eq]
          have : (∫ y : E3, (1 / 2 : ℝ) * (f y) ^ 2 * h_sing (x - y)) =
              (1 / 2 : ℝ) * ∫ y : E3, (f y) ^ 2 * h_sing (x - y) := by
            rw [← integral_const_mul]; congr 1; ext y; ring
          rw [this]
  have ho1_int : Integrable (fun x : E3 => |f x| * ∫ y : E3, |f y|) volume := hf_int.mul_const _
  have ho2_int : Integrable (fun x : E3 => (1 / 2 : ℝ) * (f x) ^ 2 * I₁) volume := by
    simpa [mul_assoc] using (hf2_int.mul_const I₁).const_mul (1 / 2 : ℝ)
  have ho3_int : Integrable (fun x : E3 => (1 / 2 : ℝ) * ∫ y : E3, (f y) ^ 2 * h_sing (x - y)) volume :=
    (hprod_sing.integral_prod_left).const_mul (1 / 2 : ℝ)
  have houter_rhs_int : Integrable (fun x : E3 =>
      C_ker * (|f x| * (∫ y : E3, |f y|) + (1 / 2 : ℝ) * (f x) ^ 2 * I₁ +
        (1 / 2 : ℝ) * ∫ y : E3, (f y) ^ 2 * h_sing (x - y))) volume :=
    ((ho1_int.add ho2_int).add ho3_int).const_mul C_ker
  have houter_lhs_int : Integrable (fun x : E3 => ∫ y : E3, f x * f y * G_r (x - y)) volume := by
    have hsub_qmp : QuasiMeasurePreserving (fun p : E3 × E3 => p.1 - p.2)
        (volume.prod volume) volume :=
      Measure.quasiMeasurePreserving_fst.comp
        (MeasureTheory.measurePreserving_sub_prod volume volume).quasiMeasurePreserving
    have hprod_Gr : AEStronglyMeasurable (fun p : E3 × E3 => f p.1 * f p.2 * G_r (p.1 - p.2))
        (volume.prod volume) :=
      (((f.continuous.comp continuous_fst).aestronglyMeasurable.mul
        (f.continuous.comp continuous_snd).aestronglyMeasurable).mul
        (hG_r_meas.comp_quasiMeasurePreserving hsub_qmp))
    refine houter_rhs_int.mono' hprod_Gr.integral_prod_right' (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact hinner_abs x
  have hswap : ∫ x : E3, ∫ y : E3, (f y) ^ 2 * h_sing (x - y) = I₁ * ∫ y : E3, (f y) ^ 2 := by
    rw [integral_integral_swap hprod_sing]
    have h1 : ∀ y : E3, (∫ x : E3, (f y) ^ 2 * h_sing (x - y)) = (f y) ^ 2 * I₁ := fun y => by
      rw [integral_const_mul, integral_sub_right_eq_self]
    simp_rw [h1, integral_mul_const]
    ring
  calc ∫ x : E3, ∫ y : E3, f x * f y * G_r (x - y)
      ≤ ∫ x : E3, C_ker * (|f x| * (∫ y : E3, |f y|) + (1 / 2 : ℝ) * (f x) ^ 2 * I₁ +
          (1 / 2 : ℝ) * ∫ y : E3, (f y) ^ 2 * h_sing (x - y)) :=
        integral_mono houter_lhs_int houter_rhs_int (fun x => (le_abs_self _).trans (hinner_abs x))
    _ = C_ker * ((∫ x : E3, |f x|) ^ 2 + I₁ * ∫ x : E3, (f x) ^ 2) := by
        rw [integral_const_mul]
        congr 1
        have ha1 := integral_add (ho1_int.add ho2_int) ho3_int
        have ha2 := integral_add ho1_int ho2_int
        dsimp only [Pi.add_apply] at ha1 ha2
        rw [ha1, ha2, integral_mul_const, integral_const_mul, hswap]
        have hmid : (∫ x : E3, (1 / 2 : ℝ) * (f x) ^ 2 * I₁) = (1 / 2 : ℝ) * I₁ * ∫ x : E3, (f x) ^ 2 := by
          rw [integral_mul_const, integral_const_mul]; ring
        rw [hmid]; ring
    _ ≤ C_ker * (1 + I₁) * ((∫ x : E3, |f x|) ^ 2 + ∫ x : E3, (f x) ^ 2) := by
        have h1 : 0 ≤ (∫ x : E3, |f x|) ^ 2 := sq_nonneg _
        have h2 : 0 ≤ ∫ x : E3, (f x) ^ 2 := integral_nonneg fun x => sq_nonneg (f x)
        have h3 : 0 ≤ I₁ * (∫ x : E3, |f x|) ^ 2 := mul_nonneg hI₁_nn h1
        nlinarith [mul_nonneg hC_ker.le (add_nonneg h3 h2)]

/-! ### 3. Tightness and subsequential compactness via `minlos_variance` -/

/-- Tightness of `{X_r / √V_r : r ≥ 1}` on `TemperedField` (Theorem 1 tightness part). -/
theorem rescaled_tight_V
    (S : Phi4Setup) (_hG : Goel287Inputs S) (hStd : StandardAnalysisInputs)
    (st1 : Step1Result S) (fStar : RealTest) (hfStar : IsProfile fStar) :
    IsTightMeasureSet
      {m : Measure TemperedField |
        ∃ (r : ℝ) (hr : 1 ≤ r),
          let hpos := lt_of_lt_of_le zero_lt_one hr
          m = (rescaledFieldLaw S.criticalLaw r hpos
                (Real.sqrt (fieldVar S.criticalLaw (dilateTest r hpos fStar))) :
                Measure TemperedField)} ∧
    ∃ ν, IsAccumulationLaw S.criticalLaw
      (fun r => if hr : 0 < r then
        Real.sqrt (fieldVar S.criticalLaw (dilateTest r hr fStar)) else 1) ν := by
  obtain ⟨C_A, hCA, hbound_A⟩ := rescaled_variance_L1_L2_bound_A S st1
  obtain ⟨cV, _, hcV, _, hV⟩ := st1.hV_comp fStar hfStar
  let μ : ULift {r : ℝ // 1 ≤ r} → FieldLaw := fun r =>
    let hpos := lt_of_lt_of_le zero_lt_one r.down.2
    rescaledFieldLaw S.criticalLaw r.down.1 hpos
      (Real.sqrt (fieldVar S.criticalLaw (dilateTest r.down.1 hpos fStar)))
  have hmem : ∀ (r : ULift {r : ℝ // 1 ≤ r}) (f : RealTest),
      MemLp (fun ω : TemperedField => ω f) 2 (μ r).toMeasure :=
    fun r f => memLp_rescaled _ (st1.hmemLp 2 _)
  have hmean : ∀ (r : ULift {r : ℝ // 1 ≤ r}) (f : RealTest), fieldMean (μ r) f = 0 :=
    fun r f => by dsimp [μ]; rw [fieldMean_rescaled, st1.hmean_zero, mul_zero]
  have hvar : ∀ (r : ULift {r : ℝ // 1 ≤ r}) (f : RealTest),
      fieldVar (μ r) f ≤ (C_A / cV) * ((∫ x : E3, |f x|) ^ 2 + ∫ x : E3, (f x) ^ 2) := by
    intro r f
    have hpos : 0 < r.down.1 := lt_of_lt_of_le zero_lt_one r.down.2
    have hAr : 0 < cubeAverage st1.G r.down.1 := st1.hA_pos r.down.1 hpos
    have hVr_ge : cV * cubeAverage st1.G r.down.1 ≤ fieldVar S.criticalLaw (dilateTest r.down.1 hpos fStar) :=
      (hV r.down.1 hpos).1
    have hVr_pos : 0 < fieldVar S.criticalLaw (dilateTest r.down.1 hpos fStar) :=
      lt_of_lt_of_le (mul_pos hcV hAr) hVr_ge
    have hratio : cubeAverage st1.G r.down.1 / fieldVar S.criticalLaw (dilateTest r.down.1 hpos fStar) ≤ cV⁻¹ := by
      rw [div_le_iff₀ hVr_pos]
      have := mul_le_mul_of_nonneg_left hVr_ge (inv_nonneg.mpr hcV.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hcV.ne', one_mul] at this
    have hvar_eq : fieldVar (μ r) f =
        (cubeAverage st1.G r.down.1 / fieldVar S.criticalLaw (dilateTest r.down.1 hpos fStar)) *
          fieldVar (rescaledFieldLaw S.criticalLaw r.down.1 hpos (Real.sqrt (cubeAverage st1.G r.down.1))) f := by
      dsimp [μ]
      rw [fieldVar_rescaled st1.hmean_zero, fieldVar_rescaled st1.hmean_zero,
        inv_pow, inv_pow, Real.sq_sqrt hVr_pos.le, Real.sq_sqrt hAr.le]
      field_simp
    have hvar_nn : 0 ≤ fieldVar (rescaledFieldLaw S.criticalLaw r.down.1 hpos (Real.sqrt (cubeAverage st1.G r.down.1))) f :=
      integral_nonneg fun ξ => mul_self_nonneg _
    calc fieldVar (μ r) f
        = (cubeAverage st1.G r.down.1 / fieldVar S.criticalLaw (dilateTest r.down.1 hpos fStar)) *
            fieldVar (rescaledFieldLaw S.criticalLaw r.down.1 hpos (Real.sqrt (cubeAverage st1.G r.down.1))) f := hvar_eq
      _ ≤ cV⁻¹ * (C_A * ((∫ x : E3, |f x|) ^ 2 + ∫ x : E3, (f x) ^ 2)) :=
          mul_le_mul hratio (hbound_A r.down.1 r.down.2 f) hvar_nn (inv_nonneg.mpr hcV.le)
      _ = (C_A / cV) * ((∫ x : E3, |f x|) ^ 2 + ∫ x : E3, (f x) ^ 2) := by ring
  obtain ⟨htight, hseq⟩ := hStd.minlos_variance μ (C_A / cV) hmem hmean hvar
  constructor
  case right =>
    let R (n : ℕ) := (n : ℝ) + 1
    have hr (n : ℕ) : 1 ≤ R n := by simp [R]
    have htop : Tendsto R atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    obtain ⟨u, ν, hu, hν⟩ := hseq (fun n => ULift.up ⟨R n, hr n⟩)
    refine ⟨ν, R ∘ u, fun n => hr _, htop.comp hu.tendsto_atTop, ?_⟩
    have hp (n : ℕ) : 0 < (R ∘ u) n := lt_of_lt_of_le zero_lt_one (hr _)
    simp only [dif_pos (hp _)]
    exact hν
  convert htight using 1
  ext m
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨r, hr, rfl⟩; exact ⟨ULift.up ⟨r, hr⟩, rfl⟩
  · rintro ⟨⟨⟨r, hr⟩⟩, rfl⟩; exact ⟨r, hr, rfl⟩

/-- Subsequential weak compactness of `{X_R / √A(R) : R ≥ 1}` (used in Step 6). -/
theorem rescaled_compact_A
    (S : Phi4Setup) (_hG : Goel287Inputs S) (hStd : StandardAnalysisInputs)
    (st1 : Step1Result S)
    (R : ℕ → ℝ) (hR : ∀ j, 1 ≤ R j) (_hRtop : Tendsto R atTop atTop) :
    ∃ (φ : ℕ → ℕ) (ν : FieldLaw),
      StrictMono φ ∧
      Tendsto
        (fun j => rescaledFieldLaw S.criticalLaw (R (φ j))
          (lt_of_lt_of_le zero_lt_one (hR (φ j)))
          (Real.sqrt (cubeAverage st1.G (R (φ j)))))
        atTop (𝓝 ν) := by
  obtain ⟨C_A, _, hbound_A⟩ := rescaled_variance_L1_L2_bound_A S st1
  let μ : ULift {r : ℝ // 1 ≤ r} → FieldLaw := fun r =>
    rescaledFieldLaw S.criticalLaw r.down.1 (lt_of_lt_of_le zero_lt_one r.down.2)
      (Real.sqrt (cubeAverage st1.G r.down.1))
  have hmem : ∀ (r : ULift {r : ℝ // 1 ≤ r}) (f : RealTest),
      MemLp (fun ω : TemperedField => ω f) 2 (μ r).toMeasure :=
    fun r f => memLp_rescaled _ (st1.hmemLp 2 _)
  have hmean : ∀ (r : ULift {r : ℝ // 1 ≤ r}) (f : RealTest), fieldMean (μ r) f = 0 :=
    fun r f => by dsimp [μ]; rw [fieldMean_rescaled, st1.hmean_zero, mul_zero]
  have hvar : ∀ (r : ULift {r : ℝ // 1 ≤ r}) (f : RealTest),
      fieldVar (μ r) f ≤ C_A * ((∫ x : E3, |f x|) ^ 2 + ∫ x : E3, (f x) ^ 2) :=
    fun r f => hbound_A r.down.1 r.down.2 f
  exact (hStd.minlos_variance μ C_A hmem hmean hvar).2
    (fun j => ULift.up ⟨R j, hR j⟩)

/-! ### 4. Uniform `L^{2p}` bounds and weak-to-moment passage along rescaled sequences -/

private lemma prod_le_sum_pow {m : ℕ} (hm : 1 ≤ m) {x : Fin m → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ∏ i : Fin m, x i ≤ ∑ i : Fin m, (x i) ^ m := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  calc ∏ i : Fin m, x i
      ≤ ∏ _ : Fin m, x i₀ := by
        gcongr with i _
        · intro j _; exact hx j
        · exact hi₀ i (Finset.mem_univ i)
    _ = (x i₀) ^ m := by simp
    _ ≤ ∑ i : Fin m, (x i) ^ m :=
        Finset.single_le_sum (f := fun i => (x i) ^ m) (fun i _ => pow_nonneg (hx i) m) (Finset.mem_univ i₀)

private lemma rescaled_even_moment_bound
    (S : Phi4Setup) (st1 : Step1Result S)
    {R s : ℕ → ℝ} (hR : ∀ j, 1 ≤ R j) (hs : ∀ j, 0 < s j)
    {B : ℝ} (hB : 0 < B) (hBA : ∀ j, cubeAverage st1.G (R j) / (s j) ^ 2 ≤ B)
    (f : RealTest) (hf : (∀ x : E3, 0 ≤ f x) ∨ HasCompactSupport (f : E3 → ℝ)) (p : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j : ℕ,
      let μj := rescaledFieldLaw S.criticalLaw (R j) (lt_of_lt_of_le zero_lt_one (hR j)) (s j)
      Integrable (fun ξ : TemperedField => (ξ f) ^ (2 * p)) μj.toMeasure ∧
      ∫ ξ : TemperedField, (ξ f) ^ (2 * p) ∂μj.toMeasure ≤ M := by
  obtain ⟨C_A, hCA, hbound_A⟩ := rescaled_variance_L1_L2_bound_A S st1
  have hnonneg : ∀ (g : RealTest), (∀ x : E3, 0 ≤ g x) →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ j : ℕ,
        let μj := rescaledFieldLaw S.criticalLaw (R j) (lt_of_lt_of_le zero_lt_one (hR j)) (s j)
        Integrable (fun ξ : TemperedField => (ξ g) ^ (2 * p)) μj.toMeasure ∧
        ∫ ξ : TemperedField, (ξ g) ^ (2 * p) ∂μj.toMeasure ≤ M := by
    intro g hg
    let V0 : ℝ := B * C_A * ((∫ x : E3, |g x|) ^ 2 + ∫ x : E3, (g x) ^ 2)
    have hV0 : 0 ≤ V0 := by
      have : 0 ≤ ∫ x : E3, (g x) ^ 2 := integral_nonneg fun x => sq_nonneg (g x)
      positivity
    refine ⟨(Nat.doubleFactorial (2 * p - 1) : ℝ) * V0 ^ p, by positivity, fun j => ?_⟩
    have hpos : 0 < R j := lt_of_lt_of_le zero_lt_one (hR j)
    have hAr : 0 < cubeAverage st1.G (R j) := st1.hA_pos (R j) hpos
    have hmem : MemLp (fun ξ : TemperedField => ξ g) (2 * p : ℕ)
        (rescaledFieldLaw S.criticalLaw (R j) hpos (s j)).toMeasure :=
      memLp_rescaled hpos (st1.hmemLp (2 * p) (dilateTest (R j) hpos g))
    have hint : Integrable (fun ξ : TemperedField => (ξ g) ^ (2 * p))
        (rescaledFieldLaw S.criticalLaw (R j) hpos (s j)).toMeasure := by
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · simp
      · have hnorm : Integrable (fun ξ : TemperedField => ‖ξ g‖ ^ (2 * p))
            (rescaledFieldLaw S.criticalLaw (R j) hpos (s j)).toMeasure :=
          hmem.integrable_norm_pow (by omega)
        refine hnorm.congr (Eventually.of_forall fun ξ => ?_)
        change ‖ξ g‖ ^ (2 * p) = (ξ g) ^ (2 * p)
        rw [Real.norm_eq_abs, pow_mul, sq_abs, ← pow_mul]
    refine ⟨hint, ?_⟩
    have heq : (∫ ξ : TemperedField, (ξ g) ^ (2 * p)
        ∂(rescaledFieldLaw S.criticalLaw (R j) hpos (s j)).toMeasure) =
        (s j)⁻¹ ^ (2 * p) * ∫ ξ : TemperedField,
          (ξ (dilateTest (R j) hpos g)) ^ (2 * p) ∂S.criticalLaw.toMeasure := by
      unfold rescaledFieldLaw
      rw [ProbabilityMeasure.toMeasure_map]
      have hmeas : AEStronglyMeasurable (fun ξ : TemperedField => (ξ g) ^ (2 * p))
          (Measure.map (scaleFieldMap (R j) hpos (s j)) S.criticalLaw.toMeasure) :=
        ((continuous_eval_field g).pow (2 * p)).aestronglyMeasurable
      rw [integral_map (scaleFieldMap (R j) hpos (s j)).continuous.measurable.aemeasurable hmeas]
      have hfn : (fun ξ : TemperedField => (scaleFieldMap (R j) hpos (s j) ξ g) ^ (2 * p)) =
          fun ξ => (s j)⁻¹ ^ (2 * p) * (ξ (dilateTest (R j) hpos g)) ^ (2 * p) := by
        ext ξ; simp only [scaleFieldMap_apply, mul_pow]
      rw [hfn, integral_const_mul]
    rw [heq]
    have hwick := st1.hwick_cont p (dilateTest (R j) hpos g) (dilateTest_nonneg hpos hg)
    have hvar_le : (s j)⁻¹ ^ 2 * fieldVar S.criticalLaw (dilateTest (R j) hpos g) ≤ V0 := by
      have hvar_eq : (s j)⁻¹ ^ 2 * fieldVar S.criticalLaw (dilateTest (R j) hpos g) =
          (cubeAverage st1.G (R j) / (s j) ^ 2) *
            fieldVar (rescaledFieldLaw S.criticalLaw (R j) hpos (Real.sqrt (cubeAverage st1.G (R j)))) g := by
        rw [fieldVar_rescaled st1.hmean_zero, inv_pow, inv_pow, Real.sq_sqrt hAr.le]
        field_simp
      have hvar_nn : 0 ≤ fieldVar (rescaledFieldLaw S.criticalLaw (R j) hpos
          (Real.sqrt (cubeAverage st1.G (R j)))) g :=
        integral_nonneg fun ξ => mul_self_nonneg _
      rw [hvar_eq]
      calc (cubeAverage st1.G (R j) / (s j) ^ 2) *
            fieldVar (rescaledFieldLaw S.criticalLaw (R j) hpos (Real.sqrt (cubeAverage st1.G (R j)))) g
          ≤ B * (C_A * ((∫ x : E3, |g x|) ^ 2 + ∫ x : E3, (g x) ^ 2)) :=
            mul_le_mul (hBA j) (hbound_A (R j) (hR j) g) hvar_nn hB.le
        _ = V0 := by ring
    calc (s j)⁻¹ ^ (2 * p) * ∫ ξ : TemperedField, (ξ (dilateTest (R j) hpos g)) ^ (2 * p)
            ∂S.criticalLaw.toMeasure
        ≤ (s j)⁻¹ ^ (2 * p) * ((Nat.doubleFactorial (2 * p - 1) : ℝ) *
            (fieldVar S.criticalLaw (dilateTest (R j) hpos g)) ^ p) :=
          mul_le_mul_of_nonneg_left hwick (pow_nonneg (inv_nonneg.mpr (hs j).le) _)
      _ = (Nat.doubleFactorial (2 * p - 1) : ℝ) *
            ((s j)⁻¹ ^ 2 * fieldVar S.criticalLaw (dilateTest (R j) hpos g)) ^ p := by
          rw [mul_pow, ← pow_mul]; ring
      _ ≤ (Nat.doubleFactorial (2 * p - 1) : ℝ) * V0 ^ p := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ hvar_le p) (Nat.cast_nonneg _)
          exact mul_nonneg (sq_nonneg _) (integral_nonneg fun ξ => mul_self_nonneg _)
  rcases hf with hnn | hsupp
  · exact hnonneg f hnn
  · obtain ⟨g₁, g₂, _, _, hg₁, hg₂, rfl⟩ := exists_smooth_nonneg_split f hsupp
    obtain ⟨M₁, hM₁0, hM₁⟩ := hnonneg g₁ hg₁
    obtain ⟨M₂, hM₂0, hM₂⟩ := hnonneg g₂ hg₂
    refine ⟨(2 : ℝ) ^ (2 * p) * (M₁ + M₂), by positivity, fun j => ?_⟩
    have hpos : 0 < R j := lt_of_lt_of_le zero_lt_one (hR j)
    let μj := rescaledFieldLaw S.criticalLaw (R j) hpos (s j)
    have hpt : ∀ ξ : TemperedField,
        (ξ (g₁ - g₂)) ^ (2 * p) ≤ (2 : ℝ) ^ (2 * p) * ((ξ g₁) ^ (2 * p) + (ξ g₂) ^ (2 * p)) := fun ξ => by
      rw [map_sub]
      have hmax : |ξ g₁ - ξ g₂| ≤ 2 * max |ξ g₁| |ξ g₂| := by
        have h1 : |ξ g₁ - ξ g₂| ≤ |ξ g₁| + |ξ g₂| := abs_sub _ _
        linarith [le_max_left |ξ g₁| |ξ g₂|, le_max_right |ξ g₁| |ξ g₂|]
      have heven : (ξ g₁ - ξ g₂) ^ (2 * p) = |ξ g₁ - ξ g₂| ^ (2 * p) := by
        rw [pow_mul, ← sq_abs, ← pow_mul]
      rw [heven]
      calc |ξ g₁ - ξ g₂| ^ (2 * p)
          ≤ (2 * max |ξ g₁| |ξ g₂|) ^ (2 * p) := pow_le_pow_left₀ (abs_nonneg _) hmax _
        _ = (2 : ℝ) ^ (2 * p) * (max |ξ g₁| |ξ g₂|) ^ (2 * p) := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ (2 * p) * ((ξ g₁) ^ (2 * p) + (ξ g₂) ^ (2 * p)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rcases le_total |ξ g₁| |ξ g₂| with hle | hle
            · rw [max_eq_right hle, pow_mul, sq_abs, ← pow_mul]
              have hnn1 : 0 ≤ (ξ g₁) ^ (2 * p) := by rw [pow_mul]; positivity
              linarith
            · rw [max_eq_left hle, pow_mul, sq_abs, ← pow_mul]
              have hnn2 : 0 ≤ (ξ g₂) ^ (2 * p) := by rw [pow_mul]; positivity
              linarith
    have hint_rhs : Integrable (fun ξ : TemperedField =>
        (2 : ℝ) ^ (2 * p) * ((ξ g₁) ^ (2 * p) + (ξ g₂) ^ (2 * p))) μj.toMeasure :=
      ((hM₁ j).1.add (hM₂ j).1).const_mul _
    have hint_lhs : Integrable (fun ξ : TemperedField => (ξ (g₁ - g₂)) ^ (2 * p)) μj.toMeasure :=
      hint_rhs.mono' ((continuous_eval_field (g₁ - g₂)).pow (2 * p)).aestronglyMeasurable
        (Eventually.of_forall fun ξ => by
          rw [Real.norm_of_nonneg (by rw [pow_mul]; positivity)]
          exact hpt ξ)
    refine ⟨hint_lhs, ?_⟩
    calc ∫ ξ : TemperedField, (ξ (g₁ - g₂)) ^ (2 * p) ∂μj.toMeasure
        ≤ ∫ ξ : TemperedField, (2 : ℝ) ^ (2 * p) * ((ξ g₁) ^ (2 * p) + (ξ g₂) ^ (2 * p)) ∂μj.toMeasure :=
          integral_mono hint_lhs hint_rhs hpt
      _ = (2 : ℝ) ^ (2 * p) *
            ((∫ ξ, (ξ g₁) ^ (2 * p) ∂μj.toMeasure) + ∫ ξ, (ξ g₂) ^ (2 * p) ∂μj.toMeasure) := by
          rw [integral_const_mul, integral_add (hM₁ j).1 (hM₂ j).1]
      _ ≤ (2 : ℝ) ^ (2 * p) * (M₁ + M₂) :=
          mul_le_mul_of_nonneg_left (add_le_add (hM₁ j).2 (hM₂ j).2) (by positivity)

lemma rescaled_poly_tendsto
    (S : Phi4Setup) (st1 : Step1Result S)
    {R s : ℕ → ℝ} (hR : ∀ j, 1 ≤ R j) (hs : ∀ j, 0 < s j)
    {B : ℝ} (hB : 0 < B) (hBA : ∀ j, cubeAverage st1.G (R j) / (s j) ^ 2 ≤ B)
    {ν : FieldLaw}
    (htend : Tendsto (fun j => rescaledFieldLaw S.criticalLaw (R j)
      (lt_of_lt_of_le zero_lt_one (hR j)) (s j)) atTop (𝓝 ν))
    (P : FieldPoly)
    (hP : ∀ k j, (∀ x : E3, 0 ≤ P.tests k j x) ∨ HasCompactSupport (P.tests k j : E3 → ℝ)) :
    Integrable P.eval ν.toMeasure ∧
    Tendsto (fun j => ∫ ξ, P.eval ξ ∂(rescaledFieldLaw S.criticalLaw (R j)
        (lt_of_lt_of_le zero_lt_one (hR j)) (s j)).toMeasure)
      atTop (𝓝 (∫ ξ, P.eval ξ ∂ν.toMeasure)) := by
  have hP_cont : Continuous P.eval := by
    unfold FieldPoly.eval
    refine continuous_finset_sum_aux Finset.univ fun k _ => continuous_const.mul ?_
    exact continuous_finset_prod_aux Finset.univ fun i _ => continuous_eval_field (P.tests k i)
  have hterm_bdd : ∀ k : Fin P.terms, ∃ M : ℝ, 0 ≤ M ∧ ∀ j : ℕ,
      let μj := rescaledFieldLaw S.criticalLaw (R j) (lt_of_lt_of_le zero_lt_one (hR j)) (s j)
      Integrable (fun ξ : TemperedField => (∏ i : Fin (P.deg k), ξ (P.tests k i)) ^ 2) μj.toMeasure ∧
      ∫ ξ : TemperedField, (∏ i : Fin (P.deg k), ξ (P.tests k i)) ^ 2 ∂μj.toMeasure ≤ M := by
    intro k
    rcases Nat.eq_zero_or_pos (P.deg k) with hd0 | hdpos
    · refine ⟨1, zero_le_one, fun j => ?_⟩
      have h1 : (fun ξ : TemperedField => (∏ i : Fin (P.deg k), ξ (P.tests k i)) ^ 2) = fun _ => 1 := by
        ext ξ
        haveI : IsEmpty (Fin (P.deg k)) := by rw [hd0]; infer_instance
        simp
      rw [h1]
      exact ⟨integrable_const 1, by simp⟩
    · have hex : ∀ i : Fin (P.deg k), ∃ M : ℝ, 0 ≤ M ∧ ∀ j : ℕ,
          let μj := rescaledFieldLaw S.criticalLaw (R j) (lt_of_lt_of_le zero_lt_one (hR j)) (s j)
          Integrable (fun ξ : TemperedField => (ξ (P.tests k i)) ^ (2 * P.deg k)) μj.toMeasure ∧
          ∫ ξ : TemperedField, (ξ (P.tests k i)) ^ (2 * P.deg k) ∂μj.toMeasure ≤ M :=
        fun i => rescaled_even_moment_bound S st1 hR hs hB hBA (P.tests k i) (hP k i) (P.deg k)
      choose M hM0 hM using hex
      refine ⟨∑ i : Fin (P.deg k), M i, Finset.sum_nonneg fun i _ => hM0 i, fun j => ?_⟩
      let μj := rescaledFieldLaw S.criticalLaw (R j) (lt_of_lt_of_le zero_lt_one (hR j)) (s j)
      have hpt : ∀ ξ : TemperedField,
          (∏ i : Fin (P.deg k), ξ (P.tests k i)) ^ 2 ≤
            ∑ i : Fin (P.deg k), (ξ (P.tests k i)) ^ (2 * P.deg k) := fun ξ => by
        rw [← Finset.prod_pow]
        have := prod_le_sum_pow hdpos (x := fun i : Fin (P.deg k) => (ξ (P.tests k i)) ^ 2)
          (fun i => sq_nonneg _)
        simpa [← pow_mul] using this
      have hint_sum : Integrable (fun ξ : TemperedField =>
          ∑ i : Fin (P.deg k), (ξ (P.tests k i)) ^ (2 * P.deg k)) μj.toMeasure :=
        integrable_finset_sum_aux Finset.univ fun i _ => (hM i j).1
      have hprod_cont : Continuous (fun ξ : TemperedField => (∏ i : Fin (P.deg k), ξ (P.tests k i)) ^ 2) :=
        (continuous_finset_prod_aux Finset.univ fun i _ => continuous_eval_field (P.tests k i)).pow 2
      have hint_lhs : Integrable (fun ξ : TemperedField =>
          (∏ i : Fin (P.deg k), ξ (P.tests k i)) ^ 2) μj.toMeasure :=
        hint_sum.mono' hprod_cont.aestronglyMeasurable
          (Eventually.of_forall fun ξ => by
            rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ξ)
      refine ⟨hint_lhs, ?_⟩
      calc ∫ ξ, (∏ i : Fin (P.deg k), ξ (P.tests k i)) ^ 2 ∂μj.toMeasure
          ≤ ∫ ξ, ∑ i : Fin (P.deg k), (ξ (P.tests k i)) ^ (2 * P.deg k) ∂μj.toMeasure :=
            integral_mono hint_lhs hint_sum hpt
        _ = ∑ i : Fin (P.deg k), ∫ ξ, (ξ (P.tests k i)) ^ (2 * P.deg k) ∂μj.toMeasure :=
            integral_finset_sum_aux Finset.univ fun i _ => (hM i j).1
        _ ≤ ∑ i : Fin (P.deg k), M i := Finset.sum_le_sum fun i _ => (hM i j).2
  choose Mk hMk0 hMk using hterm_bdd
  let Ctot : ℝ := (P.terms : ℝ) * ∑ k : Fin P.terms, (P.coeff k) ^ 2 * Mk k
  have hCtot : 0 ≤ Ctot := mul_nonneg (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (hMk0 k))
  have hL2 : ∀ j : ℕ,
      let μj := rescaledFieldLaw S.criticalLaw (R j) (lt_of_lt_of_le zero_lt_one (hR j)) (s j)
      Integrable (fun ξ : TemperedField => (P.eval ξ) ^ 2) μj.toMeasure ∧
      ∫ ξ : TemperedField, (P.eval ξ) ^ 2 ∂μj.toMeasure ≤ Ctot := by
    intro j
    let μj := rescaledFieldLaw S.criticalLaw (R j) (lt_of_lt_of_le zero_lt_one (hR j)) (s j)
    have hpt : ∀ ξ : TemperedField,
        (P.eval ξ) ^ 2 ≤ (P.terms : ℝ) * ∑ k : Fin P.terms,
          (P.coeff k) ^ 2 * (∏ i : Fin (P.deg k), ξ (P.tests k i)) ^ 2 := fun ξ => by
      unfold FieldPoly.eval
      have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun k : Fin P.terms => P.coeff k * ∏ i : Fin (P.deg k), ξ (P.tests k i))
      simpa [Finset.card_univ, Fintype.card_fin, mul_pow] using hcs
    have hint_rhs : Integrable (fun ξ : TemperedField =>
        (P.terms : ℝ) * ∑ k : Fin P.terms,
          (P.coeff k) ^ 2 * (∏ i : Fin (P.deg k), ξ (P.tests k i)) ^ 2) μj.toMeasure :=
      (integrable_finset_sum_aux Finset.univ fun k _ => (hMk k j).1.const_mul _).const_mul _
    have hint_lhs : Integrable (fun ξ : TemperedField => (P.eval ξ) ^ 2) μj.toMeasure :=
      hint_rhs.mono' (hP_cont.pow 2).aestronglyMeasurable
        (Eventually.of_forall fun ξ => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ξ)
    refine ⟨hint_lhs, ?_⟩
    calc ∫ ξ, (P.eval ξ) ^ 2 ∂μj.toMeasure
        ≤ ∫ ξ, (P.terms : ℝ) * ∑ k : Fin P.terms,
            (P.coeff k) ^ 2 * (∏ i : Fin (P.deg k), ξ (P.tests k i)) ^ 2 ∂μj.toMeasure :=
          integral_mono hint_lhs hint_rhs hpt
      _ = (P.terms : ℝ) * ∑ k : Fin P.terms,
            (P.coeff k) ^ 2 * ∫ ξ, (∏ i : Fin (P.deg k), ξ (P.tests k i)) ^ 2 ∂μj.toMeasure := by
          rw [integral_const_mul, integral_finset_sum_aux Finset.univ fun k _ => (hMk k j).1.const_mul _]
          congr 1; exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
      _ ≤ Ctot := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (hMk k j).2 (sq_nonneg _)) (Nat.cast_nonneg _)
  have hweak : ∀ Φ : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun j => ∫ ξ, Φ (P.eval ξ) ∂(rescaledFieldLaw S.criticalLaw (R j)
        (lt_of_lt_of_le zero_lt_one (hR j)) (s j)).toMeasure)
      atTop (𝓝 (∫ ξ, Φ (P.eval ξ) ∂ν.toMeasure)) := fun Φ =>
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htend)
      (Φ.compContinuous ⟨P.eval, hP_cont⟩)
  have hres := tendsto_integral_of_uniform_L2
    (μ_n := fun j => (rescaledFieldLaw S.criticalLaw (R j) (lt_of_lt_of_le zero_lt_one (hR j)) (s j)).toMeasure)
    (μ := ν.toMeasure) (X_n := fun _ => P.eval) (X := P.eval) hCtot
    (fun _ => hP_cont.measurable) hP_cont.measurable
    (fun j => (hL2 j).1) (fun j => (hL2 j).2) hweak
  exact ⟨hres.1, hres.2.2.2⟩

private lemma rescaled_mean_zero_and_L2
    (S : Phi4Setup) (st1 : Step1Result S)
    {R s : ℕ → ℝ} (hR : ∀ j, 1 ≤ R j) (hs : ∀ j, 0 < s j)
    {B : ℝ} (hB : 0 < B) (hBA : ∀ j, cubeAverage st1.G (R j) / (s j) ^ 2 ≤ B)
    {ν : FieldLaw}
    (htend : Tendsto (fun j => rescaledFieldLaw S.criticalLaw (R j)
      (lt_of_lt_of_le zero_lt_one (hR j)) (s j)) atTop (𝓝 ν)) :
    (∀ f : RealTest, fieldMean ν f = 0) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ f : RealTest,
      MemLp (fun ξ : TemperedField => ξ f) 2 ν.toMeasure ∧
      fieldVar ν f ≤ C * ((∫ x : E3, |f x|) ^ 2 + ∫ x : E3, (f x) ^ 2)) := by
  obtain ⟨C_A, hCA, hbound_A⟩ := rescaled_variance_L1_L2_bound_A S st1
  have hall : ∀ f : RealTest,
      fieldMean ν f = 0 ∧
      MemLp (fun ξ : TemperedField => ξ f) 2 ν.toMeasure ∧
      fieldVar ν f ≤ (B * C_A) * ((∫ x : E3, |f x|) ^ 2 + ∫ x : E3, (f x) ^ 2) := by
    intro f
    let Mf : ℝ := (B * C_A) * ((∫ x : E3, |f x|) ^ 2 + ∫ x : E3, (f x) ^ 2)
    have hMf0 : 0 ≤ Mf := by
      have : 0 ≤ ∫ x : E3, (f x) ^ 2 := integral_nonneg fun x => sq_nonneg (f x)
      positivity
    have hL2 : ∀ j : ℕ,
        let μj := rescaledFieldLaw S.criticalLaw (R j) (lt_of_lt_of_le zero_lt_one (hR j)) (s j)
        Integrable (fun ξ : TemperedField => (ξ f) ^ 2) μj.toMeasure ∧
        ∫ ξ : TemperedField, (ξ f) ^ 2 ∂μj.toMeasure ≤ Mf := by
      intro j
      have hpos : 0 < R j := lt_of_lt_of_le zero_lt_one (hR j)
      have hAr : 0 < cubeAverage st1.G (R j) := st1.hA_pos (R j) hpos
      have hmem : MemLp (fun ξ : TemperedField => ξ f) 2
          (rescaledFieldLaw S.criticalLaw (R j) hpos (s j)).toMeasure :=
        memLp_rescaled hpos (st1.hmemLp 2 _)
      have hint : Integrable (fun ξ : TemperedField => (ξ f) ^ 2)
          (rescaledFieldLaw S.criticalLaw (R j) hpos (s j)).toMeasure := by
        simpa [Real.norm_eq_abs, sq_abs] using hmem.integrable_sq
      refine ⟨hint, ?_⟩
      have hsq_eq : (∫ ξ : TemperedField, (ξ f) ^ 2
          ∂(rescaledFieldLaw S.criticalLaw (R j) hpos (s j)).toMeasure) =
          fieldVar (rescaledFieldLaw S.criticalLaw (R j) hpos (s j)) f := by
        unfold fieldVar fieldCov
        simp only [fieldMean_rescaled, st1.hmean_zero, mul_zero, sub_zero, sq]
      rw [hsq_eq]
      have hvar_eq : fieldVar (rescaledFieldLaw S.criticalLaw (R j) hpos (s j)) f =
          (cubeAverage st1.G (R j) / (s j) ^ 2) *
            fieldVar (rescaledFieldLaw S.criticalLaw (R j) hpos (Real.sqrt (cubeAverage st1.G (R j)))) f := by
        rw [fieldVar_rescaled st1.hmean_zero, fieldVar_rescaled st1.hmean_zero,
          inv_pow, inv_pow, Real.sq_sqrt hAr.le]
        field_simp
      rw [hvar_eq]
      have hvar_nn : 0 ≤ fieldVar (rescaledFieldLaw S.criticalLaw (R j) hpos
          (Real.sqrt (cubeAverage st1.G (R j)))) f :=
        integral_nonneg fun ξ => mul_self_nonneg _
      calc (cubeAverage st1.G (R j) / (s j) ^ 2) *
            fieldVar (rescaledFieldLaw S.criticalLaw (R j) hpos (Real.sqrt (cubeAverage st1.G (R j)))) f
          ≤ B * (C_A * ((∫ x : E3, |f x|) ^ 2 + ∫ x : E3, (f x) ^ 2)) :=
            mul_le_mul (hBA j) (hbound_A (R j) (hR j) f) hvar_nn hB.le
        _ = Mf := by ring
    have hweak : ∀ Φ : BoundedContinuousFunction ℝ ℝ,
        Tendsto (fun j => ∫ ξ, Φ (ξ f) ∂(rescaledFieldLaw S.criticalLaw (R j)
          (lt_of_lt_of_le zero_lt_one (hR j)) (s j)).toMeasure)
        atTop (𝓝 (∫ ξ, Φ (ξ f) ∂ν.toMeasure)) := fun Φ =>
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htend)
        (Φ.compContinuous ⟨fun ξ : TemperedField => ξ f, continuous_eval_field f⟩)
    have hres := tendsto_integral_of_uniform_L2
      (μ_n := fun j => (rescaledFieldLaw S.criticalLaw (R j) (lt_of_lt_of_le zero_lt_one (hR j)) (s j)).toMeasure)
      (μ := ν.toMeasure) (X_n := fun _ ξ => ξ f) (X := fun ξ => ξ f) hMf0
      (fun _ => (continuous_eval_field f).measurable) (continuous_eval_field f).measurable
      (fun j => (hL2 j).1) (fun j => (hL2 j).2) hweak
    have hmean0 : fieldMean ν f = 0 := by
      have h0 : (fun j : ℕ => ∫ ξ, ξ f ∂(rescaledFieldLaw S.criticalLaw (R j)
          (lt_of_lt_of_le zero_lt_one (hR j)) (s j)).toMeasure) = fun _ => 0 := by
        ext j; exact (fieldMean_rescaled _ _ _ _ _).trans (by rw [st1.hmean_zero, mul_zero])
      have hlim := hres.2.2.2
      rw [h0] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    have hmem2 : MemLp (fun ξ : TemperedField => ξ f) 2 ν.toMeasure :=
      (memLp_two_iff_integrable_sq (continuous_eval_field f).aestronglyMeasurable).mpr hres.2.1
    have hvar : fieldVar ν f ≤ Mf := by
      unfold fieldVar fieldCov
      simp only [hmean0, sub_zero, ← sq]
      exact hres.2.2.1
    exact ⟨hmean0, hmem2, hvar⟩
  exact ⟨fun f => (hall f).1, ⟨B * C_A, mul_pos hB hCA, fun f => ⟨(hall f).2.1, (hall f).2.2⟩⟩⟩

private lemma rescaled_cov_tendsto_all
    (S : Phi4Setup) (st1 : Step1Result S)
    {R s : ℕ → ℝ} (hR : ∀ j, 1 ≤ R j) (hs : ∀ j, 0 < s j)
    {B : ℝ} (hB : 0 < B) (hBA : ∀ j, cubeAverage st1.G (R j) / (s j) ^ 2 ≤ B)
    {ν : FieldLaw}
    (htend : Tendsto (fun j => rescaledFieldLaw S.criticalLaw (R j)
      (lt_of_lt_of_le zero_lt_one (hR j)) (s j)) atTop (𝓝 ν))
    (f h : RealTest) :
    Tendsto (fun j => fieldCov (rescaledFieldLaw S.criticalLaw (R j)
        (lt_of_lt_of_le zero_lt_one (hR j)) (s j)) f h)
      atTop (𝓝 (fieldCov ν f h)) := by
  obtain ⟨hmean_ν, C_ν, hC_ν, hvar_ν⟩ := rescaled_mean_zero_and_L2 S st1 hR hs hB hBA htend
  obtain ⟨C_A, _, hbound_A⟩ := rescaled_variance_L1_L2_bound_A S st1
  have hcov_compact : ∀ (f' h' : RealTest),
      HasCompactSupport (f' : E3 → ℝ) → HasCompactSupport (h' : E3 → ℝ) →
      Tendsto (fun j => fieldCov (rescaledFieldLaw S.criticalLaw (R j)
          (lt_of_lt_of_le zero_lt_one (hR j)) (s j)) f' h')
        atTop (𝓝 (fieldCov ν f' h')) := by
    intro f' h' hf' hh'
    let P : FieldPoly :=
      { terms := 1
        coeff := fun _ => 1
        deg := fun _ => 2
        tests := fun _ i => if i.1 = 0 then f' else h' }
    have hPeval : ∀ ξ : TemperedField, P.eval ξ = ξ f' * ξ h' := fun ξ => by
      simp [P, FieldPoly.eval, Fin.prod_univ_two]
    have hP := rescaled_poly_tendsto S st1 hR hs hB hBA htend P fun _ i => by
      dsimp [P]; split_ifs <;> exact Or.inr (by assumption)
    simpa [fieldCov, fieldMean_rescaled, st1.hmean_zero, hmean_ν, hPeval] using hP.2
  let bump (m : ℕ) : ContDiffBump (0 : E3) :=
    { rIn := (m : ℝ) + 1
      rOut := (m : ℝ) + 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  let cut (g : RealTest) (m : ℕ) : RealTest :=
    ofSmoothCompact ((bump m).contDiff.mul (g.smooth ⊤))
      ((bump m).hasCompactSupport.mul_right)
  have hcut_supp : ∀ g m, HasCompactSupport (cut g m : E3 → ℝ) := fun g m =>
    (bump m).hasCompactSupport.mul_right
  have hcut_tend : ∀ g : RealTest,
      Tendsto (fun m => (∫ x : E3, |(g - cut g m) x|) ^ 2 + ∫ x : E3, ((g - cut g m) x) ^ 2)
        atTop (𝓝 0) := by
    intro g
    have hdiff : ∀ m x, (g - cut g m) x = (1 - (bump m : E3 → ℝ) x) * g x := fun m x => by
      change g x - (bump m : E3 → ℝ) x * g x = _; ring
    have hpt : ∀ x : E3, Tendsto (fun m => (g - cut g m) x) atTop (𝓝 0) := fun x => by
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil ‖x‖) fun m hm => ?_
      rw [hdiff]
      have hmem : x ∈ Metric.closedBall (0 : E3) ((m : ℝ) + 1) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have : ‖x‖ ≤ (m : ℝ) := (Nat.le_ceil ‖x‖).trans (Nat.cast_le.mpr hm)
        linarith
      rw [(bump m).one_of_mem_closedBall hmem, sub_self, zero_mul]
    have hL1 : Tendsto (fun m => ∫ x : E3, |(g - cut g m) x|) atTop (𝓝 0) := by
      have h0 := tendsto_integral_of_dominated_convergence (fun x : E3 => |g x|)
        (fun m => (g - cut g m).continuous.abs.aestronglyMeasurable)
        (g.integrable (μ := volume)).abs
        (fun m => Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (abs_nonneg _), hdiff, abs_mul,
            abs_of_nonneg (sub_nonneg.mpr (bump m).le_one)]
          exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [(bump m).nonneg' x]))
        (Eventually.of_forall fun x => by simpa using (hpt x).abs)
      simpa using h0
    have hL2 : Tendsto (fun m => ∫ x : E3, ((g - cut g m) x) ^ 2) atTop (𝓝 0) := by
      have hg2 : Integrable (fun x : E3 => (g x) ^ 2) volume := realTest_integrable_sq g
      have h0 := tendsto_integral_of_dominated_convergence (fun x : E3 => (g x) ^ 2)
        (fun m => ((g - cut g m).continuous.pow 2).aestronglyMeasurable) hg2
        (fun m => Eventually.of_forall fun x => by
          change ‖((g - cut g m) x) ^ 2‖ ≤ (g x) ^ 2
          rw [Real.norm_of_nonneg (sq_nonneg _), hdiff, mul_pow]
          have h1 : (1 - (bump m : E3 → ℝ) x) ^ 2 ≤ 1 := by
            have hb0 := (bump m).nonneg' x
            have hb1 := (bump m).le_one (x := x)
            nlinarith
          exact mul_le_of_le_one_left (sq_nonneg _) h1)
        (Eventually.of_forall fun x => by simpa using (hpt x).pow 2)
      simpa using h0
    simpa using (hL1.pow 2).add hL2
  have hcov_cs : ∀ (μ : FieldLaw), (∀ u, fieldMean μ u = 0) →
      (∀ u, MemLp (fun ξ => ξ u) 2 μ.toMeasure) →
      ∀ u v : RealTest, |fieldCov μ u v| ≤ Real.sqrt (fieldVar μ u) * Real.sqrt (fieldVar μ v) := by
    intro μ hμ0 hμ2 u v
    unfold fieldCov fieldVar
    simp only [hμ0, sub_zero]
    have hu : Integrable (fun ξ : TemperedField => (ξ u) ^ 2) μ.toMeasure := by
      simpa [Real.norm_eq_abs, sq_abs] using (hμ2 u).integrable_sq
    have hv : Integrable (fun ξ : TemperedField => (ξ v) ^ 2) μ.toMeasure := by
      simpa [Real.norm_eq_abs, sq_abs] using (hμ2 v).integrable_sq
    have huv : Integrable (fun ξ : TemperedField => ξ u * ξ v) μ.toMeasure :=
      (hμ2 u).integrable_mul (hμ2 v)
    have hcs : (∫ ξ, ξ u * ξ v ∂μ.toMeasure) ^ 2 ≤
        (∫ ξ, (ξ u) ^ 2 ∂μ.toMeasure) * (∫ ξ, (ξ v) ^ 2 ∂μ.toMeasure) := by
      by_cases hv0 : ∫ ξ : TemperedField, (ξ v) ^ 2 ∂μ.toMeasure = 0
      · have hv_ae : ∀ᵐ ξ ∂μ.toMeasure, ξ v = 0 := by
          have := (integral_eq_zero_iff_of_nonneg (f := fun ξ : TemperedField => (ξ v) ^ 2)
            (fun ξ => sq_nonneg (ξ v)) hv).mp hv0
          exact this.mono fun ξ hξ => sq_eq_zero_iff.mp hξ
        have hprod0 : ∫ ξ, ξ u * ξ v ∂μ.toMeasure = 0 :=
          integral_eq_zero_of_ae (hv_ae.mono fun ξ hξ => by simp [hξ])
        simp [hprod0, hv0]
      · have hv_pos : 0 < ∫ ξ, (ξ v) ^ 2 ∂μ.toMeasure :=
          lt_of_le_of_ne (integral_nonneg fun ξ => sq_nonneg _) (Ne.symm hv0)
        let t : ℝ := -(∫ ξ, ξ u * ξ v ∂μ.toMeasure) / (∫ ξ, (ξ v) ^ 2 ∂μ.toMeasure)
        have hnn : 0 ≤ ∫ ξ, (ξ u + t * ξ v) ^ 2 ∂μ.toMeasure :=
          integral_nonneg fun ξ => sq_nonneg _
        have hexp : (∫ ξ, (ξ u + t * ξ v) ^ 2 ∂μ.toMeasure) =
            (∫ ξ, (ξ u) ^ 2 ∂μ.toMeasure) + 2 * t * (∫ ξ, ξ u * ξ v ∂μ.toMeasure) +
              t ^ 2 * (∫ ξ, (ξ v) ^ 2 ∂μ.toMeasure) := by
          have hfn : (fun ξ : TemperedField => (ξ u + t * ξ v) ^ 2) =
              fun ξ => ((ξ u) ^ 2 + (2 * t) * (ξ u * ξ v)) + t ^ 2 * (ξ v) ^ 2 := by
            ext ξ; ring
          have ha1 := integral_add (hu.add (huv.const_mul (2 * t))) (hv.const_mul (t ^ 2))
          have ha2 := integral_add hu (huv.const_mul (2 * t))
          dsimp only [Pi.add_apply] at ha1 ha2
          rw [hfn, ha1, ha2, integral_const_mul, integral_const_mul]
        rw [hexp, add_assoc] at hnn
        have hval : 2 * t * (∫ ξ, ξ u * ξ v ∂μ.toMeasure) + t ^ 2 * (∫ ξ, (ξ v) ^ 2 ∂μ.toMeasure) =
            -(∫ ξ, ξ u * ξ v ∂μ.toMeasure) ^ 2 / (∫ ξ, (ξ v) ^ 2 ∂μ.toMeasure) := by
          dsimp [t]; field_simp; ring
        rw [hval] at hnn
        have := mul_nonneg hnn hv_pos.le
        have hcalc : ((∫ ξ, (ξ u) ^ 2 ∂μ.toMeasure) +
            -(∫ ξ, ξ u * ξ v ∂μ.toMeasure) ^ 2 / (∫ ξ, (ξ v) ^ 2 ∂μ.toMeasure)) *
            (∫ ξ, (ξ v) ^ 2 ∂μ.toMeasure) =
            (∫ ξ, (ξ u) ^ 2 ∂μ.toMeasure) * (∫ ξ, (ξ v) ^ 2 ∂μ.toMeasure) -
            (∫ ξ, ξ u * ξ v ∂μ.toMeasure) ^ 2 := by
          have hne : (∫ ξ, (ξ v) ^ 2 ∂μ.toMeasure) ≠ 0 := hv_pos.ne'
          field_simp [hne]; ring
        linarith
    have hnn_u : 0 ≤ ∫ ξ, (ξ u) ^ 2 ∂μ.toMeasure := integral_nonneg fun ξ => sq_nonneg _
    have hnn_v : 0 ≤ ∫ ξ, (ξ v) ^ 2 ∂μ.toMeasure := integral_nonneg fun ξ => sq_nonneg _
    have hsq_rhs : (Real.sqrt (∫ ξ, (ξ u) ^ 2 ∂μ.toMeasure) *
        Real.sqrt (∫ ξ, (ξ v) ^ 2 ∂μ.toMeasure)) ^ 2 =
        (∫ ξ, (ξ u) ^ 2 ∂μ.toMeasure) * (∫ ξ, (ξ v) ^ 2 ∂μ.toMeasure) := by
      rw [mul_pow, Real.sq_sqrt hnn_u, Real.sq_sqrt hnn_v]
    rw [← sq_abs] at hcs
    have hcs' : |∫ ξ, ξ u * ξ v ∂μ.toMeasure| ^ 2 ≤
        (Real.sqrt (∫ ξ, (ξ u) ^ 2 ∂μ.toMeasure) * Real.sqrt (∫ ξ, (ξ v) ^ 2 ∂μ.toMeasure)) ^ 2 :=
      hcs.trans_eq hsq_rhs.symm
    have hle := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp hcs'
    unfold fieldCov
    simp only [hμ0, sub_zero]
    simpa only [sq] using hle
  have hcov_diff : ∀ (μ : FieldLaw), (∀ u, fieldMean μ u = 0) →
      (∀ u, MemLp (fun ξ => ξ u) 2 μ.toMeasure) →
      ∀ f' h' : RealTest,
        fieldCov μ f h - fieldCov μ f' h' = fieldCov μ (f - f') h + fieldCov μ f' (h - h') := by
    intro μ hμ0 hμ2 f' h'
    unfold fieldCov
    simp only [hμ0, sub_zero]
    have h1 : Integrable (fun ξ : TemperedField => ξ f * ξ h) μ.toMeasure :=
      (hμ2 f).integrable_mul (hμ2 h)
    have h2 : Integrable (fun ξ : TemperedField => ξ f' * ξ h') μ.toMeasure :=
      (hμ2 f').integrable_mul (hμ2 h')
    have h3 : Integrable (fun ξ : TemperedField => ξ (f - f') * ξ h) μ.toMeasure :=
      (hμ2 (f - f')).integrable_mul (hμ2 h)
    have h4 : Integrable (fun ξ : TemperedField => ξ f' * ξ (h - h')) μ.toMeasure :=
      (hμ2 f').integrable_mul (hμ2 (h - h'))
    rw [← integral_sub h1 h2, ← integral_add h3 h4]
    congr 1; ext ξ; simp only [map_sub]; ring
  let C_all : ℝ := max (B * C_A) C_ν
  have hC_all : 0 < C_all := lt_of_lt_of_le hC_ν (le_max_right _ _)
  have hvar_j : ∀ (j : ℕ) (u : RealTest),
      fieldVar (rescaledFieldLaw S.criticalLaw (R j) (lt_of_lt_of_le zero_lt_one (hR j)) (s j)) u ≤
        C_all * ((∫ x : E3, |u x|) ^ 2 + ∫ x : E3, (u x) ^ 2) := by
    intro j u
    have hpos : 0 < R j := lt_of_lt_of_le zero_lt_one (hR j)
    have hAr : 0 < cubeAverage st1.G (R j) := st1.hA_pos (R j) hpos
    have hvar_eq : fieldVar (rescaledFieldLaw S.criticalLaw (R j) hpos (s j)) u =
        (cubeAverage st1.G (R j) / (s j) ^ 2) *
          fieldVar (rescaledFieldLaw S.criticalLaw (R j) hpos (Real.sqrt (cubeAverage st1.G (R j)))) u := by
      rw [fieldVar_rescaled st1.hmean_zero, fieldVar_rescaled st1.hmean_zero,
        inv_pow, inv_pow, Real.sq_sqrt hAr.le]
      field_simp
    rw [hvar_eq]
    have hvar_nn : 0 ≤ fieldVar (rescaledFieldLaw S.criticalLaw (R j) hpos
        (Real.sqrt (cubeAverage st1.G (R j)))) u :=
      integral_nonneg fun ξ => mul_self_nonneg _
    have hnn_u : 0 ≤ (∫ x : E3, |u x|) ^ 2 + ∫ x : E3, (u x) ^ 2 :=
      add_nonneg (sq_nonneg _) (integral_nonneg fun x => sq_nonneg _)
    calc (cubeAverage st1.G (R j) / (s j) ^ 2) *
          fieldVar (rescaledFieldLaw S.criticalLaw (R j) hpos (Real.sqrt (cubeAverage st1.G (R j)))) u
        ≤ B * (C_A * ((∫ x : E3, |u x|) ^ 2 + ∫ x : E3, (u x) ^ 2)) :=
          mul_le_mul (hBA j) (hbound_A (R j) (hR j) u) hvar_nn hB.le
      _ = (B * C_A) * ((∫ x : E3, |u x|) ^ 2 + ∫ x : E3, (u x) ^ 2) := by ring
      _ ≤ C_all * ((∫ x : E3, |u x|) ^ 2 + ∫ x : E3, (u x) ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hnn_u
  have hvar_ν' : ∀ u : RealTest,
      fieldVar ν u ≤ C_all * ((∫ x : E3, |u x|) ^ 2 + ∫ x : E3, (u x) ^ 2) := fun u =>
    (hvar_ν u).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (add_nonneg (sq_nonneg _) (integral_nonneg fun x => sq_nonneg _)))
  rw [Metric.tendsto_atTop]
  intro ε hε
  let Mh : ℝ := C_all * ((∫ x : E3, |h x|) ^ 2 + ∫ x : E3, (h x) ^ 2) + 1
  let Mf : ℝ := C_all * ((∫ x : E3, |f x|) ^ 2 + ∫ x : E3, (f x) ^ 2) + 1
  have hMh : 0 < Mh := by
    have : 0 ≤ ∫ x : E3, (h x) ^ 2 := integral_nonneg fun x => sq_nonneg _
    positivity
  have hcut_f_le : ∀ m, (∫ x : E3, |cut f m x|) ^ 2 + ∫ x : E3, (cut f m x) ^ 2 ≤
      (∫ x : E3, |f x|) ^ 2 + ∫ x : E3, (f x) ^ 2 := fun m => by
    have hpt : ∀ x, |cut f m x| ≤ |f x| := fun x => by
      change |(bump m : E3 → ℝ) x * f x| ≤ |f x|
      rw [abs_mul, abs_of_nonneg ((bump m).nonneg' x)]
      exact mul_le_of_le_one_left (abs_nonneg _) (bump m).le_one
    have h1 : ∫ x : E3, |cut f m x| ≤ ∫ x : E3, |f x| :=
      integral_mono (cut f m).integrable.abs f.integrable.abs hpt
    have h2 : ∫ x : E3, (cut f m x) ^ 2 ≤ ∫ x : E3, (f x) ^ 2 :=
      integral_mono (realTest_integrable_sq (cut f m)) (realTest_integrable_sq f)
        fun x => by rw [← sq_abs (cut f m x), ← sq_abs (f x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hpt x) 2
    have h1nn : 0 ≤ ∫ x : E3, |cut f m x| := integral_nonneg fun x => abs_nonneg _
    exact add_le_add (pow_le_pow_left₀ h1nn h1 2) h2
  let δ : ℝ := (ε / (6 * Real.sqrt (max Mh Mf))) ^ 2 / C_all
  have hδ : 0 < δ := by positivity
  obtain ⟨m₁, hm₁⟩ := Metric.tendsto_atTop.mp (hcut_tend f) δ hδ
  obtain ⟨m₂, hm₂⟩ := Metric.tendsto_atTop.mp (hcut_tend h) δ hδ
  let m : ℕ := max m₁ m₂
  have hfm_lt : C_all * ((∫ x : E3, |(f - cut f m) x|) ^ 2 + ∫ x : E3, ((f - cut f m) x) ^ 2) <
      (ε / (6 * Real.sqrt (max Mh Mf))) ^ 2 := by
    have h1 := hm₁ m (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (add_nonneg (sq_nonneg _) (integral_nonneg fun x => sq_nonneg _))] at h1
    have := mul_lt_mul_of_pos_left h1 hC_all
    dsimp [δ] at this
    rwa [mul_div_cancel₀ _ hC_all.ne'] at this
  have hhm_lt : C_all * ((∫ x : E3, |(h - cut h m) x|) ^ 2 + ∫ x : E3, ((h - cut h m) x) ^ 2) <
      (ε / (6 * Real.sqrt (max Mh Mf))) ^ 2 := by
    have h1 := hm₂ m (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (add_nonneg (sq_nonneg _) (integral_nonneg fun x => sq_nonneg _))] at h1
    have := mul_lt_mul_of_pos_left h1 hC_all
    dsimp [δ] at this
    rwa [mul_div_cancel₀ _ hC_all.ne'] at this
  have herr : ∀ (μ : FieldLaw), (∀ u, fieldMean μ u = 0) →
      (∀ u, MemLp (fun ξ => ξ u) 2 μ.toMeasure) →
      (∀ u, fieldVar μ u ≤ C_all * ((∫ x : E3, |u x|) ^ 2 + ∫ x : E3, (u x) ^ 2)) →
      |fieldCov μ f h - fieldCov μ (cut f m) (cut h m)| < ε / 3 := by
    intro μ hμ0 hμ2 hμvar
    rw [hcov_diff μ hμ0 hμ2 (cut f m) (cut h m)]
    have hsq_pos : 0 < Real.sqrt (max Mh Mf) :=
      Real.sqrt_pos.mpr (lt_of_lt_of_le hMh (le_max_left _ _))
    have h1 : |fieldCov μ (f - cut f m) h| < ε / 6 := by
      have hcs := hcov_cs μ hμ0 hμ2 (f - cut f m) h
      have hv1 : Real.sqrt (fieldVar μ (f - cut f m)) < ε / (6 * Real.sqrt (max Mh Mf)) := by
        rw [Real.sqrt_lt' (by positivity)]
        exact (hμvar _).trans_lt hfm_lt
      have hv2 : Real.sqrt (fieldVar μ h) ≤ Real.sqrt (max Mh Mf) :=
        Real.sqrt_le_sqrt ((hμvar h).trans (by dsimp [Mh]; linarith [le_max_left Mh Mf]))
      calc |fieldCov μ (f - cut f m) h|
          ≤ Real.sqrt (fieldVar μ (f - cut f m)) * Real.sqrt (fieldVar μ h) := hcs
        _ ≤ Real.sqrt (fieldVar μ (f - cut f m)) * Real.sqrt (max Mh Mf) :=
            mul_le_mul_of_nonneg_left hv2 (Real.sqrt_nonneg _)
        _ < (ε / (6 * Real.sqrt (max Mh Mf))) * Real.sqrt (max Mh Mf) :=
            mul_lt_mul_of_pos_right hv1 hsq_pos
        _ = ε / 6 := by field_simp
    have h2 : |fieldCov μ (cut f m) (h - cut h m)| < ε / 6 := by
      have hcs := hcov_cs μ hμ0 hμ2 (cut f m) (h - cut h m)
      have hv1 : Real.sqrt (fieldVar μ (cut f m)) ≤ Real.sqrt (max Mh Mf) :=
        Real.sqrt_le_sqrt (((hμvar _).trans (mul_le_mul_of_nonneg_left (hcut_f_le m) hC_all.le)).trans
          (by dsimp [Mf]; linarith [le_max_right Mh Mf]))
      have hv2 : Real.sqrt (fieldVar μ (h - cut h m)) < ε / (6 * Real.sqrt (max Mh Mf)) := by
        rw [Real.sqrt_lt' (by positivity)]
        exact (hμvar _).trans_lt hhm_lt
      calc |fieldCov μ (cut f m) (h - cut h m)|
          ≤ Real.sqrt (fieldVar μ (cut f m)) * Real.sqrt (fieldVar μ (h - cut h m)) := hcs
        _ ≤ Real.sqrt (max Mh Mf) * Real.sqrt (fieldVar μ (h - cut h m)) :=
            mul_le_mul_of_nonneg_right hv1 (Real.sqrt_nonneg _)
        _ < Real.sqrt (max Mh Mf) * (ε / (6 * Real.sqrt (max Mh Mf))) :=
            mul_lt_mul_of_pos_left hv2 hsq_pos
        _ = ε / 6 := by field_simp
    have htri := abs_add_le (fieldCov μ (f - cut f m) h) (fieldCov μ (cut f m) (h - cut h m))
    linarith
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hcov_compact (cut f m) (cut h m) (hcut_supp f m) (hcut_supp h m))
    (ε / 3) (by positivity)
  refine ⟨N, fun j hj => ?_⟩
  have hmid : |fieldCov (rescaledFieldLaw S.criticalLaw (R j) (lt_of_lt_of_le zero_lt_one (hR j)) (s j))
        (cut f m) (cut h m) - fieldCov ν (cut f m) (cut h m)| < ε / 3 := by
    simpa [Real.dist_eq] using hN j hj
  have he1 := herr (rescaledFieldLaw S.criticalLaw (R j) (lt_of_lt_of_le zero_lt_one (hR j)) (s j))
    (fun u => by rw [fieldMean_rescaled, st1.hmean_zero, mul_zero])
    (fun u => memLp_rescaled _ (st1.hmemLp 2 _)) (hvar_j j)
  have he2 := herr ν hmean_ν (fun u => (hvar_ν u).1) hvar_ν'
  rw [Real.dist_eq]
  have htri1 := abs_sub_le (fieldCov (rescaledFieldLaw S.criticalLaw (R j) (lt_of_lt_of_le zero_lt_one (hR j)) (s j)) f h)
    (fieldCov (rescaledFieldLaw S.criticalLaw (R j) (lt_of_lt_of_le zero_lt_one (hR j)) (s j)) (cut f m) (cut h m))
    (fieldCov ν f h)
  have htri2 := abs_sub_le (fieldCov (rescaledFieldLaw S.criticalLaw (R j) (lt_of_lt_of_le zero_lt_one (hR j)) (s j)) (cut f m) (cut h m))
    (fieldCov ν (cut f m) (cut h m)) (fieldCov ν f h)
  rw [abs_sub_comm (fieldCov ν (cut f m) (cut h m)) (fieldCov ν f h)] at htri2
  linarith

private lemma rescaled_fourthCumulant_tendsto
    (S : Phi4Setup) (st1 : Step1Result S)
    {R s : ℕ → ℝ} (hR : ∀ j, 1 ≤ R j) (hs : ∀ j, 0 < s j)
    {B : ℝ} (hB : 0 < B) (hBA : ∀ j, cubeAverage st1.G (R j) / (s j) ^ 2 ≤ B)
    {ν : FieldLaw}
    (htend : Tendsto (fun j => rescaledFieldLaw S.criticalLaw (R j)
      (lt_of_lt_of_le zero_lt_one (hR j)) (s j)) atTop (𝓝 ν))
    (f₁ f₂ f₃ f₄ : RealTest)
    (hf₁ : (∀ x, 0 ≤ f₁ x) ∨ HasCompactSupport (f₁ : E3 → ℝ))
    (hf₂ : (∀ x, 0 ≤ f₂ x) ∨ HasCompactSupport (f₂ : E3 → ℝ))
    (hf₃ : (∀ x, 0 ≤ f₃ x) ∨ HasCompactSupport (f₃ : E3 → ℝ))
    (hf₄ : (∀ x, 0 ≤ f₄ x) ∨ HasCompactSupport (f₄ : E3 → ℝ)) :
    Tendsto (fun j => fieldFourthCumulant (rescaledFieldLaw S.criticalLaw (R j)
        (lt_of_lt_of_le zero_lt_one (hR j)) (s j)) f₁ f₂ f₃ f₄)
      atTop (𝓝 (fieldFourthCumulant ν f₁ f₂ f₃ f₄)) := by
  have hmean_ν := (rescaled_mean_zero_and_L2 S st1 hR hs hB hBA htend).1
  let P : FieldPoly :=
    { terms := 1
      coeff := fun _ => 1
      deg := fun _ => 4
      tests := fun _ i => match i with | ⟨0, _⟩ => f₁ | ⟨1, _⟩ => f₂ | ⟨2, _⟩ => f₃ | ⟨3, _⟩ => f₄ }
  have hPeval : ∀ ξ : TemperedField, P.eval ξ = ξ f₁ * ξ f₂ * ξ f₃ * ξ f₄ := fun ξ => by
    simp only [P, FieldPoly.eval, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      one_mul, Fin.prod_univ_four]
  have hM4 := (rescaled_poly_tendsto S st1 hR hs hB hBA htend P fun _ i => by
    dsimp [P]; fin_cases i <;> assumption).2
  have h12 := rescaled_cov_tendsto_all S st1 hR hs hB hBA htend f₁ f₂
  have h34 := rescaled_cov_tendsto_all S st1 hR hs hB hBA htend f₃ f₄
  have h13 := rescaled_cov_tendsto_all S st1 hR hs hB hBA htend f₁ f₃
  have h24 := rescaled_cov_tendsto_all S st1 hR hs hB hBA htend f₂ f₄
  have h14 := rescaled_cov_tendsto_all S st1 hR hs hB hBA htend f₁ f₄
  have h23 := rescaled_cov_tendsto_all S st1 hR hs hB hBA htend f₂ f₃
  have hcomb := (((hM4.sub (h12.mul h34)).sub (h13.mul h24)).sub (h14.mul h23))
  simpa only [fieldFourthCumulant, fieldMean_rescaled, st1.hmean_zero, hmean_ν, mul_zero,
    sub_zero, hPeval] using hcomb

/-! ### 5. Non-Gaussianity of accumulation laws of `X_r / √V_r` -/

/-- Non-Gaussianity of every accumulation law of `X_r / √V_r` as `r → ∞` (Theorem 1 end). -/
theorem accumulation_nongaussian_V
    (S : Phi4Setup) (hZ : ZhaoInputs S) (hK : Goel261KInputs S)
    (hH : HuangInputs S) (hG : Goel287Inputs S)
    (st1 : Step1Result S) (fStar : RealTest) (hfStar : IsProfile fStar)
    (ν : FieldLaw)
    (hν : IsAccumulationLaw S.criticalLaw
      (fun r => if hr : 0 < r then Real.sqrt (fieldVar S.criticalLaw (dilateTest r hr fStar)) else 1) ν)
    (g₁ g₂ g₃ g₄ : RealTest)
    (hg₁ : IsNonzeroNonnegCompactTest g₁) (hg₂ : IsNonzeroNonnegCompactTest g₂)
    (hg₃ : IsNonzeroNonnegCompactTest g₃) (hg₄ : IsNonzeroNonnegCompactTest g₄) :
    fieldFourthCumulant ν g₁ g₂ g₃ g₄ < 0 := by
  obtain ⟨R, hR, _, htend_raw⟩ := hν
  obtain ⟨cV, CV, hcV, hCV, hV⟩ := st1.hV_comp fStar hfStar
  let s : ℕ → ℝ := fun j =>
    Real.sqrt (fieldVar S.criticalLaw (dilateTest (R j) (lt_of_lt_of_le zero_lt_one (hR j)) fStar))
  have hs_pos : ∀ j, 0 < s j := fun j => by
    have hpos : 0 < R j := lt_of_lt_of_le zero_lt_one (hR j)
    exact Real.sqrt_pos.mpr (lt_of_lt_of_le (mul_pos hcV (st1.hA_pos (R j) hpos)) (hV (R j) hpos).1)
  have htend : Tendsto (fun j => rescaledFieldLaw S.criticalLaw (R j)
      (lt_of_lt_of_le zero_lt_one (hR j)) (s j)) atTop (𝓝 ν) := by
    convert htend_raw using 2 with j
    simp only [s, dite_eq_left (lt_of_lt_of_le zero_lt_one (hR j))]
  have hBA : ∀ j, cubeAverage st1.G (R j) / (s j) ^ 2 ≤ cV⁻¹ := fun j => by
    have hpos : 0 < R j := lt_of_lt_of_le zero_lt_one (hR j)
    have hVr_ge := (hV (R j) hpos).1
    have hVr_pos : 0 < fieldVar S.criticalLaw (dilateTest (R j) hpos fStar) :=
      lt_of_lt_of_le (mul_pos hcV (st1.hA_pos (R j) hpos)) hVr_ge
    rw [Real.sq_sqrt hVr_pos.le, div_le_iff₀ hVr_pos]
    have := mul_le_mul_of_nonneg_left hVr_ge (inv_nonneg.mpr hcV.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hcV.ne', one_mul] at this
  have hmean_ν := (rescaled_mean_zero_and_L2 S st1 hR hs_pos (inv_pos.mpr hcV) hBA htend).1
  have hI_pos : ∀ (g : RealTest), IsNonzeroNonnegCompactTest g → 0 < ∫ x : E3, g x := by
    intro g ⟨_, hnn, ⟨x₀, hx₀⟩⟩
    exact integral_pos_of_integrable_nonneg_ne_zero g.continuous g.integrable hnn hx₀.ne'
  let I₁ := ∫ x : E3, g₁ x
  let I₂ := ∫ x : E3, g₂ x
  let I₃ := ∫ x : E3, g₃ x
  let I₄ := ∫ x : E3, g₄ x
  have hI₁ : 0 < I₁ := hI_pos g₁ hg₁
  have hI₂ : 0 < I₂ := hI_pos g₂ hg₂
  have hI₃ : 0 < I₃ := hI_pos g₃ hg₃
  have hI₄ : 0 < I₄ := hI_pos g₄ hg₄
  let f₁ : RealTest := I₁⁻¹ • g₁
  let f₂ : RealTest := I₂⁻¹ • g₂
  let f₃ : RealTest := I₃⁻¹ • g₃
  let f₄ : RealTest := I₄⁻¹ • g₄
  have hprof : ∀ (g : RealTest) (hg : IsNonzeroNonnegCompactTest g),
      IsProfile ((∫ x : E3, g x)⁻¹ • g) := by
    intro g hg
    have hIg := hI_pos g hg
    refine ⟨?_, ?_, ?_⟩
    · change HasCompactSupport (fun x => (∫ y, g y)⁻¹ * g x)
      exact hg.1.mul_left
    · intro x; exact mul_nonneg (inv_nonneg.mpr hIg.le) (hg.2.1 x)
    · change ∫ x, (∫ y, g y)⁻¹ * g x = 1
      rw [integral_const_mul, inv_mul_cancel₀ hIg.ne']
  have hf₁ : IsProfile f₁ := hprof g₁ hg₁
  have hf₂ : IsProfile f₂ := hprof g₂ hg₂
  have hf₃ : IsProfile f₃ := hprof g₃ hg₃
  have hf₄ : IsProfile f₄ := hprof g₄ hg₄
  obtain ⟨K₁, hK₁⟩ := hf₁.1.isCompact.isBounded.subset_closedBall (0 : E3)
  obtain ⟨K₂, hK₂⟩ := hf₂.1.isCompact.isBounded.subset_closedBall (0 : E3)
  obtain ⟨K₃, hK₃⟩ := hf₃.1.isCompact.isBounded.subset_closedBall (0 : E3)
  obtain ⟨K₄, hK₄⟩ := hf₄.1.isCompact.isBounded.subset_closedBall (0 : E3)
  let K : ℝ := max 1 (max (max K₁ K₂) (max K₃ K₄))
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hsub_cube : ∀ {f : RealTest} {Kf : ℝ}, tsupport (f : E3 → ℝ) ⊆ Metric.closedBall (0 : E3) Kf →
      Kf ≤ K → tsupport (f : E3 → ℝ) ⊆ cube K := fun {_ Kf} hsub hle x hx => by
    have hxB : ‖x‖ ≤ Kf := by simpa [Metric.mem_closedBall, dist_zero_right] using hsub hx
    exact (supNorm_le_norm x).trans (hxB.trans hle)
  have hs1 : tsupport (f₁ : E3 → ℝ) ⊆ cube K := hsub_cube hK₁ (by grind)
  have hs2 : tsupport (f₂ : E3 → ℝ) ⊆ cube K := hsub_cube hK₂ (by grind)
  have hs3 : tsupport (f₃ : E3 → ℝ) ⊆ cube K := hsub_cube hK₃ (by grind)
  have hs4 : tsupport (f₄ : E3 → ℝ) ⊆ cube K := hsub_cube hK₄ (by grind)
  obtain ⟨c_K, hcK, hlower⟩ := fourth_cumulant_uniform_lower S hZ hK hH hG st1 K hKpos
  have hseq_lb : ∀ j : ℕ, c_K / CV ^ 2 ≤
      (-1 / 2 : ℝ) * fieldFourthCumulant (rescaledFieldLaw S.criticalLaw (R j)
        (lt_of_lt_of_le zero_lt_one (hR j)) (s j)) f₁ f₂ f₃ f₄ := by
    intro j
    have hpos : 0 < R j := lt_of_lt_of_le zero_lt_one (hR j)
    have hAr : 0 < cubeAverage st1.G (R j) := st1.hA_pos (R j) hpos
    have hVr_hi := (hV (R j) hpos).2
    have hVr_pos : 0 < fieldVar S.criticalLaw (dilateTest (R j) hpos fStar) :=
      lt_of_lt_of_le (mul_pos hcV hAr) (hV (R j) hpos).1
    have hlow_j := hlower f₁ f₂ f₃ f₄ hf₁ hf₂ hf₃ hf₄ hs1 hs2 hs3 hs4 (R j) hpos
    rw [min_eq_right (hR j), mul_one] at hlow_j
    rw [fieldFourthCumulant_rescaled st1.hmean_zero]
    have hs4' : (s j)⁻¹ ^ 4 = (fieldVar S.criticalLaw (dilateTest (R j) hpos fStar) ^ 2)⁻¹ := by
      dsimp [s]
      rw [inv_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hVr_pos.le]
    rw [hs4', mul_left_comm]
    have h1 : (fieldVar S.criticalLaw (dilateTest (R j) hpos fStar) ^ 2)⁻¹ *
        (c_K * (cubeAverage st1.G (R j)) ^ 2) ≤
        (fieldVar S.criticalLaw (dilateTest (R j) hpos fStar) ^ 2)⁻¹ *
        ((-1 / 2 : ℝ) * fieldFourthCumulant S.criticalLaw (dilateTest (R j) hpos f₁)
          (dilateTest (R j) hpos f₂) (dilateTest (R j) hpos f₃) (dilateTest (R j) hpos f₄)) :=
      mul_le_mul_of_nonneg_left hlow_j (by positivity)
    refine le_trans ?_ h1
    have hratio : CV⁻¹ ≤ cubeAverage st1.G (R j) / fieldVar S.criticalLaw (dilateTest (R j) hpos fStar) := by
      rw [le_div_iff₀ hVr_pos]
      have := mul_le_mul_of_nonneg_left hVr_hi (inv_nonneg.mpr hCV.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hCV.ne', one_mul] at this
    have hsq : CV⁻¹ ^ 2 ≤ (cubeAverage st1.G (R j) / fieldVar S.criticalLaw (dilateTest (R j) hpos fStar)) ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr hCV.le) hratio 2
    calc c_K / CV ^ 2 = c_K * CV⁻¹ ^ 2 := by rw [inv_pow, div_eq_mul_inv]
      _ ≤ c_K * (cubeAverage st1.G (R j) / fieldVar S.criticalLaw (dilateTest (R j) hpos fStar)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq hcK.le
      _ = (fieldVar S.criticalLaw (dilateTest (R j) hpos fStar) ^ 2)⁻¹ *
            (c_K * (cubeAverage st1.G (R j)) ^ 2) := by rw [div_pow]; ring
  have hcum_tend := rescaled_fourthCumulant_tendsto S st1 hR hs_pos (inv_pos.mpr hcV) hBA htend
    f₁ f₂ f₃ f₄ (Or.inl hf₁.2.1) (Or.inl hf₂.2.1) (Or.inl hf₃.2.1) (Or.inl hf₄.2.1)
  have hlim_lb : c_K / CV ^ 2 ≤ (-1 / 2 : ℝ) * fieldFourthCumulant ν f₁ f₂ f₃ f₄ :=
    ge_of_tendsto (hcum_tend.const_mul (-1 / 2 : ℝ)) (Eventually.of_forall hseq_lb)
  have hcum_f_neg : fieldFourthCumulant ν f₁ f₂ f₃ f₄ < 0 := by
    have hpos_lb : 0 < c_K / CV ^ 2 := by positivity
    linarith
  have hg_eq : fieldFourthCumulant ν g₁ g₂ g₃ g₄ =
      (I₁ * I₂ * I₃ * I₄) * fieldFourthCumulant ν f₁ f₂ f₃ f₄ := by
    have hg1 : g₁ = I₁ • f₁ := by dsimp [f₁]; rw [smul_smul, mul_inv_cancel₀ hI₁.ne', one_smul]
    have hg2 : g₂ = I₂ • f₂ := by dsimp [f₂]; rw [smul_smul, mul_inv_cancel₀ hI₂.ne', one_smul]
    have hg3 : g₃ = I₃ • f₃ := by dsimp [f₃]; rw [smul_smul, mul_inv_cancel₀ hI₃.ne', one_smul]
    have hg4 : g₄ = I₄ • f₄ := by dsimp [f₄]; rw [smul_smul, mul_inv_cancel₀ hI₄.ne', one_smul]
    have hcov_smul : ∀ (a b : ℝ) (u v : RealTest),
        fieldCov ν (a • u) (b • v) = a * b * fieldCov ν u v := fun a b u v => by
      unfold fieldCov
      simp only [hmean_ν, sub_zero, map_smul, smul_eq_mul]
      have hfn : (fun ξ : TemperedField => (a * ξ u) * (b * ξ v)) = fun ξ => (a * b) * (ξ u * ξ v) := by
        ext ξ; ring
      rw [hfn, integral_const_mul]
    rw [hg1, hg2, hg3, hg4]
    unfold fieldFourthCumulant
    simp only [hmean_ν, sub_zero, map_smul, smul_eq_mul, hcov_smul]
    have hfn : (fun ξ : TemperedField =>
        (I₁ * ξ f₁) * (I₂ * ξ f₂) * (I₃ * ξ f₃) * (I₄ * ξ f₄)) =
        fun ξ => (I₁ * I₂ * I₃ * I₄) * (ξ f₁ * ξ f₂ * ξ f₃ * ξ f₄) := by
      ext ξ; ring
    rw [hfn, integral_const_mul]
    ring
  rw [hg_eq]
  exact mul_neg_of_pos_of_neg (by positivity) hcum_f_neg

/-! ### 6. Limit properties of accumulation laws of `X_R / √A(R)` -/

/-- Limit properties of any accumulation law `ν` of `X_R / √A(R)` along a specific
sequence `R_j → ∞` (the paper, §4, display `(4.1)`, paired upper bounds, and covariance/moment
convergence). -/
structure AccumLimitData (S : Phi4Setup) (st1 : Step1Result S) (ν : FieldLaw)
    (R : ℕ → ℝ) (hR : ∀ j, 1 ≤ R j) where
  hmean_zero : ∀ f : RealTest, fieldMean ν f = 0
  hmemLp2 : ∀ f : RealTest, MemLp (fun ξ : TemperedField => ξ f) 2 ν.toMeasure
  /-- Convergence of all compactly supported polynomial moments along `R_j → ∞`. -/
  hmoment_tendsto : ∀ P : FieldPoly,
    (∀ k j, HasCompactSupport (P.tests k j : E3 → ℝ)) →
    Tendsto
      (fun j => ∫ ξ, P.eval ξ ∂(rescaledFieldLaw S.criticalLaw (R j)
        (lt_of_lt_of_le zero_lt_one (hR j)) (Real.sqrt (cubeAverage st1.G (R j)))).toMeasure)
      atTop (𝓝 (∫ ξ, P.eval ξ ∂ν.toMeasure))
  /-- Uniform fourth-cumulant lower bound `(8)` for any `d > 0` and smooth probability profiles
  supported in `Q_d`, with constant `c_lim > 0` independent of `d` and the profiles. -/
  c_lim : ℝ
  hc_lim : 0 < c_lim
  hlim_lower : ∀ (G_ν : E3 → ℝ), RepresentsCovDensity ν G_ν →
    ∀ (d : ℝ), 0 < d →
      ∀ q₁ q₂ q₃ q₄ : RealTest,
        IsProfile q₁ → IsProfile q₂ → IsProfile q₃ → IsProfile q₄ →
        tsupport (q₁ : E3 → ℝ) ⊆ cube d → tsupport (q₂ : E3 → ℝ) ⊆ cube d →
        tsupport (q₃ : E3 → ℝ) ⊆ cube d → tsupport (q₄ : E3 → ℝ) ⊆ cube d →
        c_lim * (cubeAverage G_ν d) ^ 2 ≤
          (-1 / 2 : ℝ) * fieldFourthCumulant ν q₁ q₂ q₃ q₄
  /-- Paired upper bounds for `ν` on nonnegative tests. -/
  hpaired_upper : ∀ q₁ q₂ q₃ q₄ : RealTest,
    (∀ x, 0 ≤ q₁ x) → (∀ x, 0 ≤ q₂ x) → (∀ x, 0 ≤ q₃ x) → (∀ x, 0 ≤ q₄ x) →
    let D := (-1 / 2 : ℝ) * fieldFourthCumulant ν q₁ q₂ q₃ q₄
    0 ≤ D ∧
    D ≤ fieldCov ν q₁ q₂ * fieldCov ν q₃ q₄ ∧
    D ≤ fieldCov ν q₁ q₃ * fieldCov ν q₂ q₄ ∧
    D ≤ fieldCov ν q₁ q₄ * fieldCov ν q₂ q₃
  /-- Existence of a covariance density `G_ν` with `A_*(d) = lim A(R_j d)/A(R_j)`, `A_*(1) = 1`,
  and local bounds `G_ν(x) ≤ C |x|^{-3/2}` (`|x| ≤ 1`), `G_ν(x) ≤ C / |x|` (`|x| ≥ 1`). -/
  G_ν : E3 → ℝ
  hrep_ν : RepresentsCovDensity ν G_ν
  hA_star_tendsto : ∀ d : ℝ, 0 < d →
    Tendsto (fun j => cubeAverage st1.G (R j * d) / cubeAverage st1.G (R j))
      atTop (𝓝 (cubeAverage G_ν d))
  hA_star_one : cubeAverage G_ν 1 = 1
  hG_ν_bound : ∃ C : ℝ, 0 < C ∧
    ∀ᵐ x : E3 ∂volume,
      0 ≤ G_ν x ∧
      (‖x‖ ≤ 1 → G_ν x ≤ C * ‖x‖ ^ (-(3 / 2 : ℝ))) ∧
      (1 ≤ ‖x‖ → G_ν x ≤ C / ‖x‖)

/-- Weight function `w(x) = min(1, ‖x‖) * (1 + ‖x‖)^(-2)` placing all rescaled kernels in `L²(ℝ³)`. -/
private def kernelWeight (x : E3) : ℝ := min 1 ‖x‖ * (1 + ‖x‖) ^ (-2 : ℝ)

private lemma continuous_kernelWeight : Continuous kernelWeight := by
  unfold kernelWeight
  refine (continuous_const.min continuous_norm).mul ?_
  refine Continuous.rpow_const (continuous_const.add continuous_norm) fun x => ?_
  left
  change 1 + ‖x‖ ≠ 0
  linarith [norm_nonneg x]

private lemma kernelWeight_nn (x : E3) : 0 ≤ kernelWeight x :=
  mul_nonneg (le_min zero_le_one (norm_nonneg x)) (Real.rpow_nonneg (by linarith [norm_nonneg x]) _)

private lemma kernelWeight_pos {x : E3} (hx : x ≠ 0) : 0 < kernelWeight x :=
  mul_pos (lt_min zero_lt_one (norm_pos_iff.mpr hx)) (Real.rpow_pos_of_pos (by linarith [norm_nonneg x]) _)

private lemma kernelWeight_ge_on_annulus {r₁ r₂ : ℝ} {x : E3} (hr₁ : r₁ ≤ ‖x‖) (hr₂ : ‖x‖ ≤ r₂) :
    min 1 r₁ * (1 + r₂) ^ (-2 : ℝ) ≤ kernelWeight x := by
  unfold kernelWeight
  refine mul_le_mul (min_le_min_left 1 hr₁) ?_
    (Real.rpow_nonneg (by linarith [norm_nonneg x]) _) (le_min zero_le_one (norm_nonneg _))
  rw [Real.rpow_neg (by linarith [norm_nonneg x]), Real.rpow_neg (by linarith [norm_nonneg x])]
  exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith [norm_nonneg x]) 2)
    (Real.rpow_le_rpow (by linarith [norm_nonneg x]) (by linarith) (by norm_num))

/-- Step 6a: Weighted `L²(ℝ³)` weak compactness extracts a subsequence `φ` and kernel `G_ν`
converging weakly against every bounded measurable test supported on any annulus `{r₁ ≤ ‖x‖ ≤ r₂}`. -/
private lemma weighted_L2_weak_limit
    (G_seq : ℕ → E3 → ℝ) (C_ker : ℝ) (hC_ker : 0 < C_ker)
    (hG_meas : ∀ j, AEStronglyMeasurable (G_seq j) volume)
    (hG_bdd : ∀ j, ∀ᵐ x : E3 ∂volume,
      0 ≤ G_seq j x ∧
      (‖x‖ ≤ 1 → G_seq j x ≤ C_ker * ‖x‖ ^ (-(3 / 2 : ℝ))) ∧
      (1 ≤ ‖x‖ → G_seq j x ≤ C_ker / ‖x‖)) :
    ∃ (φ : ℕ → ℕ) (G_ν : E3 → ℝ),
      StrictMono φ ∧
      AEStronglyMeasurable G_ν volume ∧
      (∀ {r₁ r₂ : ℝ}, 0 < r₁ → r₁ ≤ r₂ →
        IntegrableOn G_ν {x : E3 | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂} volume) ∧
      (∀ {r₁ r₂ : ℝ}, 0 < r₁ → r₁ ≤ r₂ → ∀ (ψ : E3 → ℝ),
        AEStronglyMeasurable ψ volume → (∃ Bψ, ∀ x, |ψ x| ≤ Bψ) →
        (∀ x, (‖x‖ < r₁ ∨ r₂ < ‖x‖) → ψ x = 0) →
        Tendsto (fun j => ∫ x : E3, G_seq (φ j) x * ψ x) atTop (𝓝 (∫ x : E3, G_ν x * ψ x))) := by
  let U_sq (x : E3) : ℝ :=
    C_ker ^ 2 * ((Metric.closedBall (0 : E3) 1).indicator (fun z => ‖z‖ ^ (-1 : ℝ)) x +
      (Metric.closedBall (0 : E3) 1)ᶜ.indicator (fun z => ‖z‖ ^ (-4 : ℝ)) x)
  have hU_sq_int : Integrable U_sq volume := by
    have h1 : Integrable ((Metric.closedBall (0 : E3) 1).indicator (fun z : E3 => ‖z‖ ^ (-1 : ℝ))) volume := by
      rw [integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
      exact integrableOn_norm_rpow_closedBall (by norm_num) (by norm_num) zero_lt_one
    have h2 : Integrable ((Metric.closedBall (0 : E3) 1)ᶜ.indicator (fun z : E3 => ‖z‖ ^ (-4 : ℝ))) volume := by
      rw [integrable_indicator_iff Metric.isClosed_closedBall.measurableSet.compl]
      exact integrableOn_norm_rpow_compl_closedBall (by norm_num) zero_lt_one
    exact (h1.add h2).const_mul (C_ker ^ 2)
  have hU_sq_nn : ∀ x, 0 ≤ U_sq x := fun x =>
    mul_nonneg (sq_nonneg _) (add_nonneg
      (Set.indicator_nonneg (fun z _ => Real.rpow_nonneg (norm_nonneg z) _) x)
      (Set.indicator_nonneg (fun z _ => Real.rpow_nonneg (norm_nonneg z) _) x))
  have hwG_sq_le : ∀ j, ∀ᵐ x : E3 ∂volume, (kernelWeight x * G_seq j x) ^ 2 ≤ U_sq x := fun j => by
    have hnz : ∀ᵐ x : E3 ∂volume, x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hG_bdd j, hnz] with x ⟨hnn, hlo, hhi⟩ hx0
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    by_cases hx1 : ‖x‖ ≤ 1
    · have hmem : x ∈ Metric.closedBall (0 : E3) 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx1
      have hw_le : kernelWeight x ≤ ‖x‖ := by
        unfold kernelWeight
        rw [min_eq_right hx1]
        have h2 : (1 + ‖x‖) ^ (-2 : ℝ) ≤ 1 := by
          rw [Real.rpow_neg (by linarith), inv_le_one_iff₀]
          right; exact Real.one_le_rpow (by linarith) (by norm_num)
        exact mul_le_of_le_one_right hnx.le h2
      have hprod_le : kernelWeight x * G_seq j x ≤ C_ker * ‖x‖ ^ (-(1 / 2 : ℝ)) := by
        calc kernelWeight x * G_seq j x ≤ ‖x‖ * (C_ker * ‖x‖ ^ (-(3 / 2 : ℝ))) :=
              mul_le_mul hw_le (hlo hx1) hnn hnx.le
          _ = C_ker * (‖x‖ ^ (1 : ℝ) * ‖x‖ ^ (-(3 / 2 : ℝ))) := by rw [Real.rpow_one]; ring
          _ = C_ker * ‖x‖ ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add hnx]; norm_num
      have hsq : (kernelWeight x * G_seq j x) ^ 2 ≤ C_ker ^ 2 * ‖x‖ ^ (-1 : ℝ) := by
        calc (kernelWeight x * G_seq j x) ^ 2
            ≤ (C_ker * ‖x‖ ^ (-(1 / 2 : ℝ))) ^ 2 :=
              pow_le_pow_left₀ (mul_nonneg (kernelWeight_nn x) hnn) hprod_le 2
          _ = C_ker ^ 2 * (‖x‖ ^ (-(1 / 2 : ℝ))) ^ 2 := mul_pow _ _ _
          _ = C_ker ^ 2 * ‖x‖ ^ (-1 : ℝ) := by
              congr 1; rw [← Real.rpow_natCast (‖x‖ ^ _) 2, ← Real.rpow_mul hnx.le]; norm_num
      dsimp [U_sq]
      rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem), add_zero]
      exact hsq
    · push Not at hx1
      have hmem : x ∈ (Metric.closedBall (0 : E3) 1)ᶜ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx1
      have hw_le : kernelWeight x ≤ ‖x‖ ^ (-2 : ℝ) := by
        unfold kernelWeight
        rw [min_eq_left hx1.le, one_mul, Real.rpow_neg (by linarith), Real.rpow_neg hnx.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hnx 2) (Real.rpow_le_rpow hnx.le (by linarith) (by norm_num))
      have hprod_le : kernelWeight x * G_seq j x ≤ C_ker * ‖x‖ ^ (-2 : ℝ) := by
        have hhi1 : G_seq j x ≤ C_ker := (hhi hx1.le).trans (div_le_self hC_ker.le hx1.le)
        calc kernelWeight x * G_seq j x ≤ ‖x‖ ^ (-2 : ℝ) * C_ker :=
              mul_le_mul hw_le hhi1 hnn (Real.rpow_nonneg hnx.le _)
          _ = C_ker * ‖x‖ ^ (-2 : ℝ) := mul_comm _ _
      have hsq : (kernelWeight x * G_seq j x) ^ 2 ≤ C_ker ^ 2 * ‖x‖ ^ (-4 : ℝ) := by
        calc (kernelWeight x * G_seq j x) ^ 2
            ≤ (C_ker * ‖x‖ ^ (-2 : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (mul_nonneg (kernelWeight_nn x) hnn) hprod_le 2
          _ = C_ker ^ 2 * (‖x‖ ^ (-2 : ℝ)) ^ 2 := mul_pow _ _ _
          _ = C_ker ^ 2 * ‖x‖ ^ (-4 : ℝ) := by
              congr 1; rw [← Real.rpow_natCast (‖x‖ ^ _) 2, ← Real.rpow_mul hnx.le]; norm_num
      dsimp [U_sq]
      rw [Set.indicator_of_notMem (by simpa [Metric.mem_closedBall, dist_zero_right] using hx1),
        Set.indicator_of_mem hmem, zero_add]
      exact hsq
  have hwG_memLp : ∀ j, MemLp (fun x => kernelWeight x * G_seq j x) 2 volume := fun j =>
    (memLp_two_iff_integrable_sq (continuous_kernelWeight.aestronglyMeasurable.mul (hG_meas j))).mpr <|
      hU_sq_int.mono' ((continuous_kernelWeight.aestronglyMeasurable.mul (hG_meas j)).pow 2)
        ((hwG_sq_le j).mono fun x hx => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hx)
  let u : ℕ → Lp ℝ 2 (volume : Measure E3) := fun j => (hwG_memLp j).toLp (fun x => kernelWeight x * G_seq j x)
  let M : ℝ := Real.sqrt (∫ x : E3, U_sq x)
  have hu_bdd : ∀ j, ‖u j‖ ≤ M := fun j => by
    have hsq : ‖u j‖ ^ 2 ≤ ∫ x : E3, U_sq x := by
      have h1 : ‖u j‖ ^ 2 = ∫ x : E3, (kernelWeight x * G_seq j x) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(hwG_memLp j).coeFn_toLp] with x hx
        change inner ℝ ((u j : E3 → ℝ) x) ((u j : E3 → ℝ) x) = (kernelWeight x * G_seq j x) ^ 2
        rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      rw [h1]
      exact integral_mono_ae
        ((memLp_two_iff_integrable_sq (continuous_kernelWeight.aestronglyMeasurable.mul (hG_meas j))).mp (hwG_memLp j))
        hU_sq_int (hwG_sq_le j)
    have hnn : 0 ≤ ∫ x : E3, U_sq x := integral_nonneg hU_sq_nn
    exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (hsq.trans_eq (Real.sq_sqrt hnn).symm)
  obtain ⟨v, φ, hφ, _, hv_weak⟩ := hilbert_weak_subseq (Real.sqrt_nonneg _) hu_bdd
  let G_ν (x : E3) : ℝ := (kernelWeight x)⁻¹ * (v : E3 → ℝ) x
  have hG_ν_meas : AEStronglyMeasurable G_ν volume :=
    continuous_kernelWeight.measurable.inv.aestronglyMeasurable.mul (Lp.memLp v).aestronglyMeasurable
  refine ⟨φ, G_ν, hφ, hG_ν_meas, ?_, ?_⟩
  · intro r₁ r₂ hr₁ hr₂
    let Am : Set E3 := {x : E3 | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}
    have hAm_meas : MeasurableSet Am :=
      (measurableSet_le measurable_const continuous_norm.measurable).inter
        (measurableSet_le continuous_norm.measurable measurable_const)
    have hsub_ball : Am ⊆ Metric.closedBall (0 : E3) r₂ := fun x hx => by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hx.2
    have hfin : volume Am < ⊤ :=
      lt_of_le_of_lt (measure_mono hsub_ball) (measure_closedBall_lt_top (x := (0 : E3)) (r := r₂))
    haveI : IsFiniteMeasure (volume.restrict Am) := ⟨by simpa [Measure.restrict_apply_univ] using hfin⟩
    have hv_int_Am : IntegrableOn (v : E3 → ℝ) Am volume := ((Lp.memLp v).restrict Am).integrable one_le_two
    have hwmin : 0 < min 1 r₁ * (1 + r₂) ^ (-2 : ℝ) :=
      mul_pos (lt_min zero_lt_one hr₁) (Real.rpow_pos_of_pos (by linarith) _)
    refine (hv_int_Am.norm.const_mul (min 1 r₁ * (1 + r₂) ^ (-2 : ℝ))⁻¹).mono' hG_ν_meas.restrict ?_
    refine (ae_restrict_iff' hAm_meas).mpr (Eventually.of_forall fun x hx => ?_)
    change |(kernelWeight x)⁻¹ * (v : E3 → ℝ) x| ≤ (min 1 r₁ * (1 + r₂) ^ (-2 : ℝ))⁻¹ * |(v : E3 → ℝ) x|
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (kernelWeight_nn x))]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hwmin (kernelWeight_ge_on_annulus hx.1 hx.2)) (abs_nonneg _)
  · intro r₁ r₂ hr₁ hr₂ ψ hψ_meas ⟨Bψ, hBψ⟩ hψ_supp
    let χ (x : E3) : ℝ := (kernelWeight x)⁻¹ * ψ x
    let wmin : ℝ := min 1 r₁ * (1 + r₂) ^ (-2 : ℝ)
    have hwmin : 0 < wmin := mul_pos (lt_min zero_lt_one hr₁) (Real.rpow_pos_of_pos (by linarith) _)
    have hχ_memLp : MemLp χ 2 volume := by
      have hdom : ∀ x : E3, |χ x| ≤ (Metric.closedBall (0 : E3) r₂).indicator (fun _ => wmin⁻¹ * |Bψ|) x := by
        intro x
        by_cases hx : r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂
        · have hmem : x ∈ Metric.closedBall (0 : E3) r₂ := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hx.2
          rw [Set.indicator_of_mem hmem]
          dsimp [χ]
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (kernelWeight_nn x))]
          exact mul_le_mul (inv_anti₀ hwmin (kernelWeight_ge_on_annulus hx.1 hx.2))
            ((hBψ x).trans (le_abs_self _)) (abs_nonneg _) (inv_nonneg.mpr hwmin.le)
        · have hψ0 : ψ x = 0 := hψ_supp x (by by_contra hnot; push Not at hnot; exact hx hnot)
          simp only [χ, hψ0, mul_zero, abs_zero]
          exact Set.indicator_nonneg (fun _ _ => by positivity) x
      refine (memLp_indicator_const 2 Metric.isClosed_closedBall.measurableSet.nullMeasurableSet
        (wmin⁻¹ * |Bψ|) (Or.inr measure_closedBall_lt_top.ne)).mono'
        (continuous_kernelWeight.measurable.inv.aestronglyMeasurable.mul hψ_meas)
        (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hdom x)
    have hlim := hv_weak (hχ_memLp.toLp χ)
    have hlhs : ∀ j, inner ℝ (u (φ j)) (hχ_memLp.toLp χ) = ∫ x : E3, G_seq (φ j) x * ψ x := fun j => by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      have hnz : ∀ᵐ x : E3 ∂volume, x ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [(hwG_memLp (φ j)).coeFn_toLp, hχ_memLp.coeFn_toLp, hnz] with x hu_x hχ_x hx0
      change inner ℝ ((u (φ j) : E3 → ℝ) x) ((hχ_memLp.toLp χ : E3 → ℝ) x) = G_seq (φ j) x * ψ x
      rw [hu_x, hχ_x, RCLike.inner_apply, conj_trivial]
      dsimp [χ]
      have hwx : kernelWeight x ≠ 0 := (kernelWeight_pos hx0).ne'
      field_simp
    have hrhs : inner ℝ v (hχ_memLp.toLp χ) = ∫ x : E3, G_ν x * ψ x := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hχ_memLp.coeFn_toLp] with x hχ_x
      change inner ℝ ((v : E3 → ℝ) x) ((hχ_memLp.toLp χ : E3 → ℝ) x) = G_ν x * ψ x
      rw [hχ_x, RCLike.inner_apply, conj_trivial]
      dsimp [χ, G_ν]; ring
    simp_rw [hlhs] at hlim
    rwa [hrhs] at hlim

/-- Step 6b: Transfer a.e. pointwise upper/lower bounds from `G_seq` to `G_ν` via annulus testing. -/
private lemma kernel_bound_of_weak_annulus
    {G_seq : ℕ → E3 → ℝ} {G_ν : E3 → ℝ} {C_ker : ℝ} (hC_ker : 0 < C_ker)
    (hG_meas : ∀ j, AEStronglyMeasurable (G_seq j) volume)
    (hG_bdd : ∀ j, ∀ᵐ x : E3 ∂volume,
      0 ≤ G_seq j x ∧
      (‖x‖ ≤ 1 → G_seq j x ≤ C_ker * ‖x‖ ^ (-(3 / 2 : ℝ))) ∧
      (1 ≤ ‖x‖ → G_seq j x ≤ C_ker / ‖x‖))
    (hG_ν_meas : AEStronglyMeasurable G_ν volume)
    (hG_ν_int_ann : ∀ {r₁ r₂ : ℝ}, 0 < r₁ → r₁ ≤ r₂ →
      IntegrableOn G_ν {x : E3 | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂} volume)
    (hweak_annulus : ∀ {r₁ r₂ : ℝ}, 0 < r₁ → r₁ ≤ r₂ → ∀ (ψ : E3 → ℝ),
      AEStronglyMeasurable ψ volume → (∃ Bψ, ∀ x, |ψ x| ≤ Bψ) →
      (∀ x, (‖x‖ < r₁ ∨ r₂ < ‖x‖) → ψ x = 0) →
      Tendsto (fun j => ∫ x : E3, G_seq j x * ψ x) atTop (𝓝 (∫ x : E3, G_ν x * ψ x))) :
    ∀ᵐ x : E3 ∂volume,
      0 ≤ G_ν x ∧
      (‖x‖ ≤ 1 → G_ν x ≤ C_ker * ‖x‖ ^ (-(3 / 2 : ℝ))) ∧
      (1 ≤ ‖x‖ → G_ν x ≤ C_ker / ‖x‖) := by
  let U (x : E3) : ℝ := if ‖x‖ ≤ 1 then C_ker * ‖x‖ ^ (-(3 / 2 : ℝ)) else C_ker / ‖x‖
  have hU_meas : Measurable U :=
    Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
      (measurable_const.mul (continuous_norm.measurable.pow_const _))
      (measurable_const.div continuous_norm.measurable)
  have hann : ∀ m : ℕ, ∀ᵐ x : E3 ∂volume,
      (1 / ((m : ℝ) + 1) ≤ ‖x‖ ∧ ‖x‖ ≤ (m : ℝ) + 1) → 0 ≤ G_ν x ∧ G_ν x ≤ U x := by
    intro m
    let r₁ : ℝ := 1 / ((m : ℝ) + 1)
    let r₂ : ℝ := (m : ℝ) + 1
    have hr₁ : 0 < r₁ := by positivity
    have hr₂ : r₁ ≤ r₂ := by
      dsimp [r₁, r₂]
      have : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith
      exact (div_le_one (by positivity)).mpr this |>.trans this
    let Am : Set E3 := {x : E3 | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}
    have hAm_meas : MeasurableSet Am :=
      (measurableSet_le measurable_const continuous_norm.measurable).inter
        (measurableSet_le continuous_norm.measurable measurable_const)
    have hG_ν_int_Am : IntegrableOn G_ν Am volume := hG_ν_int_ann hr₁ hr₂
    have hU_int_Am : IntegrableOn U Am volume := by
      have hsub_ball : Am ⊆ Metric.closedBall (0 : E3) r₂ := fun x hx => by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hx.2
      have hfin : volume Am < ⊤ :=
        lt_of_le_of_lt (measure_mono hsub_ball) (measure_closedBall_lt_top (x := (0 : E3)) (r := r₂))
      have hUbdd : ∀ x ∈ Am, ‖U x‖ ≤ C_ker * max (r₁ ^ (-(3 / 2 : ℝ))) r₁⁻¹ := fun x hx => by
        rw [Real.norm_eq_abs]
        dsimp [U]
        split_ifs with h1
        · rw [abs_of_nonneg (mul_nonneg hC_ker.le (Real.rpow_nonneg (norm_nonneg _) _))]
          refine mul_le_mul_of_nonneg_left ?_ hC_ker.le
          refine le_trans ?_ (le_max_left _ _)
          rw [Real.rpow_neg (norm_nonneg _), Real.rpow_neg hr₁.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hr₁ _) (Real.rpow_le_rpow hr₁.le hx.1 (by norm_num))
        · rw [abs_of_nonneg (div_nonneg hC_ker.le (norm_nonneg _)), div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left ((inv_anti₀ hr₁ hx.1).trans (le_max_right _ _)) hC_ker.le
      exact (integrableOn_const (C := C_ker * max (r₁ ^ (-(3 / 2 : ℝ))) r₁⁻¹) (hs := hfin.ne)).mono'
        hU_meas.aestronglyMeasurable.restrict ((ae_restrict_iff' hAm_meas).mpr (Eventually.of_forall hUbdd))
    have hset_bounds : ∀ E : Set E3, MeasurableSet E → E ⊆ Am →
        0 ≤ ∫ x in E, G_ν x ∧ ∫ x in E, G_ν x ≤ ∫ x in E, U x := by
      intro E hE hEsub
      have hlim := hweak_annulus hr₁ hr₂ (E.indicator (fun _ => (1 : ℝ)))
        (aestronglyMeasurable_const.indicator hE) ⟨1, fun x => by by_cases hx : x ∈ E <;> simp [hx]⟩
        (fun x hx => Set.indicator_of_notMem (fun hxE => by
          have := hEsub hxE; rcases hx with h | h <;> linarith [this.1, this.2]) _)
      have hlhs_eq : ∀ j, (∫ x : E3, G_seq j x * E.indicator (fun _ => (1 : ℝ)) x) = ∫ x in E, G_seq j x := fun j => by
        rw [← integral_indicator hE]; congr 1; ext x; by_cases hx : x ∈ E <;> simp [hx]
      have hrhs_eq : (∫ x : E3, G_ν x * E.indicator (fun _ => (1 : ℝ)) x) = ∫ x in E, G_ν x := by
        rw [← integral_indicator hE]; congr 1; ext x; by_cases hx : x ∈ E <;> simp [hx]
      simp_rw [hlhs_eq] at hlim; rw [hrhs_eq] at hlim
      have hseq_nn : ∀ j, 0 ≤ ∫ x in E, G_seq j x := fun j =>
        setIntegral_nonneg_of_ae ((hG_bdd j).mono fun x hx => hx.1)
      have hseq_le : ∀ j, ∫ x in E, G_seq j x ≤ ∫ x in E, U x := fun j => by
        have hae : ∀ᵐ x : E3 ∂volume.restrict E, G_seq j x ≤ U x :=
          ae_restrict_of_ae ((hG_bdd j).mono fun x ⟨_, hlo, hhi⟩ => by
            dsimp [U]
            by_cases h1 : ‖x‖ ≤ 1
            · rw [if_pos h1]; exact hlo h1
            · rw [if_neg h1]; exact hhi (le_of_not_ge h1))
        have hG_int_E : IntegrableOn (G_seq j) E volume :=
          (hU_int_Am.mono_set hEsub).mono' (hG_meas j).restrict
            (ae_restrict_of_ae ((hG_bdd j).mono fun x ⟨hnn, hlo, hhi⟩ => by
              rw [Real.norm_of_nonneg hnn]
              dsimp [U]
              by_cases h1 : ‖x‖ ≤ 1
              · rw [if_pos h1]; exact hlo h1
              · rw [if_neg h1]; exact hhi (le_of_not_ge h1)))
        exact integral_mono_ae hG_int_E (hU_int_Am.mono_set hEsub) hae
      exact ⟨ge_of_tendsto hlim (Eventually.of_forall hseq_nn),
        le_of_tendsto hlim (Eventually.of_forall hseq_le)⟩
    let G_m : E3 → ℝ := hG_ν_meas.mk G_ν
    have hGm_meas : Measurable G_m := hG_ν_meas.stronglyMeasurable_mk.measurable
    have hGm_ae : G_ν =ᵐ[volume] G_m := hG_ν_meas.ae_eq_mk
    have hnn_ae : ∀ᵐ x : E3 ∂volume, x ∈ Am → 0 ≤ G_m x := by
      let Eneg : Set E3 := Am ∩ {x : E3 | G_m x < 0}
      have hEneg_meas : MeasurableSet Eneg := hAm_meas.inter (measurableSet_lt hGm_meas measurable_const)
      have hvol0 : volume Eneg = 0 := by
        by_contra hne
        have hpos : 0 < ∫ x in Eneg, -G_m x := by
          have hint : IntegrableOn (fun x => -G_m x) Eneg volume :=
            ((hG_ν_int_Am.mono_set Set.inter_subset_left).congr_fun_ae (ae_restrict_of_ae hGm_ae)).neg
          exact (setIntegral_pos_iff_support_of_nonneg_ae
            ((ae_restrict_iff' hEneg_meas).mpr (Eventually.of_forall fun x hx => by
              have hlt : G_m x < 0 := hx.2
              show (0 : ℝ) ≤ -G_m x; linarith))
            hint).mpr (by
              have hsupp : Function.support (fun x => -G_m x) ∩ Eneg = Eneg := by
                ext x; simp only [Set.mem_inter_iff, Function.mem_support, neg_ne_zero, and_iff_right_iff_imp]
                intro hx; exact ne_of_lt hx.2
              rw [hsupp]; exact pos_iff_ne_zero.mpr hne)
        have hge0 := (hset_bounds Eneg hEneg_meas Set.inter_subset_left).1
        have heq : ∫ x in Eneg, G_ν x = ∫ x in Eneg, G_m x :=
          setIntegral_congr_ae hEneg_meas (hGm_ae.mono fun x hx _ => hx)
        rw [integral_neg] at hpos; linarith
      rw [ae_iff]
      refine measure_mono_null (fun x hx => ?_) hvol0
      simp only [Set.mem_ofPred_eq, not_imp, not_le] at hx
      exact ⟨hx.1, hx.2⟩
    have hle_ae : ∀ᵐ x : E3 ∂volume, x ∈ Am → G_m x ≤ U x := by
      let Epos : Set E3 := Am ∩ {x : E3 | U x < G_m x}
      have hEpos_meas : MeasurableSet Epos := hAm_meas.inter (measurableSet_lt hU_meas hGm_meas)
      have hvol0 : volume Epos = 0 := by
        by_contra hne
        have hpos : 0 < ∫ x in Epos, (G_m x - U x) := by
          have hint : IntegrableOn (fun x => G_m x - U x) Epos volume :=
            ((hG_ν_int_Am.mono_set Set.inter_subset_left).congr_fun_ae (ae_restrict_of_ae hGm_ae)).sub
              (hU_int_Am.mono_set Set.inter_subset_left)
          exact (setIntegral_pos_iff_support_of_nonneg_ae
            ((ae_restrict_iff' hEpos_meas).mpr (Eventually.of_forall fun x hx => by
              have hlt : U x < G_m x := hx.2
              show (0 : ℝ) ≤ G_m x - U x; linarith))
            hint).mpr (by
              have hsupp : Function.support (fun x => G_m x - U x) ∩ Epos = Epos := by
                ext x; simp only [Set.mem_inter_iff, Function.mem_support, sub_ne_zero, and_iff_right_iff_imp]
                intro hx; exact ne_of_gt hx.2
              rw [hsupp]; exact pos_iff_ne_zero.mpr hne)
        have hle := (hset_bounds Epos hEpos_meas Set.inter_subset_left).2
        have heq : ∫ x in Epos, G_ν x = ∫ x in Epos, G_m x :=
          setIntegral_congr_ae hEpos_meas (hGm_ae.mono fun x hx _ => hx)
        rw [integral_sub ((hG_ν_int_Am.mono_set Set.inter_subset_left).congr_fun_ae (ae_restrict_of_ae hGm_ae))
          (hU_int_Am.mono_set Set.inter_subset_left)] at hpos
        linarith
      rw [ae_iff]
      refine measure_mono_null (fun x hx => ?_) hvol0
      simp only [Set.mem_ofPred_eq, not_imp, not_le] at hx
      exact ⟨hx.1, hx.2⟩
    filter_upwards [hGm_ae, hnn_ae, hle_ae] with x hEq h1 h2 hx
    rw [hEq]; exact ⟨h1 hx, h2 hx⟩
  have hnz : ∀ᵐ x : E3 ∂volume, x ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [ae_all_iff.mpr hann, hnz] with x hall hx0
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  obtain ⟨m, hm⟩ := exists_nat_gt (max (‖x‖⁻¹) ‖x‖)
  have hmem : 1 / ((m : ℝ) + 1) ≤ ‖x‖ ∧ ‖x‖ ≤ (m : ℝ) + 1 := by
    constructor
    · rw [div_le_iff₀ (by positivity)]
      have h1 : ‖x‖⁻¹ < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm
      have h2 := mul_lt_mul_of_pos_left h1 hnx
      rw [mul_inv_cancel₀ hnx.ne'] at h2; nlinarith
    · have h1 : ‖x‖ < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm; linarith
  obtain ⟨hnn, hleU⟩ := hall m hmem
  refine ⟨hnn, fun h1 => ?_, fun h1 => ?_⟩
  · simpa [U, h1] using hleU
  · by_cases hlt : ‖x‖ ≤ 1
    · have heq1 : ‖x‖ = 1 := le_antisymm hlt h1
      simpa [U, hlt, heq1] using hleU
    · simpa [U, hlt] using hleU

/-- Step 6c: Upgrade weak annulus convergence to all bounded `L¹` test functions `ψ : E3 → ℝ`. -/
private lemma weak_L1_bdd_of_annulus
    {G_seq : ℕ → E3 → ℝ} {G_ν : E3 → ℝ} {C_ker : ℝ} (hC_ker : 0 < C_ker)
    (hG_meas : ∀ j, AEStronglyMeasurable (G_seq j) volume)
    (hG_bdd : ∀ j, ∀ᵐ x : E3 ∂volume,
      0 ≤ G_seq j x ∧
      (‖x‖ ≤ 1 → G_seq j x ≤ C_ker * ‖x‖ ^ (-(3 / 2 : ℝ))) ∧
      (1 ≤ ‖x‖ → G_seq j x ≤ C_ker / ‖x‖))
    (hG_ν_meas : AEStronglyMeasurable G_ν volume)
    (hG_ν_bdd : ∀ᵐ x : E3 ∂volume,
      0 ≤ G_ν x ∧
      (‖x‖ ≤ 1 → G_ν x ≤ C_ker * ‖x‖ ^ (-(3 / 2 : ℝ))) ∧
      (1 ≤ ‖x‖ → G_ν x ≤ C_ker / ‖x‖))
    (hweak_annulus : ∀ {r₁ r₂ : ℝ}, 0 < r₁ → r₁ ≤ r₂ → ∀ (ψ : E3 → ℝ),
      AEStronglyMeasurable ψ volume → (∃ Bψ, ∀ x, |ψ x| ≤ Bψ) →
      (∀ x, (‖x‖ < r₁ ∨ r₂ < ‖x‖) → ψ x = 0) →
      Tendsto (fun j => ∫ x : E3, G_seq j x * ψ x) atTop (𝓝 (∫ x : E3, G_ν x * ψ x)))
    (ψ : E3 → ℝ) (hψ_int : Integrable ψ volume) (hψ_bdd : ∃ Bψ, 0 ≤ Bψ ∧ ∀ x, |ψ x| ≤ Bψ) :
    Tendsto (fun j => ∫ x : E3, G_seq j x * ψ x) atTop (𝓝 (∫ x : E3, G_ν x * ψ x)) := by
  obtain ⟨Bψ, hBψ0, hBψ⟩ := hψ_bdd
  let I₁ : ℝ := ∫ x in Metric.closedBall (0 : E3) 1, ‖x‖ ^ (-(3 / 2 : ℝ))
  have hI₁_int : IntegrableOn (fun x : E3 => ‖x‖ ^ (-(3 / 2 : ℝ))) (Metric.closedBall (0 : E3) 1) volume :=
    integrableOn_norm_rpow_closedBall (by norm_num) (by norm_num) zero_lt_one
  have hI₁_nn : 0 ≤ I₁ := setIntegral_nonneg Metric.isClosed_closedBall.measurableSet
    fun x _ => Real.rpow_nonneg (norm_nonneg x) _
  have hball_scale : ∀ r : ℝ, 0 < r →
      ∫ x in Metric.closedBall (0 : E3) r, ‖x‖ ^ (-(3 / 2 : ℝ)) = r ^ ((3 / 2 : ℝ)) * I₁ := by
    intro r hr
    have hdim : Module.finrank ℝ E3 = 3 := by simp [E3]
    have hset : (fun x : E3 => r • x) ⁻¹' Metric.closedBall (0 : E3) r = Metric.closedBall (0 : E3) 1 := by
      ext x; simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg hr.le]
      exact mul_le_iff_le_one_right hr
    have h1 := Measure.integral_comp_smul (volume : Measure E3)
      ((Metric.closedBall (0 : E3) r).indicator (fun z : E3 => ‖z‖ ^ (-(3 / 2 : ℝ)))) r
    rw [hdim, smul_eq_mul, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hr.le 3))] at h1
    have hlhs : (fun x : E3 => (Metric.closedBall (0 : E3) r).indicator (fun z => ‖z‖ ^ (-(3 / 2 : ℝ))) (r • x)) =
        fun x => r ^ (-(3 / 2 : ℝ)) * (Metric.closedBall (0 : E3) 1).indicator (fun z => ‖z‖ ^ (-(3 / 2 : ℝ))) x := by
      ext x
      by_cases hx : x ∈ Metric.closedBall (0 : E3) 1
      · have hrx : r • x ∈ Metric.closedBall (0 : E3) r := by rwa [← hset] at hx
        rw [Set.indicator_of_mem hrx, Set.indicator_of_mem hx, norm_smul, Real.norm_of_nonneg hr.le,
          Real.mul_rpow hr.le (norm_nonneg x)]
      · have hrx : r • x ∉ Metric.closedBall (0 : E3) r := by rwa [← hset] at hx
        rw [Set.indicator_of_notMem hrx, Set.indicator_of_notMem hx, mul_zero]
    rw [hlhs, integral_const_mul, integral_indicator Metric.isClosed_closedBall.measurableSet,
      integral_indicator Metric.isClosed_closedBall.measurableSet] at h1
    have h2 : r ^ (3 : ℕ) * (r ^ (-(3 / 2 : ℝ)) * I₁) =
        ∫ x in Metric.closedBall (0 : E3) r, ‖x‖ ^ (-(3 / 2 : ℝ)) := by
      have hmul := congrArg (fun t => r ^ (3 : ℕ) * t) h1
      rw [← mul_assoc (r ^ (3 : ℕ)) ((r ^ (3 : ℕ))⁻¹), mul_inv_cancel₀ (pow_ne_zero 3 hr.ne'), one_mul] at hmul
      exact hmul
    rw [← h2, ← mul_assoc, ← Real.rpow_natCast r 3, ← Real.rpow_add hr]
    norm_num
  have htail : ∀ (H : E3 → ℝ), AEStronglyMeasurable H volume →
      (∀ᵐ x : E3 ∂volume, 0 ≤ H x ∧ (‖x‖ ≤ 1 → H x ≤ C_ker * ‖x‖ ^ (-(3 / 2 : ℝ))) ∧
        (1 ≤ ‖x‖ → H x ≤ C_ker / ‖x‖)) →
      ∀ (r₁ r₂ : ℝ), 0 < r₁ → r₁ ≤ 1 → 1 ≤ r₂ →
      |(∫ x : E3, H x * ψ x) -
          (∫ x : E3, H x * ({x : E3 | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}.indicator ψ x))| ≤
        C_ker * Bψ * r₁ ^ (3 / 2 : ℝ) * I₁ + C_ker * ∫ x in (Metric.closedBall (0 : E3) r₂)ᶜ, |ψ x| := by
    intro H hH_meas hH_bdd r₁ r₂ hr₁ hr₁1 hr₂1
    have hdom : Integrable (fun x : E3 =>
        C_ker * Bψ * (Metric.closedBall (0 : E3) 1).indicator (fun z => ‖z‖ ^ (-(3 / 2 : ℝ))) x +
        C_ker * |ψ x|) volume :=
      (((integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr hI₁_int).const_mul _).add
        (hψ_int.abs.const_mul C_ker)
    have hHψ_int : Integrable (fun x : E3 => H x * ψ x) volume := by
      refine hdom.mono' (hH_meas.mul hψ_int.aestronglyMeasurable) (hH_bdd.mono fun x ⟨hnn, hlo, hhi⟩ => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
      by_cases hx1 : ‖x‖ ≤ 1
      · have hmem : x ∈ Metric.closedBall (0 : E3) 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx1
        rw [Set.indicator_of_mem hmem]
        have h1 : H x * |ψ x| ≤ (C_ker * ‖x‖ ^ (-(3 / 2 : ℝ))) * Bψ :=
          mul_le_mul (hlo hx1) (hBψ x) (abs_nonneg _) (mul_nonneg hC_ker.le (Real.rpow_nonneg (norm_nonneg _) _))
        have h2 : 0 ≤ C_ker * |ψ x| := mul_nonneg hC_ker.le (abs_nonneg _)
        linarith
      · push Not at hx1
        have h1 : H x * |ψ x| ≤ C_ker * |ψ x| :=
          mul_le_mul_of_nonneg_right ((hhi hx1.le).trans (div_le_self hC_ker.le hx1.le)) (abs_nonneg _)
        have h2 : 0 ≤ C_ker * Bψ * (Metric.closedBall (0 : E3) 1).indicator (fun z => ‖z‖ ^ (-(3 / 2 : ℝ))) x :=
          mul_nonneg (mul_nonneg hC_ker.le hBψ0)
            (Set.indicator_nonneg (fun z _ => Real.rpow_nonneg (norm_nonneg z) _) x)
        linarith
    let Am : Set E3 := {x : E3 | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}
    have hAm_meas : MeasurableSet Am :=
      (measurableSet_le measurable_const continuous_norm.measurable).inter
        (measurableSet_le continuous_norm.measurable measurable_const)
    have hHψ_Am : Integrable (fun x : E3 => H x * Am.indicator ψ x) volume := by
      have : (fun x : E3 => H x * Am.indicator ψ x) = Am.indicator (fun x => H x * ψ x) := by
        ext x; by_cases hx : x ∈ Am <;> simp [hx]
      rw [this]; exact hHψ_int.indicator hAm_meas
    rw [← integral_sub hHψ_int hHψ_Am]
    have hsub_dom : ∀ᵐ x : E3 ∂volume,
        |H x * ψ x - H x * Am.indicator ψ x| ≤
          C_ker * Bψ * (Metric.closedBall (0 : E3) r₁).indicator (fun z => ‖z‖ ^ (-(3 / 2 : ℝ))) x +
          C_ker * (Metric.closedBall (0 : E3) r₂)ᶜ.indicator (fun z => |ψ z|) x := by
      filter_upwards [hH_bdd] with x ⟨hnn, hlo, hhi⟩
      by_cases hx : x ∈ Am
      · rw [Set.indicator_of_mem hx, sub_self, abs_zero]
        exact add_nonneg
          (mul_nonneg (mul_nonneg hC_ker.le hBψ0)
            (Set.indicator_nonneg (fun z _ => Real.rpow_nonneg (norm_nonneg z) _) x))
          (mul_nonneg hC_ker.le (Set.indicator_nonneg (fun z _ => abs_nonneg _) x))
      · rw [Set.indicator_of_notMem hx, mul_zero, sub_zero, abs_mul, abs_of_nonneg hnn]
        have hcase : ‖x‖ < r₁ ∨ r₂ < ‖x‖ := by by_contra hnot; push Not at hnot; exact hx hnot
        rcases hcase with hlt | hgt
        · have hmem : x ∈ Metric.closedBall (0 : E3) r₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hlt.le
          rw [Set.indicator_of_mem hmem]
          have h1 : H x * |ψ x| ≤ C_ker * Bψ * ‖x‖ ^ (-(3 / 2 : ℝ)) := by
            calc H x * |ψ x| ≤ (C_ker * ‖x‖ ^ (-(3 / 2 : ℝ))) * Bψ :=
                  mul_le_mul (hlo (hlt.le.trans hr₁1)) (hBψ x) (abs_nonneg _)
                    (mul_nonneg hC_ker.le (Real.rpow_nonneg (norm_nonneg _) _))
              _ = C_ker * Bψ * ‖x‖ ^ (-(3 / 2 : ℝ)) := by ring
          have h2 : 0 ≤ C_ker * (Metric.closedBall (0 : E3) r₂)ᶜ.indicator (fun z => |ψ z|) x :=
            mul_nonneg hC_ker.le (Set.indicator_nonneg (fun z _ => abs_nonneg _) x)
          linarith
        · have hmem : x ∈ (Metric.closedBall (0 : E3) r₂)ᶜ := by simpa [Metric.mem_closedBall, dist_zero_right] using hgt
          rw [Set.indicator_of_mem hmem]
          have h1 : H x * |ψ x| ≤ C_ker * |ψ x| :=
            mul_le_mul_of_nonneg_right ((hhi (hr₂1.trans hgt.le)).trans (div_le_self hC_ker.le (hr₂1.trans hgt.le))) (abs_nonneg _)
          have h2 : 0 ≤ C_ker * Bψ * (Metric.closedBall (0 : E3) r₁).indicator (fun z => ‖z‖ ^ (-(3 / 2 : ℝ))) x :=
            mul_nonneg (mul_nonneg hC_ker.le hBψ0)
              (Set.indicator_nonneg (fun z _ => Real.rpow_nonneg (norm_nonneg z) _) x)
          linarith
    have hrhs_int : Integrable (fun x : E3 =>
        C_ker * Bψ * (Metric.closedBall (0 : E3) r₁).indicator (fun z => ‖z‖ ^ (-(3 / 2 : ℝ))) x +
        C_ker * (Metric.closedBall (0 : E3) r₂)ᶜ.indicator (fun z => |ψ z|) x) volume :=
      (((integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
        (integrableOn_norm_rpow_closedBall (by norm_num) (by norm_num) hr₁)).const_mul _).add
        ((hψ_int.abs.indicator Metric.isClosed_closedBall.measurableSet.compl).const_mul C_ker)
    calc |∫ x : E3, (H x * ψ x - H x * Am.indicator ψ x)|
        ≤ ∫ x : E3, |H x * ψ x - H x * Am.indicator ψ x| := abs_integral_le_integral_abs
      _ ≤ ∫ x : E3, (C_ker * Bψ * (Metric.closedBall (0 : E3) r₁).indicator (fun z => ‖z‖ ^ (-(3 / 2 : ℝ))) x +
            C_ker * (Metric.closedBall (0 : E3) r₂)ᶜ.indicator (fun z => |ψ z|) x) :=
          integral_mono_ae (hHψ_int.sub hHψ_Am).abs hrhs_int hsub_dom
      _ = C_ker * Bψ * r₁ ^ (3 / 2 : ℝ) * I₁ + C_ker * ∫ x in (Metric.closedBall (0 : E3) r₂)ᶜ, |ψ x| := by
          rw [integral_add (((integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
              (integrableOn_norm_rpow_closedBall (by norm_num) (by norm_num) hr₁)).const_mul _)
              ((hψ_int.abs.indicator Metric.isClosed_closedBall.measurableSet.compl).const_mul C_ker),
            integral_const_mul, integral_const_mul,
            integral_indicator Metric.isClosed_closedBall.measurableSet,
            integral_indicator Metric.isClosed_closedBall.measurableSet.compl,
            hball_scale r₁ hr₁]
          ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  let r₁ : ℝ := min 1 ((ε / (6 * (C_ker * Bψ * I₁ + 1))) ^ ((2 / 3 : ℝ)))
  have hr₁ : 0 < r₁ := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
  have hr₁1 : r₁ ≤ 1 := min_le_left _ _
  have hr₁_bound : C_ker * Bψ * r₁ ^ (3 / 2 : ℝ) * I₁ < ε / 6 := by
    have h1 : r₁ ^ (3 / 2 : ℝ) ≤ ε / (6 * (C_ker * Bψ * I₁ + 1)) := by
      have hle := min_le_right 1 ((ε / (6 * (C_ker * Bψ * I₁ + 1))) ^ ((2 / 3 : ℝ)))
      calc r₁ ^ (3 / 2 : ℝ)
          ≤ ((ε / (6 * (C_ker * Bψ * I₁ + 1))) ^ ((2 / 3 : ℝ))) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow hr₁.le hle (by norm_num)
        _ = ε / (6 * (C_ker * Bψ * I₁ + 1)) := by rw [← Real.rpow_mul (by positivity)]; norm_num
    have h2 : C_ker * Bψ * I₁ * r₁ ^ (3 / 2 : ℝ) ≤
        C_ker * Bψ * I₁ * (ε / (6 * (C_ker * Bψ * I₁ + 1))) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : C_ker * Bψ * I₁ * (ε / (6 * (C_ker * Bψ * I₁ + 1))) < ε / 6 := by
      have hpos : 0 < C_ker * Bψ * I₁ + 1 := by positivity
      have hrew : C_ker * Bψ * I₁ * (ε / (6 * (C_ker * Bψ * I₁ + 1))) =
          ((C_ker * Bψ * I₁) / (C_ker * Bψ * I₁ + 1)) * (ε / 6) := by field_simp
      rw [hrew]
      have hfrac : (C_ker * Bψ * I₁) / (C_ker * Bψ * I₁ + 1) < 1 := (div_lt_one hpos).mpr (by linarith)
      nlinarith
    linarith
  have hr₂_tend : Tendsto (fun n : ℕ => ∫ x in (Metric.closedBall (0 : E3) ((n : ℝ) + 1))ᶜ, |ψ x|)
      atTop (𝓝 0) := by
    have h0 := tendsto_integral_of_dominated_convergence (fun x : E3 => |ψ x|)
      (fun n => hψ_int.abs.aestronglyMeasurable.indicator Metric.isClosed_closedBall.measurableSet.compl)
      hψ_int.abs
      (fun n => Eventually.of_forall fun x => by
        by_cases hx : x ∈ (Metric.closedBall (0 : E3) ((n : ℝ) + 1))ᶜ
        · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (abs_nonneg _)]
        · rw [Set.indicator_of_notMem hx, norm_zero]; exact abs_nonneg _)
      (Eventually.of_forall fun x => by
        refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil ‖x‖) fun n hn => ?_
        have hmem : x ∈ Metric.closedBall (0 : E3) ((n : ℝ) + 1) := by
          rw [Metric.mem_closedBall, dist_zero_right]
          have : ‖x‖ ≤ (n : ℝ) := (Nat.le_ceil ‖x‖).trans (Nat.cast_le.mpr hn)
          linarith
        exact Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem) _)
    simpa only [integral_indicator Metric.isClosed_closedBall.measurableSet.compl, integral_zero] using h0
  obtain ⟨n₂, hn₂⟩ := (hr₂_tend.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / (6 * C_ker)))).exists
  let r₂ : ℝ := (n₂ : ℝ) + 1
  have hr₂1 : 1 ≤ r₂ := by dsimp [r₂]; linarith
  have hr₂_bound : C_ker * ∫ x in (Metric.closedBall (0 : E3) r₂)ᶜ, |ψ x| < ε / 6 := by
    have hmul := mul_lt_mul_of_pos_left hn₂ hC_ker
    refine hmul.trans_eq ?_
    field_simp
  let Am : Set E3 := {x : E3 | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}
  have hAm_meas : MeasurableSet Am :=
    (measurableSet_le measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have hmid_tend := hweak_annulus hr₁ (hr₁1.trans hr₂1) (Am.indicator ψ)
    (hψ_int.aestronglyMeasurable.indicator hAm_meas)
    ⟨Bψ, fun x => by
      by_cases hx : x ∈ Am
      · rw [Set.indicator_of_mem hx]; exact hBψ x
      · rw [Set.indicator_of_notMem hx, abs_zero]; exact hBψ0⟩
    (fun x hx => Set.indicator_of_notMem (fun hxAm => by rcases hx with h | h <;> linarith [hxAm.1, hxAm.2]) _)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hmid_tend (ε / 3) (by positivity)
  refine ⟨N, fun j hj => ?_⟩
  have hmid : |(∫ x : E3, G_seq j x * Am.indicator ψ x) - (∫ x : E3, G_ν x * Am.indicator ψ x)| < ε / 3 := by
    simpa [Real.dist_eq] using hN j hj
  have ht1 := htail (G_seq j) (hG_meas j) (hG_bdd j) r₁ r₂ hr₁ hr₁1 hr₂1
  have ht2 := htail G_ν hG_ν_meas hG_ν_bdd r₁ r₂ hr₁ hr₁1 hr₂1
  rw [Real.dist_eq]
  have htri1 := abs_sub_le (∫ x, G_seq j x * ψ x) (∫ x, G_seq j x * Am.indicator ψ x) (∫ x, G_ν x * ψ x)
  have htri2 := abs_sub_le (∫ x, G_seq j x * Am.indicator ψ x) (∫ x, G_ν x * Am.indicator ψ x) (∫ x, G_ν x * ψ x)
  rw [abs_sub_comm (∫ x, G_ν x * Am.indicator ψ x) (∫ x, G_ν x * ψ x)] at htri2
  linarith

/-- Subsequential weighted-`L²` extraction of a covariance density `G_ν` from rescaled kernels
`G(R_j x) / A(R_j)`. -/
private lemma extract_subseq_cov_density
    (S : Phi4Setup) (st1 : Step1Result S)
    {ν : FieldLaw} {R : ℕ → ℝ} (hR : ∀ j, 1 ≤ R j)
    (htend : Tendsto
      (fun j => rescaledFieldLaw S.criticalLaw (R j)
        (lt_of_lt_of_le zero_lt_one (hR j)) (Real.sqrt (cubeAverage st1.G (R j))))
      atTop (𝓝 ν)) :
    ∃ (φ : ℕ → ℕ) (G_ν : E3 → ℝ) (C_ker : ℝ),
      StrictMono φ ∧ 0 < C_ker ∧
      RepresentsCovDensity ν G_ν ∧
      (∀ᵐ x : E3 ∂volume,
        0 ≤ G_ν x ∧
        (‖x‖ ≤ 1 → G_ν x ≤ C_ker * ‖x‖ ^ (-(3 / 2 : ℝ))) ∧
        (1 ≤ ‖x‖ → G_ν x ≤ C_ker / ‖x‖)) ∧
      (∀ d : ℝ, 0 < d →
        Tendsto (fun j => cubeAverage st1.G (R (φ j) * d) / cubeAverage st1.G (R (φ j)))
          atTop (𝓝 (cubeAverage G_ν d))) := by
  obtain ⟨C_ker, hC_ker, hker⟩ := rescaled_kernel_bound S st1
  let s : ℕ → ℝ := fun j => Real.sqrt (cubeAverage st1.G (R j))
  have hs_pos : ∀ j, 0 < s j := fun j =>
    Real.sqrt_pos.mpr (st1.hA_pos (R j) (lt_of_lt_of_le zero_lt_one (hR j)))
  have hBA : ∀ j, cubeAverage st1.G (R j) / (s j) ^ 2 ≤ 1 := fun j => by
    have hAr : 0 < cubeAverage st1.G (R j) := st1.hA_pos (R j) (lt_of_lt_of_le zero_lt_one (hR j))
    dsimp [s]; rw [Real.sq_sqrt hAr.le, div_self hAr.ne']
  let G_seq (j : ℕ) (x : E3) : ℝ := st1.G (R j • x) / cubeAverage st1.G (R j)
  have hG_meas : ∀ j, AEStronglyMeasurable (G_seq j) volume := fun j =>
    (st1.hrep.1.aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_smul_E3 (lt_of_lt_of_le zero_lt_one (hR j)))).mul_const _
  have hG_bdd : ∀ j, ∀ᵐ x : E3 ∂volume,
      0 ≤ G_seq j x ∧
      (‖x‖ ≤ 1 → G_seq j x ≤ C_ker * ‖x‖ ^ (-(3 / 2 : ℝ))) ∧
      (1 ≤ ‖x‖ → G_seq j x ≤ C_ker / ‖x‖) :=
    fun j => hker (R j) (lt_of_lt_of_le zero_lt_one (hR j))
  obtain ⟨φ, G_ν, hφ, hG_ν_meas, hG_ν_int_ann, hweak_ann⟩ :=
    weighted_L2_weak_limit G_seq C_ker hC_ker hG_meas hG_bdd
  have hG_ν_bound := kernel_bound_of_weak_annulus hC_ker
    (fun j => hG_meas (φ j)) (fun j => hG_bdd (φ j)) hG_ν_meas hG_ν_int_ann hweak_ann
  have hweak_L1 := fun ψ hψ_int hψ_bdd =>
    weak_L1_bdd_of_annulus hC_ker (fun j => hG_meas (φ j)) (fun j => hG_bdd (φ j))
      hG_ν_meas hG_ν_bound hweak_ann ψ hψ_int hψ_bdd
  have hG_ν_locInt : LocallyIntegrable G_ν volume := by
    refine locallyIntegrable_iff.mpr fun K hK => ?_
    obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : E3)
    let R₁ : ℝ := max R₀ 1
    have hdom_int : IntegrableOn (fun x : E3 =>
        C_ker * ((Metric.closedBall (0 : E3) 1).indicator (fun z => ‖z‖ ^ (-(3 / 2 : ℝ))) x + 1))
        (Metric.closedBall (0 : E3) R₁) volume := by
      have h1 : IntegrableOn ((Metric.closedBall (0 : E3) 1).indicator (fun z : E3 => ‖z‖ ^ (-(3 / 2 : ℝ))))
          (Metric.closedBall (0 : E3) R₁) volume :=
        ((integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
          (integrableOn_norm_rpow_closedBall (by norm_num) (by norm_num) zero_lt_one)).integrableOn
      exact (h1.add (integrableOn_const (hs := measure_closedBall_lt_top.ne))).const_mul C_ker
    have hball_int : IntegrableOn G_ν (Metric.closedBall (0 : E3) R₁) volume := by
      refine hdom_int.mono' hG_ν_meas.restrict (ae_restrict_of_ae (hG_ν_bound.mono fun x ⟨hnn, hlo, hhi⟩ => ?_))
      rw [Real.norm_of_nonneg hnn]
      by_cases hx1 : ‖x‖ ≤ 1
      · have hmem : x ∈ Metric.closedBall (0 : E3) 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx1
        rw [Set.indicator_of_mem hmem]
        have := hlo hx1; linarith
      · push Not at hx1
        have hmem : x ∉ Metric.closedBall (0 : E3) 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx1
        rw [Set.indicator_of_notMem hmem, zero_add, mul_one]
        exact (hhi hx1.le).trans (div_le_self hC_ker.le hx1.le)
    exact hball_int.mono_set (hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _)))
  have hrep_ν : RepresentsCovDensity ν G_ν := by
    refine ⟨hG_ν_locInt, fun f h => ?_⟩
    let ψ (z : E3) : ℝ := ∫ y : E3, f (z + y) * h y
    have hψ_bdd : ∃ Bψ, 0 ≤ Bψ ∧ ∀ z, |ψ z| ≤ Bψ := by
      let Mf := ‖f.toBoundedContinuousFunction‖
      refine ⟨Mf * ∫ y : E3, |h y|, mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => abs_nonneg _), fun z => ?_⟩
      dsimp [ψ]
      have hint_y : Integrable (fun y : E3 => |f (z + y) * h y|) volume :=
        (h.integrable.abs.const_mul Mf).mono'
          ((f.continuous.comp (continuous_const.add continuous_id)).mul h.continuous).abs.aestronglyMeasurable
          (Eventually.of_forall fun y => by
            rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul]
            exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs, Mf] using
              f.toBoundedContinuousFunction.norm_coe_le_norm (z + y)) (abs_nonneg _))
      calc |∫ y : E3, f (z + y) * h y|
          ≤ ∫ y : E3, |f (z + y) * h y| := abs_integral_le_integral_abs
        _ ≤ ∫ y : E3, Mf * |h y| := integral_mono hint_y (h.integrable.abs.const_mul Mf) fun y => by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs, Mf] using
              f.toBoundedContinuousFunction.norm_coe_le_norm (z + y)) (abs_nonneg _)
        _ = Mf * ∫ y : E3, |h y| := integral_const_mul _ _
    have hprod_fh : Integrable (fun p : E3 × E3 => f (p.1 + p.2) * h p.2) (volume.prod volume) := by
      have hmp := MeasureTheory.measurePreserving_add_prod (volume : Measure E3) (volume : Measure E3)
      exact (hmp.integrable_comp_of_integrable (f.integrable.mul_prod h.integrable)).congr
        (Eventually.of_forall fun _ => rfl)
    have hψ_int : Integrable ψ volume := hprod_fh.integral_prod_left
    have hdouble_eq : ∀ (H : E3 → ℝ), AEStronglyMeasurable H volume →
        (∀ᵐ x : E3 ∂volume, 0 ≤ H x ∧ (‖x‖ ≤ 1 → H x ≤ C_ker * ‖x‖ ^ (-(3 / 2 : ℝ))) ∧
          (1 ≤ ‖x‖ → H x ≤ C_ker / ‖x‖)) →
        ∫ x : E3, ∫ y : E3, f x * h y * H (x - y) = ∫ z : E3, H z * ψ z := by
      intro H hH_meas hH_bdd
      have hsing_int : Integrable ((Metric.closedBall (0 : E3) 1).indicator (fun z : E3 => ‖z‖ ^ (-(3 / 2 : ℝ)))) volume :=
        (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
          (integrableOn_norm_rpow_closedBall (by norm_num) (by norm_num) zero_lt_one)
      let Mf := ‖f.toBoundedContinuousFunction‖
      have hprod_H : Integrable (fun q : E3 × E3 => f (q.1 + q.2) * h q.2 * H q.1) (volume.prod volume) := by
        have hdom1 : Integrable (fun q : E3 × E3 =>
            C_ker * Mf * (Metric.closedBall (0 : E3) 1).indicator (fun z => ‖z‖ ^ (-(3 / 2 : ℝ))) q.1 * |h q.2|)
            (volume.prod volume) :=
          ((hsing_int.const_mul (C_ker * Mf)).mul_prod h.integrable.abs).congr
            (Eventually.of_forall fun q => by ring)
        have hdom2 : Integrable (fun q : E3 × E3 => C_ker * |f (q.1 + q.2) * h q.2|) (volume.prod volume) :=
          hprod_fh.abs.const_mul C_ker
        have hmeas_q : AEStronglyMeasurable (fun q : E3 × E3 => f (q.1 + q.2) * h q.2 * H q.1) (volume.prod volume) :=
          (((f.continuous.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable.mul
            (h.continuous.comp continuous_snd).aestronglyMeasurable).mul
            (hH_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst))
        refine (hdom1.add hdom2).mono' hmeas_q ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae hH_bdd] with q ⟨hnn, hlo, hhi⟩
        change ‖f (q.1 + q.2) * h q.2 * H q.1‖ ≤
          C_ker * Mf * (Metric.closedBall (0 : E3) 1).indicator (fun z => ‖z‖ ^ (-(3 / 2 : ℝ))) q.1 * |h q.2| +
          C_ker * |f (q.1 + q.2) * h q.2|
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
        by_cases hq1 : ‖q.1‖ ≤ 1
        · have hmem : q.1 ∈ Metric.closedBall (0 : E3) 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hq1
          rw [Set.indicator_of_mem hmem]
          have hf_le : |f (q.1 + q.2)| ≤ Mf := by
            simpa [Real.norm_eq_abs, Mf] using f.toBoundedContinuousFunction.norm_coe_le_norm (q.1 + q.2)
          have h1 : |f (q.1 + q.2) * h q.2| * H q.1 ≤ C_ker * Mf * ‖q.1‖ ^ (-(3 / 2 : ℝ)) * |h q.2| := by
            rw [abs_mul]
            calc |f (q.1 + q.2)| * |h q.2| * H q.1
                ≤ Mf * |h q.2| * (C_ker * ‖q.1‖ ^ (-(3 / 2 : ℝ))) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hf_le (abs_nonneg _)) (hlo hq1) hnn
                    (mul_nonneg (norm_nonneg _) (abs_nonneg _))
              _ = C_ker * Mf * ‖q.1‖ ^ (-(3 / 2 : ℝ)) * |h q.2| := by ring
          have h2 : 0 ≤ C_ker * |f (q.1 + q.2) * h q.2| := mul_nonneg hC_ker.le (abs_nonneg _)
          linarith
        · push Not at hq1
          have h1 : |f (q.1 + q.2) * h q.2| * H q.1 ≤ C_ker * |f (q.1 + q.2) * h q.2| := by
            calc |f (q.1 + q.2) * h q.2| * H q.1
                ≤ |f (q.1 + q.2) * h q.2| * C_ker :=
                  mul_le_mul_of_nonneg_left ((hhi hq1.le).trans (div_le_self hC_ker.le hq1.le)) (abs_nonneg _)
              _ = C_ker * |f (q.1 + q.2) * h q.2| := mul_comm _ _
          have h2 : 0 ≤ C_ker * Mf * (Metric.closedBall (0 : E3) 1).indicator (fun z => ‖z‖ ^ (-(3 / 2 : ℝ))) q.1 * |h q.2| :=
            mul_nonneg (mul_nonneg (mul_nonneg hC_ker.le (norm_nonneg _))
              (Set.indicator_nonneg (fun z _ => Real.rpow_nonneg (norm_nonneg z) _) q.1)) (abs_nonneg _)
          linarith
      have hprod_xy : Integrable (fun p : E3 × E3 => f p.1 * h p.2 * H (p.1 - p.2)) (volume.prod volume) := by
        have hmp := MeasureTheory.measurePreserving_sub_prod (volume : Measure E3) (volume : Measure E3)
        exact (hmp.integrable_comp_of_integrable hprod_H).congr
          (Eventually.of_forall fun p => by simp [Function.comp_apply])
      rw [integral_integral_swap hprod_xy]
      have hshift : ∀ y : E3, (∫ x : E3, f x * h y * H (x - y)) = ∫ z : E3, f (z + y) * h y * H z := fun y => by
        rw [← integral_add_right_eq_self (fun z => f (z + y) * h y * H z) (-y)]
        simp [sub_eq_add_neg]
      simp_rw [hshift]
      have hprod_swap : Integrable (fun p : E3 × E3 => f (p.2 + p.1) * h p.1 * H p.2) (volume.prod volume) :=
        (Measure.measurePreserving_swap (μ := (volume : Measure E3)) (ν := (volume : Measure E3))).integrable_comp_of_integrable hprod_H
      rw [integral_integral_swap hprod_swap]
      congr 1; ext z
      dsimp [ψ]
      rw [← integral_const_mul]
      congr 1; ext y; ring
    have hlim_cov : Tendsto (fun j => fieldCov (rescaledFieldLaw S.criticalLaw (R (φ j))
        (lt_of_lt_of_le zero_lt_one (hR (φ j))) (s (φ j))) f h) atTop (𝓝 (fieldCov ν f h)) :=
      (rescaled_cov_tendsto_all S st1 hR hs_pos zero_lt_one hBA htend f h).comp hφ.tendsto_atTop
    have hlim_int := hweak_L1 ψ hψ_int hψ_bdd
    have hsame : (fun j => fieldCov (rescaledFieldLaw S.criticalLaw (R (φ j))
        (lt_of_lt_of_le zero_lt_one (hR (φ j))) (s (φ j))) f h) =
        fun j => ∫ z : E3, G_seq (φ j) z * ψ z := by
      ext j
      have hpos : 0 < R (φ j) := lt_of_lt_of_le zero_lt_one (hR (φ j))
      have hAr : 0 < cubeAverage st1.G (R (φ j)) := st1.hA_pos (R (φ j)) hpos
      rw [rescaled_cov_eq_integral st1.hmean_zero st1.hrep (R (φ j)) hpos (s (φ j)) (hs_pos (φ j)) f h]
      simp_rw [show s (φ j) ^ 2 = cubeAverage st1.G (R (φ j)) from Real.sq_sqrt hAr.le]
      exact hdouble_eq (G_seq (φ j)) (hG_meas (φ j)) (hG_bdd (φ j))
    rw [hsame] at hlim_cov
    rw [hdouble_eq G_ν hG_ν_meas hG_ν_bound]
    exact tendsto_nhds_unique hlim_cov hlim_int
  have hA_tend : ∀ d : ℝ, 0 < d →
      Tendsto (fun j => cubeAverage st1.G (R (φ j) * d) / cubeAverage st1.G (R (φ j)))
        atTop (𝓝 (cubeAverage G_ν d)) := by
    intro d hd
    have h1 := hweak_L1 ((cube d).indicator (fun _ => (1 : ℝ)))
      ((integrableOn_const (hs := by rw [cube_volume hd.le]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator
        (cube_measurableSet d))
      ⟨1, zero_le_one, fun x => by by_cases hx : x ∈ cube d <;> simp [hx]⟩
    have hlhs : ∀ j, (∫ x : E3, G_seq (φ j) x * (cube d).indicator (fun _ => (1 : ℝ)) x) =
        ∫ x in cube d, G_seq (φ j) x := fun j => by
      rw [← integral_indicator (cube_measurableSet d)]
      congr 1; ext x; by_cases hx : x ∈ cube d <;> simp [hx]
    have hrhs : (∫ x : E3, G_ν x * (cube d).indicator (fun _ => (1 : ℝ)) x) = ∫ x in cube d, G_ν x := by
      rw [← integral_indicator (cube_measurableSet d)]
      congr 1; ext x; by_cases hx : x ∈ cube d <;> simp [hx]
    simp_rw [hlhs] at h1; rw [hrhs] at h1
    have h2 := h1.const_mul (d ^ (-3 : ℝ))
    refine h2.congr fun j => ?_
    exact cubeAverage_rescaled st1.G (R (φ j)) (lt_of_lt_of_le zero_lt_one (hR (φ j)))
      (cubeAverage st1.G (R (φ j))) d hd
  exact ⟨φ, G_ν, C_ker, hφ, hC_ker, hrep_ν, hG_ν_bound, hA_tend⟩

/-- Builds `AccumLimitData` for any weakly convergent sequence `X_{R_j} / √A(R_j) → ν`. -/
theorem accumulation_limit_data_A
    (S : Phi4Setup) (hZ : ZhaoInputs S) (hK : Goel261KInputs S)
    (hH : HuangInputs S) (hG : Goel287Inputs S)
    (st1 : Step1Result S) (ν : FieldLaw)
    (R : ℕ → ℝ) (hR : ∀ j, 1 ≤ R j) (hRtop : Tendsto R atTop atTop)
    (htend : Tendsto
      (fun j => rescaledFieldLaw S.criticalLaw (R j)
        (lt_of_lt_of_le zero_lt_one (hR j)) (Real.sqrt (cubeAverage st1.G (R j))))
      atTop (𝓝 ν)) :
    Nonempty (AccumLimitData S st1 ν R hR) := by
  let s : ℕ → ℝ := fun j => Real.sqrt (cubeAverage st1.G (R j))
  have hs_pos : ∀ j, 0 < s j := fun j =>
    Real.sqrt_pos.mpr (st1.hA_pos (R j) (lt_of_lt_of_le zero_lt_one (hR j)))
  have hBA : ∀ j, cubeAverage st1.G (R j) / (s j) ^ 2 ≤ 1 := fun j => by
    have hAr : 0 < cubeAverage st1.G (R j) := st1.hA_pos (R j) (lt_of_lt_of_le zero_lt_one (hR j))
    dsimp [s]; rw [Real.sq_sqrt hAr.le, div_self hAr.ne']
  obtain ⟨hmean_ν, _, _, hvar_ν⟩ := rescaled_mean_zero_and_L2 S st1 hR hs_pos zero_lt_one hBA htend
  obtain ⟨φ, G_ν, C_ker, _, hC_ker, hrep_ν, hG_ν_bound, _⟩ :=
    extract_subseq_cov_density S st1 hR htend
  have hA_star_tendsto : ∀ d : ℝ, 0 < d →
      Tendsto (fun j => cubeAverage st1.G (R j * d) / cubeAverage st1.G (R j))
        atTop (𝓝 (cubeAverage G_ν d)) := by
    intro d hd
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    have hstep : ∀ n : ℕ, ∃ m : ℕ, n < m ∧
        ε ≤ |cubeAverage st1.G (R m * d) / cubeAverage st1.G (R m) - cubeAverage G_ν d| := fun n => by
      obtain ⟨m, hm, hdist⟩ := hfreq (n + 1)
      exact ⟨m, by omega, by simpa [Real.dist_eq] using hdist⟩
    let σ : ℕ → ℕ := Nat.rec (Classical.choose (hstep 0))
      (fun _ prev => Classical.choose (hstep prev))
    have hσ_mono : StrictMono σ := strictMono_nat_of_lt_succ fun k =>
      (Classical.choose_spec (hstep (σ k))).1
    have hσ_bad : ∀ k : ℕ,
        ε ≤ |cubeAverage st1.G (R (σ k) * d) / cubeAverage st1.G (R (σ k)) - cubeAverage G_ν d| := fun k => by
      cases k with
      | zero => exact (Classical.choose_spec (hstep 0)).2
      | succ k => exact (Classical.choose_spec (hstep (σ k))).2
    obtain ⟨ψ, G', _, _, _, hrep', _, hA'⟩ :=
      extract_subseq_cov_density S st1 (fun k => hR (σ k)) (htend.comp hσ_mono.tendsto_atTop)
    have hcube_eq : cubeAverage G' d = cubeAverage G_ν d :=
      (cubeAverage_eq_of_representsCovDensity hrep' hrep_ν).2 d
    have hlim' := hA' d hd
    rw [hcube_eq] at hlim'
    obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hlim' ε hε
    have hlt : |cubeAverage st1.G (R (σ (ψ k)) * d) / cubeAverage st1.G (R (σ (ψ k))) - cubeAverage G_ν d| < ε := by
      simpa [Real.dist_eq] using hk k le_rfl
    linarith [hσ_bad (ψ k)]
  have hA_star_one : cubeAverage G_ν 1 = 1 := by
    have h1 := hA_star_tendsto 1 zero_lt_one
    have hconst : (fun j : ℕ => cubeAverage st1.G (R j * 1) / cubeAverage st1.G (R j)) = fun _ => 1 := by
      ext j
      rw [mul_one, div_self (st1.hA_pos (R j) (lt_of_lt_of_le zero_lt_one (hR j))).ne']
    rw [hconst] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hpaired_upper : ∀ q₁ q₂ q₃ q₄ : RealTest,
      (∀ x, 0 ≤ q₁ x) → (∀ x, 0 ≤ q₂ x) → (∀ x, 0 ≤ q₃ x) → (∀ x, 0 ≤ q₄ x) →
      let D := (-1 / 2 : ℝ) * fieldFourthCumulant ν q₁ q₂ q₃ q₄
      0 ≤ D ∧
      D ≤ fieldCov ν q₁ q₂ * fieldCov ν q₃ q₄ ∧
      D ≤ fieldCov ν q₁ q₃ * fieldCov ν q₂ q₄ ∧
      D ≤ fieldCov ν q₁ q₄ * fieldCov ν q₂ q₃ := by
    intro q₁ q₂ q₃ q₄ hq₁ hq₂ hq₃ hq₄
    have hD_tend := (rescaled_fourthCumulant_tendsto S st1 hR hs_pos zero_lt_one hBA htend
      q₁ q₂ q₃ q₄ (Or.inl hq₁) (Or.inl hq₂) (Or.inl hq₃) (Or.inl hq₄)).const_mul (-1 / 2 : ℝ)
    have h12 := rescaled_cov_tendsto_all S st1 hR hs_pos zero_lt_one hBA htend q₁ q₂
    have h34 := rescaled_cov_tendsto_all S st1 hR hs_pos zero_lt_one hBA htend q₃ q₄
    have h13 := rescaled_cov_tendsto_all S st1 hR hs_pos zero_lt_one hBA htend q₁ q₃
    have h24 := rescaled_cov_tendsto_all S st1 hR hs_pos zero_lt_one hBA htend q₂ q₄
    have h14 := rescaled_cov_tendsto_all S st1 hR hs_pos zero_lt_one hBA htend q₁ q₄
    have h23 := rescaled_cov_tendsto_all S st1 hR hs_pos zero_lt_one hBA htend q₂ q₃
    have hseq : ∀ j : ℕ,
        let μj := rescaledFieldLaw S.criticalLaw (R j) (lt_of_lt_of_le zero_lt_one (hR j)) (s j)
        let Dj := (-1 / 2 : ℝ) * fieldFourthCumulant μj q₁ q₂ q₃ q₄
        0 ≤ Dj ∧
        Dj ≤ fieldCov μj q₁ q₂ * fieldCov μj q₃ q₄ ∧
        Dj ≤ fieldCov μj q₁ q₃ * fieldCov μj q₂ q₄ ∧
        Dj ≤ fieldCov μj q₁ q₄ * fieldCov μj q₂ q₃ := fun j => by
      have hpos : 0 < R j := lt_of_lt_of_le zero_lt_one (hR j)
      have hraw := st1.hpaired_upper_cont (dilateTest (R j) hpos q₁) (dilateTest (R j) hpos q₂)
        (dilateTest (R j) hpos q₃) (dilateTest (R j) hpos q₄)
        (dilateTest_nonneg hpos hq₁) (dilateTest_nonneg hpos hq₂)
        (dilateTest_nonneg hpos hq₃) (dilateTest_nonneg hpos hq₄)
      dsimp only
      rw [fieldFourthCumulant_rescaled st1.hmean_zero,
        fieldCov_rescaled st1.hmean_zero, fieldCov_rescaled st1.hmean_zero,
        fieldCov_rescaled st1.hmean_zero, fieldCov_rescaled st1.hmean_zero,
        fieldCov_rescaled st1.hmean_zero, fieldCov_rescaled st1.hmean_zero]
      have hsc_nn : 0 ≤ (s j)⁻¹ ^ 4 := pow_nonneg (inv_nonneg.mpr (hs_pos j).le) 4
      refine ⟨?_, ?_, ?_, ?_⟩
      · have := mul_nonneg hsc_nn hraw.1; linarith
      · have := mul_le_mul_of_nonneg_left hraw.2.1 hsc_nn; linarith
      · have := mul_le_mul_of_nonneg_left hraw.2.2.1 hsc_nn; linarith
      · have := mul_le_mul_of_nonneg_left hraw.2.2.2 hsc_nn; linarith
    refine ⟨ge_of_tendsto hD_tend (Eventually.of_forall fun j => (hseq j).1),
      le_of_tendsto_of_tendsto hD_tend (h12.mul h34) (Eventually.of_forall fun j => (hseq j).2.1),
      le_of_tendsto_of_tendsto hD_tend (h13.mul h24) (Eventually.of_forall fun j => (hseq j).2.2.1),
      le_of_tendsto_of_tendsto hD_tend (h14.mul h23) (Eventually.of_forall fun j => (hseq j).2.2.2)⟩
  obtain ⟨c_1, hc_1, hlower1⟩ := fourth_cumulant_uniform_lower S hZ hK hH hG st1 1 zero_lt_one
  have hlim_lower : ∀ (G_alt : E3 → ℝ), RepresentsCovDensity ν G_alt →
      ∀ (d : ℝ), 0 < d →
        ∀ q₁ q₂ q₃ q₄ : RealTest,
          IsProfile q₁ → IsProfile q₂ → IsProfile q₃ → IsProfile q₄ →
          tsupport (q₁ : E3 → ℝ) ⊆ cube d → tsupport (q₂ : E3 → ℝ) ⊆ cube d →
          tsupport (q₃ : E3 → ℝ) ⊆ cube d → tsupport (q₄ : E3 → ℝ) ⊆ cube d →
          c_1 * (cubeAverage G_alt d) ^ 2 ≤
            (-1 / 2 : ℝ) * fieldFourthCumulant ν q₁ q₂ q₃ q₄ := by
    intro G_alt hrep_alt d hd q₁ q₂ q₃ q₄ hq₁ hq₂ hq₃ hq₄ hts₁ hts₂ hts₃ hts₄
    rw [(cubeAverage_eq_of_representsCovDensity hrep_alt hrep_ν).2 d]
    have hd_inv : 0 < d⁻¹ := inv_pos.mpr hd
    let f₁ := dilateTest d⁻¹ hd_inv q₁
    let f₂ := dilateTest d⁻¹ hd_inv q₂
    let f₃ := dilateTest d⁻¹ hd_inv q₃
    let f₄ := dilateTest d⁻¹ hd_inv q₄
    have hf₁ : IsProfile f₁ := dilateTest_isProfile hd_inv hq₁
    have hf₂ : IsProfile f₂ := dilateTest_isProfile hd_inv hq₂
    have hf₃ : IsProfile f₃ := dilateTest_isProfile hd_inv hq₃
    have hf₄ : IsProfile f₄ := dilateTest_isProfile hd_inv hq₄
    have hcube1 : d⁻¹ * d = 1 := inv_mul_cancel₀ hd.ne'
    have hfs₁ : tsupport (f₁ : E3 → ℝ) ⊆ cube 1 := hcube1 ▸ dilateTest_tsupport_cube hd_inv hts₁
    have hfs₂ : tsupport (f₂ : E3 → ℝ) ⊆ cube 1 := hcube1 ▸ dilateTest_tsupport_cube hd_inv hts₂
    have hfs₃ : tsupport (f₃ : E3 → ℝ) ⊆ cube 1 := hcube1 ▸ dilateTest_tsupport_cube hd_inv hts₃
    have hfs₄ : tsupport (f₄ : E3 → ℝ) ⊆ cube 1 := hcube1 ▸ dilateTest_tsupport_cube hd_inv hts₄
    have hdil_eq : ∀ (j : ℕ) (q : RealTest),
        dilateTest (R j * d) (mul_pos (lt_of_lt_of_le zero_lt_one (hR j)) hd) (dilateTest d⁻¹ hd_inv q) =
          dilateTest (R j) (lt_of_lt_of_le zero_lt_one (hR j)) q := fun j q => by
      rw [dilateTest_dilateTest]
      ext x
      have hmul : R j * d * d⁻¹ = R j := by field_simp
      simp only [dilateTest_apply, hmul]
    have hev : ∀ᶠ j in atTop,
        c_1 * (cubeAverage st1.G (R j * d) / cubeAverage st1.G (R j)) ^ 2 ≤
          (-1 / 2 : ℝ) * fieldFourthCumulant (rescaledFieldLaw S.criticalLaw (R j)
            (lt_of_lt_of_le zero_lt_one (hR j)) (s j)) q₁ q₂ q₃ q₄ := by
      filter_upwards [hRtop.eventually (eventually_ge_atTop d⁻¹)] with j hj
      have hpos : 0 < R j := lt_of_lt_of_le zero_lt_one (hR j)
      have hAr : 0 < cubeAverage st1.G (R j) := st1.hA_pos (R j) hpos
      have hRjd1 : 1 ≤ R j * d := by
        have := mul_le_mul_of_nonneg_right hj hd.le
        rwa [inv_mul_cancel₀ hd.ne'] at this
      have hlow := hlower1 f₁ f₂ f₃ f₄ hf₁ hf₂ hf₃ hf₄ hfs₁ hfs₂ hfs₃ hfs₄ (R j * d) (mul_pos hpos hd)
      rw [min_eq_right hRjd1, mul_one, hdil_eq j q₁, hdil_eq j q₂, hdil_eq j q₃, hdil_eq j q₄] at hlow
      rw [fieldFourthCumulant_rescaled st1.hmean_zero]
      have hs4 : (s j)⁻¹ ^ 4 = ((cubeAverage st1.G (R j)) ^ 2)⁻¹ := by
        dsimp [s]; rw [inv_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hAr.le]
      rw [hs4]
      have h1 := mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr (sq_nonneg (cubeAverage st1.G (R j))))
      calc c_1 * (cubeAverage st1.G (R j * d) / cubeAverage st1.G (R j)) ^ 2
          = ((cubeAverage st1.G (R j)) ^ 2)⁻¹ * (c_1 * (cubeAverage st1.G (R j * d)) ^ 2) := by
            rw [div_pow]; ring
        _ ≤ ((cubeAverage st1.G (R j)) ^ 2)⁻¹ * ((-1 / 2 : ℝ) *
              fieldFourthCumulant S.criticalLaw (dilateTest (R j) hpos q₁)
                (dilateTest (R j) hpos q₂) (dilateTest (R j) hpos q₃) (dilateTest (R j) hpos q₄)) := h1
        _ = (-1 / 2 : ℝ) * (((cubeAverage st1.G (R j)) ^ 2)⁻¹ *
              fieldFourthCumulant S.criticalLaw (dilateTest (R j) hpos q₁)
                (dilateTest (R j) hpos q₂) (dilateTest (R j) hpos q₃) (dilateTest (R j) hpos q₄)) := by ring
    have hD_tend := (rescaled_fourthCumulant_tendsto S st1 hR hs_pos zero_lt_one hBA htend
      q₁ q₂ q₃ q₄ (Or.inl hq₁.2.1) (Or.inl hq₂.2.1) (Or.inl hq₃.2.1) (Or.inl hq₄.2.1)).const_mul (-1 / 2 : ℝ)
    have hL_tend := ((hA_star_tendsto d hd).pow 2).const_mul c_1
    exact le_of_tendsto_of_tendsto hL_tend hD_tend hev
  exact ⟨{
    hmean_zero := hmean_ν
    hmemLp2 := fun f => (hvar_ν f).1
    hmoment_tendsto := fun P hP =>
      (rescaled_poly_tendsto S st1 hR hs_pos zero_lt_one hBA htend P fun k j => Or.inr (hP k j)).2
    c_lim := c_1
    hc_lim := hc_1
    hlim_lower := hlim_lower
    hpaired_upper := hpaired_upper
    G_ν := G_ν
    hrep_ν := hrep_ν
    hA_star_tendsto := hA_star_tendsto
    hA_star_one := hA_star_one
    hG_ν_bound := ⟨C_ker, hC_ker, hG_ν_bound⟩
  }⟩

end Phi4Critical.Proofs.Step3Tightness
end
