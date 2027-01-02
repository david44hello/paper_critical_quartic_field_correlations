-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Phi4Critical.Model
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# From second moments to the bounded gauge for the Minlos–Lévy criterion
-/

@[expose] public section
noncomputable section

namespace Phi4Critical.Model

open MeasureTheory Set Filter
open scoped Topology

/-- The bounded, subadditive gauge that tests continuity in probability. -/
def clip (x : ℝ) := min |x| 1

lemma clip_nonneg (x : ℝ) : 0 ≤ clip x := le_min (abs_nonneg x) zero_le_one

lemma clip_continuous : Continuous clip := continuous_abs.min continuous_const

lemma clip_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ℝ} (hX : Measurable X) : Integrable (fun x => clip (X x)) μ :=
  Integrable.of_bound (clip_continuous.measurable.comp hX).aestronglyMeasurable 1
    (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (clip_nonneg _)]
      exact min_le_right _ _)

/-- An elementary second moment estimate, also valid for degenerate laws. -/
lemma clip_mean_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : Measurable X) (h2 : Integrable (fun ω => (X ω)^2) μ) :
    (∫ ω, clip (X ω) ∂μ)^2 ≤ ∫ ω, (X ω)^2 ∂μ := by
  let a := ∫ ω, clip (X ω) ∂μ
  have ha : 0 ≤ a := integral_nonneg fun _ => clip_nonneg _
  have h : ∫ ω, 2 * a * clip (X ω) ∂μ ≤ ∫ ω, ((X ω)^2 + a^2) ∂μ := by
    apply integral_mono ((clip_integrable hX).const_mul _) (h2.add (integrable_const _))
    intro ω
    apply le_trans (mul_le_mul_of_nonneg_left (min_le_left |X ω| 1) (by positivity : 0 ≤ 2 * a))
    change 2 * a * |X ω| ≤ (X ω)^2 + a^2
    nlinarith [sq_nonneg (|X ω| - a), sq_abs (X ω)]
  rw [integral_const_mul, integral_add h2 (integrable_const _), integral_const, probReal_univ,
    one_smul] at h
  change 2 * a * a ≤ _ at h
  change a ^ 2 ≤ _
  linarith

lemma clip_triangle (x y : ℝ) : clip (x + y) ≤ clip x + clip y := by
  unfold clip
  by_cases hx : |x| ≤ 1
  · rw [min_eq_left hx]
    by_cases hy : |y| ≤ 1
    · rw [min_eq_left hy]
      exact (min_le_left _ _).trans (abs_add_le x y)
    · rw [min_eq_right (le_of_not_ge hy)]
      exact (min_le_right _ _).trans (le_add_of_nonneg_left (abs_nonneg _))
  · rw [min_eq_right (le_of_not_ge hx)]
    exact (min_le_right _ _).trans (le_add_of_nonneg_right (clip_nonneg y))

private lemma continuous_schwartz_moments :
    Continuous (fun f : RealTest => (∫ x : E3, |f x|) ^ 2 + ∫ x : E3, (f x)^2) := by
  have h1 : Continuous (fun f : RealTest => ∫ x : E3, |f x|) := by
    simpa only [SchwartzMap.norm_toLp_one, Real.norm_eq_abs] using
      (SchwartzMap.continuous_toLp (E := E3) (F := ℝ) (p := 1) (μ := volume)).norm
  have h2 : Continuous (fun f : RealTest => ∫ x : E3, (f x)^2) := by
    have heq : (fun f : RealTest => ∫ x : E3, (f x)^2) =
        fun f : RealTest => ‖f.toLp 2 volume‖ ^ 2 := by
      funext f
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [f.coeFn_toLp (p := 2) (by norm_num) volume] with x hx
      rw [hx, Real.inner_apply, sq]
    rw [heq]
    exact (SchwartzMap.continuous_toLp (E := E3) (F := ℝ) (p := 2) (μ := volume)).norm.pow 2
  exact (h1.pow 2).add h2

private lemma clip_variance (μ : FieldLaw) (f : RealTest)
    (hm : MemLp (fun ω : TemperedField => ω f) 2 μ.toMeasure)
    (h0 : fieldMean μ f = 0) :
    (∫ ω, min |ω f| (1 : ℝ) ∂μ.toMeasure)^2 ≤ fieldVar μ f := by
  have he : Measurable (fun ω : TemperedField => ω f) := (continuous_eval_const f).measurable
  unfold fieldVar fieldCov
  simp only [h0, sub_zero, ← sq]
  exact clip_mean_sq (μ := μ.toMeasure) he hm.integrable_sq

private def vGauge (C : ℝ) (f : RealTest) :=
  Real.sqrt (C * ((∫ x : E3, |f x|)^2 + ∫ x : E3, (f x)^2))

private lemma cont_gauge (C : ℝ) : ContinuousAt (vGauge C) 0 := by
  unfold vGauge
  exact (continuous_const.mul continuous_schwartz_moments).sqrt.continuousAt

universe u

/-- The variance form used for the rescaled laws follows from the same criterion
used to construct the initial tempered law. -/
theorem StandardAnalysisInputs.minlos_variance (h : StandardAnalysisInputs.{u}) :
    ∀ {ι : Type u} (μ : ι → FieldLaw) (C : ℝ),
    (∀ i f, MemLp (fun ω : TemperedField => ω f) 2 (μ i).toMeasure) →
    (∀ i f, fieldMean (μ i) f = 0) →
    (∀ i f, fieldVar (μ i) f ≤
      C * ((∫ x : E3, |f x|) ^ 2 + ∫ x : E3, (f x) ^ 2)) →
    IsTightMeasureSet (Set.range (fun i => (μ i : Measure TemperedField))) ∧
    ∀ (seq : ℕ → ι), ∃ (φ : ℕ → ℕ) (ν : FieldLaw),
      StrictMono φ ∧ Tendsto (fun j => μ (seq (φ j))) atTop (𝓝 ν) := by
  intro ι μ C hmem hmean hvar
  refine h.minlos_levy μ (vGauge C) (cont_gauge C) (by simp [vGauge]) ?_
  intro i f
  exact Real.le_sqrt_of_sq_le ((clip_variance (μ i) f (hmem i f) (hmean i f)).trans (hvar i f))

end Phi4Critical.Model
end
