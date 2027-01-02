-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Phi4Critical.Model
public import Phi4Critical.Proofs.LatticeBasics
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! # From scalar compact-smear characteristic functions to the finite marginal laws -/

@[expose] public section
noncomputable section

namespace Phi4Critical.Model

open MeasureTheory Set Filter
open scoped Topology BigOperators

/-- [PW] compares lattice and continuum characteristic functions one test
at a time. Take linear combinations of compact tests for joint laws. -/
theorem sameLocalLaw_of_char {P Q : FieldLaw}
    (h : ∀ f : RealTest, HasCompactSupport (f : E3 → ℝ) →
      ∫ ω, Complex.exp ((ω f : ℂ) * Complex.I) ∂P.toMeasure =
        ∫ ω, Complex.exp ((ω f : ℂ) * Complex.I) ∂Q.toMeasure) :
    SameLocalLaw P Q := by
  intro d f hf Φ
  let X (ω : TemperedField) := fun i => ω (f i)
  have hx : Continuous X := continuous_pi fun i => continuous_eval_const (f i)
  have hm : P.toMeasure.map X = Q.toMeasure.map X := by
    apply Measure.ext_of_charFunDual
    funext L
    let c (i : Fin d) := L (Pi.single i 1)
    let g := ∑ i, c i • f i
    have hg : HasCompactSupport (g : E3 → ℝ) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_iUnion fun i => (hf i).isCompact) ?_
      intro x hx'
      by_contra hnot
      have hz (i : Fin d) : f i x = 0 := by
        by_contra hn
        exact hnot (mem_iUnion.mpr ⟨i, subset_tsupport _ hn⟩)
      let e : RealTest →+ ℝ := ⟨⟨fun u => u x, rfl⟩, fun _ _ => rfl⟩
      apply hx'
      change e g = 0
      unfold g
      rw [map_sum]
      exact Finset.sum_eq_zero fun i _ => by
        change c i * f i x = 0
        rw [hz, mul_zero]
    have he (ω : TemperedField) : L (X ω) = ω g := by
      have hsum : X ω = ∑ i, (X ω i) • (Pi.single i 1 : Fin d → ℝ) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hsum, map_sum]
      unfold g
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        exact mul_comm _ _
    have hc : Continuous (fun y => Complex.exp ((L y : ℂ) * Complex.I)) := by fun_prop
    rw [charFunDual_apply, charFunDual_apply,
      integral_map hx.measurable.aemeasurable hc.aestronglyMeasurable,
      integral_map hx.measurable.aemeasurable hc.aestronglyMeasurable]
    simp_rw [he]
    exact h g hg
  have hmap (μ : FieldLaw) : ∫ ω, Φ (X ω) ∂μ.toMeasure =
      ∫ y, Φ y ∂μ.toMeasure.map X :=
    (integral_map hx.measurable.aemeasurable Φ.continuous.aestronglyMeasurable).symm
  exact (hmap P).trans (by rw [hm, hmap Q])

private lemma character_integrable {Ω : Type} [MeasurableSpace Ω]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] (p : Ω → ℝ) (hp : Measurable p) :
    Integrable (fun x => Complex.exp ((p x : ℂ) * Complex.I)) ρ := by
  have hc : Continuous (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I)) := by fun_prop
  exact Integrable.of_bound (hc.measurable.comp hp).aestronglyMeasurable 1
    (Eventually.of_forall fun x => (Complex.norm_exp_ofReal_mul_I (p x)).le)

/-- Compare the two limits using the quantitative scalar-character estimate
of [PW], then recover every joint test law by finite-dimensional uniqueness. -/
theorem PeroniWeberInputs.pw_compact {S : Phi4Data} {g : Goel287Inputs S}
    (p : PeroniWeberInputs S g) (m : ℝ) (hm : p.m_PW < m) (hu : m < p.m_PW + 3) :
    SameLocalLaw (p.pwLaw m) (p.infVolLaw m) := by
  refine sameLocalLaw_of_char fun f hf => ?_
  obtain ⟨C, α, hα, he⟩ := p.character_error m hm hu f hf
  have hmsh : Tendsto mesh atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    exact h.congr fun n => by simp [mesh, zpow_neg]
  have hvanish : Tendsto (fun n => C * mesh n ^ α) atTop (𝓝 0) := by
    simpa [Real.zero_rpow hα.ne'] using
      (hmsh.rpow_const (Or.inr hα.le)).const_mul C
  have hd := (p.atomic_limit m hm hu f hf).sub (p.extension_limit m hm hu f hf)
  apply Eq.symm
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique hd (squeeze_zero_norm' ?_ hvanish)
  filter_upwards [he] with n hn
  have : IsProbabilityMeasure (S.diagonalLaw n m) :=
    Phi4Critical.Proofs.LatticeBasics.latticeGibbsMeasure_isProbabilityMeasure _ _ _ _ S.hlam
  have hsm : Continuous (latticeSmear n (dyadicHalf n) f) := by unfold latticeSmear; fun_prop
  rw [← integral_sub (character_integrable _ _ hsm.measurable)
    (character_integrable _ _ (p.extension_measurable n f))]
  exact (norm_integral_le_integral_norm _).trans hn

end Phi4Critical.Model
end
