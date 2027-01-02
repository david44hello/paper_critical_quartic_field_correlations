-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Phi4Critical.Proofs.Step3Tightness
import Mathlib.MeasureTheory.Function.L2Space

/-! # Finiteness of the moments in the main statements -/

@[expose] public section
noncomputable section

namespace Phi4Critical.Proofs.Moments

open MeasureTheory Set Filter Phi4Critical.Model
open Phi4Critical.Proofs.Step1Transfer Phi4Critical.Proofs.Step3Tightness
open scoped Topology BigOperators

def CompactMoments (μ : FieldLaw) : Prop :=
  ∀ P : FieldPoly, (∀ k j, HasCompactSupport (P.tests k j : E3 → ℝ)) →
    Integrable P.eval μ.toMeasure

lemma fourth {μ : FieldLaw} (h : CompactMoments μ) : FiniteFourth μ := by
  intro f hf
  let P : FieldPoly := ⟨1, fun _ => 1, fun _ => 4, fun _ _ => f⟩
  have hm : AEStronglyMeasurable (fun ξ : TemperedField => ξ f) μ.toMeasure :=
    (continuous_eval_field f).aestronglyMeasurable
  rw [← integrable_norm_rpow_iff hm (by norm_num) (by norm_num)]
  refine (h P (fun _ _ => hf)).congr (Eventually.of_forall fun ξ => ?_)
  change P.eval ξ = ‖ξ f‖ ^ (4 : ENNReal).toReal
  rw [show (4 : ENNReal).toReal = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.norm_eq_abs, (by decide : Even 4).pow_abs]
  simp [P, FieldPoly.eval]

lemma variance_limit (S : Phi4Setup) (st1 : Step1Result S)
    (fStar : RealTest) (hfStar : IsProfile fStar) (ν : FieldLaw)
    (hν : IsAccumulationLaw S.criticalLaw
      (fun r => if hr : 0 < r then Real.sqrt (fieldVar S.criticalLaw (dilateTest r hr fStar)) else 1) ν) :
    CompactMoments ν := by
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
  intro P hP
  exact (rescaled_poly_tendsto S st1 hR hs_pos (inv_pos.mpr hcV) hBA htend P
    (fun k j => Or.inr (hP k j))).1

lemma average_limit (S : Phi4Setup) (st1 : Step1Result S) (G : E3 → ℝ)
    (hrepG : RepresentsCovDensity S.criticalLaw G) (ν : FieldLaw)
    (hν : IsAccumulationLaw S.criticalLaw (fun r => Real.sqrt (cubeAverage G r)) ν) :
    CompactMoments ν := by
  have hA_eq : ∀ r : ℝ, cubeAverage G r = cubeAverage st1.G r :=
    (cubeAverage_eq_of_representsCovDensity hrepG st1.hrep).2
  obtain ⟨R, hR, _, hlim⟩ := hν
  simp only [hA_eq] at hlim
  let s : ℕ → ℝ := fun j => Real.sqrt (cubeAverage st1.G (R j))
  have hs_pos : ∀ j, 0 < s j := fun j =>
    Real.sqrt_pos.mpr (st1.hA_pos (R j) (lt_of_lt_of_le zero_lt_one (hR j)))
  have hBA : ∀ j, cubeAverage st1.G (R j) / (s j) ^ 2 ≤ 1 := fun j => by
    have hAr : 0 < cubeAverage st1.G (R j) := st1.hA_pos (R j) (lt_of_lt_of_le zero_lt_one (hR j))
    dsimp [s]; rw [Real.sq_sqrt hAr.le, div_self hAr.ne']
  intro P hP
  exact (rescaled_poly_tendsto S st1 hR hs_pos zero_lt_one hBA hlim P
    (fun k j => Or.inr (hP k j))).1

end Phi4Critical.Proofs.Moments
end
