-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Phi4Critical.Proofs.Step5Lemma3

/-!
# Radial densities under both normalizations

A convergent sequence with reference variance normalization admits a subsequence
with convergent cube-average normalization. The two covariances differ by the
variance of the reference smear in the latter limit. This constant is positive.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace Phi4Critical.Proofs.Infrared

open Phi4Critical.Model Phi4Critical.Proofs.Analysis3D
open Phi4Critical.Proofs.Step1Transfer Phi4Critical.Proofs.Step3Tightness
open Phi4Critical.Proofs.Step4Lemma2 Phi4Critical.Proofs.Step5Lemma3

private lemma compact_of_rep {P : FieldLaw} {G : E3 → ℝ} (h : RepresentsCovDensity P G) :
    CompactCovariance P G := ⟨h.1, fun f g _ _ => h.2 f g⟩

/-- The covariance identity on compact tests suffices when one Schwartz
representative is known. The density agrees with it almost everywhere. -/
lemma extend_covariance {P : FieldLaw} {G K : E3 → ℝ} (h : RepresentsCovDensity P G)
    (hK : CompactCovariance P K) : RepresentsCovDensity P K := by
  have he := ae_eq_of_double_integral_eq h.1 hK.1
    (fun f g hf hg => (h.2 f g).symm.trans (hK.2 f g hf hg))
  refine ⟨hK.1, fun f g => (h.2 f g).trans ?_⟩
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  refine integral_congr_ae ?_
  filter_upwards [(Measure.measurePreserving_sub_left (volume : Measure E3) x).quasiMeasurePreserving.ae he]
    with y hy
  exact congrArg (fun a => f x * g y * a) hy

private lemma cov_limit
    (S : Phi4Setup) (st1 : Step1Result S)
    {R s : ℕ → ℝ} (hR : ∀ j, 1 ≤ R j) (hs : ∀ j, 0 < s j)
    {B : ℝ} (hB : 0 < B) (hBA : ∀ j, cubeAverage st1.G (R j) / (s j) ^ 2 ≤ B)
    {ν : FieldLaw}
    (htend : Tendsto (fun j => rescaledFieldLaw S.criticalLaw (R j)
      (lt_of_lt_of_le zero_lt_one (hR j)) (s j)) atTop (𝓝 ν))
    (f g : RealTest) (hf : HasCompactSupport (f : E3 → ℝ)) (hg : HasCompactSupport (g : E3 → ℝ)) :
    Tendsto (fun j => fieldCov (rescaledFieldLaw S.criticalLaw (R j)
        (lt_of_lt_of_le zero_lt_one (hR j)) (s j)) f g) atTop (𝓝 (fieldCov ν f g)) := by
  have hzero (u : RealTest) (hu : HasCompactSupport (u : E3 → ℝ)) : fieldMean ν u = 0 := by
    let P : FieldPoly := ⟨1, fun _ => 1, fun _ => 1, fun _ _ => u⟩
    have he : P.eval = fun ξ => ξ u := by funext ξ; simp [P, FieldPoly.eval]
    have H := (rescaled_poly_tendsto S st1 hR hs hB hBA htend P (fun _ _ => Or.inr hu)).2
    rw [he] at H
    refine tendsto_nhds_unique H (tendsto_atTop_of_eventually_const (i₀ := 0) ?_)
    intro j _
    exact (fieldMean_rescaled _ _ _ _ _).trans (by rw [st1.hmean_zero, mul_zero])
  let P : FieldPoly := ⟨1, fun _ => 1, fun _ => 2, fun _ i => if i.1 = 0 then f else g⟩
  have he (ξ : TemperedField) : P.eval ξ = ξ f * ξ g := by
    simp [P, FieldPoly.eval, Fin.prod_univ_two]
  have hP := rescaled_poly_tendsto S st1 hR hs hB hBA htend P fun _ i => by
    dsimp [P]; split_ifs <;> exact Or.inr (by assumption)
  simpa [fieldCov, fieldMean_rescaled, st1.hmean_zero, hzero f hf, hzero g hg, he] using hP.2

private lemma scaled_rep {P Q : FieldLaw} {c : ℝ}
    (h : ∀ f g : RealTest, HasCompactSupport (f : E3 → ℝ) → HasCompactSupport (g : E3 → ℝ) →
      fieldCov P f g = c * fieldCov Q f g)
    {K : E3 → ℝ} (hk : CompactCovariance Q K) :
    CompactCovariance P (fun x => c * K x) := by
  refine ⟨hk.1.smul c, fun f g hf hg => ?_⟩
  rw [h f g hf hg, hk.2 f g hf hg, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y => by ring)

private lemma scale_exclusion {P Q : FieldLaw} {c : ℝ} (hc : 0 < c)
    (h : ∀ f g : RealTest, HasCompactSupport (f : E3 → ℝ) → HasCompactSupport (g : E3 → ℝ) →
      fieldCov P f g = c * fieldCov Q f g)
    (hp : RadialExclusion P) : RadialExclusion Q := by
  constructor
  · obtain ⟨k,hk⟩ := hp.1
    refine ⟨fun r => c⁻¹ * k r, scaled_rep (c := c⁻¹) ?_ hk⟩
    intro f g hf hg
    rw [h f g hf hg, inv_mul_cancel_left₀ hc.ne']
  · intro k hk
    rintro ⟨a, b, ha, hb, he⟩
    apply hp.2 (fun r => c * k r) (scaled_rep h hk)
    refine ⟨c*a, b, mul_pos hc ha, hb, ?_⟩
    filter_upwards [he] with t ht
    rw [ht, mul_div_assoc]


/-- Both the existence and the exclusion here use only compact observations of
the candidate density. The previously established law supplies a Schwartz version. -/
theorem cube_limits (S : Phi4Setup) (hZ : ZhaoInputs S) (hK : Goel261KInputs S)
    (hH : HuangInputs S) (hG : Goel287Inputs S) (hPW : PeroniWeberInputs S hG)
    (hStd : StandardAnalysisInputs) (st1 : Step1Result S)
    {G : E3 → ℝ} (hg : CompactCovariance S.criticalLaw G) {ν : FieldLaw}
    (hν : IsAccumulationLaw S.criticalLaw (fun r => Real.sqrt (cubeAverage G r)) ν) :
    RadialExclusion ν := by
  have hrep := extend_covariance st1.hrep hg
  have he := (cubeAverage_eq_of_representsCovDensity hrep st1.hrep).2
  have hEucl := ((lemma_2_proved S hZ hK hH hG hPW hStd).2.2 G hrep ν hν).1
  have hacc := hν
  obtain ⟨R,hR,htop,ht⟩ := hacc
  simp only [he] at ht
  obtain ⟨d⟩ := accumulation_limit_data_A S hZ hK hH hG st1 ν R hR htop ht
  obtain ⟨k,hk,_⟩ := exists_radial_cov_density hEucl d.hrep_ν d.hG_ν_bound
  exact ⟨⟨k, compact_of_rep hk⟩, fun u hu =>
    lemma_3_proved S hZ hK hH hG hPW hStd G hrep ν hν u (extend_covariance d.hrep_ν hu)⟩

/-- A cube-normalized subsequence and its variance-normalized counterpart have
proportional covariances. The multiplier is the limiting reference variance. -/
private lemma matching_limit (S : Phi4Setup) (st1 : Step1Result S)
    (hG : Goel287Inputs S) (hStd : StandardAnalysisInputs)
    (fStar : RealTest) (hfStar : IsProfile fStar) (ν : FieldLaw)
    (hν : IsAccumulationLaw S.criticalLaw
      (fun r => if hr : 0 < r then Real.sqrt (fieldVar S.criticalLaw (dilateTest r hr fStar)) else 1) ν) :
    ∃ η : FieldLaw, IsAccumulationLaw S.criticalLaw (fun r => Real.sqrt (cubeAverage st1.G r)) η ∧
      ∃ c : ℝ, 0 < c ∧ ∀ f g : RealTest,
        HasCompactSupport (f : E3 → ℝ) → HasCompactSupport (g : E3 → ℝ) →
        fieldCov η f g = c * fieldCov ν f g := by
  obtain ⟨R, hR, hRtop, htend_raw⟩ := hν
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
  obtain ⟨u, η, hu, hη⟩ := rescaled_compact_A S hG hStd st1 R hR hRtop
  have hRu (j : ℕ) : 1 ≤ (R ∘ u) j := hR _
  let a (j : ℕ) := Real.sqrt (cubeAverage st1.G (R (u j)))
  have hpos (j : ℕ) : 0 < R (u j) := zero_lt_one.trans_le (hR _)
  have ha (j : ℕ) : 0 < a j := Real.sqrt_pos.mpr (st1.hA_pos _ (hpos j))
  have hbound (j : ℕ) : cubeAverage st1.G ((R ∘ u) j) / a j ^ 2 ≤ 1 := by
    have h := st1.hA_pos _ (hpos j)
    dsimp only [a, Function.comp_apply]
    rw [Real.sq_sqrt h.le, div_self h.ne']
  refine ⟨η, ⟨R ∘ u, hRu, hRtop.comp hu.tendsto_atTop, hη⟩, fieldCov η fStar fStar, ?_, ?_⟩
  · refine hcV.trans_le (ge_of_tendsto (cov_limit S st1 hRu ha zero_lt_one hbound hη fStar fStar hfStar.1 hfStar.1) ?_)
    refine Eventually.of_forall fun j => ?_
    change cV ≤ fieldVar (rescaledFieldLaw S.criticalLaw (R (u j)) (hpos j) (a j)) fStar
    have h := st1.hA_pos _ (hpos j)
    rw [fieldVar_rescaled st1.hmean_zero, inv_pow, show a j ^ 2 = _ from Real.sq_sqrt h.le,
      le_inv_mul_iff₀ h, mul_comm]
    exact (hV _ (hpos j)).1
  · intro f g hf hg'
    apply tendsto_nhds_unique (cov_limit S st1 hRu ha zero_lt_one hbound hη f g hf hg')
    have hv := (cov_limit S st1 hR hs_pos (inv_pos.mpr hcV) hBA htend f g hf hg').comp hu.tendsto_atTop
    have hr := cov_limit S st1 hRu ha zero_lt_one hbound hη fStar fStar hfStar.1 hfStar.1
    refine (hr.mul hv).congr' (Eventually.of_forall fun j => ?_)
    change fieldVar (rescaledFieldLaw S.criticalLaw (R (u j)) (hpos j) (a j)) fStar *
      fieldCov (rescaledFieldLaw S.criticalLaw (R (u j)) (hpos j) (s (u j))) f g =
      fieldCov (rescaledFieldLaw S.criticalLaw (R (u j)) (hpos j) (a j)) f g
    have hsq : s (u j) ^ 2 = fieldVar S.criticalLaw (dilateTest (R (u j)) (hpos j) fStar) :=
      Real.sq_sqrt (lt_of_lt_of_le (mul_pos hcV (st1.hA_pos _ (hpos j))) (hV _ (hpos j)).1).le
    rw [fieldVar_rescaled st1.hmean_zero, fieldCov_rescaled st1.hmean_zero,
      fieldCov_rescaled st1.hmean_zero, ← hsq]
    have hs := hs_pos (u j)
    field_simp

theorem variance_limits (S : Phi4Setup) (hZ : ZhaoInputs S) (hK : Goel261KInputs S)
    (hH : HuangInputs S) (hG : Goel287Inputs S) (hPW : PeroniWeberInputs S hG)
    (hStd : StandardAnalysisInputs) (st1 : Step1Result S)
    (fStar : RealTest) (hfStar : IsProfile fStar) (ν : FieldLaw)
    (hν : IsAccumulationLaw S.criticalLaw
      (fun r => if hr : 0 < r then Real.sqrt (fieldVar S.criticalLaw (dilateTest r hr fStar)) else 1) ν) :
    RadialExclusion ν := by
  obtain ⟨η, hη, c, hc, h⟩ := matching_limit S st1 hG hStd fStar hfStar ν hν
  exact scale_exclusion hc h (cube_limits S hZ hK hH hG hPW hStd st1 (compact_of_rep st1.hrep) hη)

end Phi4Critical.Proofs.Infrared
end
