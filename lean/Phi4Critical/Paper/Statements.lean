-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Phi4Critical.Model
import Phi4Critical.Proofs.Realization
import Phi4Critical.Proofs.Infrared
import Phi4Critical.Proofs.SiteAverage
import Phi4Critical.Proofs.Moments
import Phi4Critical.Proofs.Step4Lemma2
import Phi4Critical.Proofs.Step5Lemma3
import Phi4Critical.Proofs.Step6Theorem1

/-!
# Compared main statements (version 2 of the paper)

This file declares and proves the three compared results (`theorem_1_1`, `lemma_4_1`,
`lemma_4_2`) in namespace `Phi4Critical.Model`, matching `RegistryChallenge.lean`
declaration-for-declaration.
-/

@[expose] public section
noncomputable section

namespace Phi4Critical.Model

open Phi4Critical.Proofs

/-- **Theorem 1.1** (Section 1, `\label{main}`): For fixed positive coupling `λ > 0`,
a fixed reference profile `f_*` (smooth, nonnegative, compactly supported and of integral one),
the cited inputs of Zhao, Goel 261-K, Huang,
Goel 287 and Peroni–Weber, and the two standard analytical inputs, there is a
unique centered tempered field law `Φ` realizing the critical compact-test limits.
(1) `Φ` has a locally integrable displacement covariance density `G` with `0 < A(r), V_r < ∞`,
    `G(x) ≍ A(|x|)` a.e., and `V_r ≍ A(r)` for all `r > 0`;
(2) Strict two-sided infrared powers `(1.1)`: `c (R/s)^{1+ε} ≤ A(s)/A(R) ≤ C (R/s)^{3/2 - ξ}`
    for `1 ≤ s ≤ R` (and hence pointwise a.e. decay `c' |x|^{-(3/2-ξ)} ≤ G(x) ≤ C' |x|^{-(1+ε)}`
    for `|x| ≥ 1`);
(3) For each K > 0 the lower bound (3.2) on minus half the fourth cumulant
    holds uniformly for four profiles supported in Q_K at every r > 0.
    For any four profiles, including repetitions and overlaps, (1.2) bounds
    minus the fourth cumulant above and below by profile-dependent positive
    multiples of V_r² min(r,1) for every r > 0.
(4) Tightness of the laws of `X_r / √V_r` (`r ≥ 1`) on tempered distributions, existence
    of an accumulation law, finite fourth moments on compact tests, and strictly
    negative fourth cumulant on every quadruple of nonzero nonnegative smooth compactly
    supported tests for every accumulation law as `r → ∞`. Each such limit admits
    a radial density on compact tests and excludes a Coulomb interval. -/
theorem theorem_1_1
    (S : Phi4Data)
    (hSite : ZhaoSiteInputs S)
    (hK : Goel261KInputs S)
    (hH : HuangInputs S)
    (hG : Goel287Inputs S)
    (hPW : PeroniWeberInputs S hG)
    (hStd : StandardAnalysisInputs.{0})
    (fStar : RealTest) (hfStar : IsProfile fStar) :
    ∃ P : FieldLaw, IsCriticalLaw S P ∧ (∀ Q, IsCriticalLaw S Q → Q = P) ∧
      (∀ f : RealTest, fieldMean P f = 0) ∧ FiniteFourth P ∧
      (∀ ν, IsAccumulationLaw P
        (fun r => if hr : 0 < r then Real.sqrt (fieldVar P (dilateTest r hr fStar)) else 1) ν →
        FiniteFourth ν ∧ RadialExclusion ν) ∧ Theorem1Conclusion P fStar := by
  obtain ⟨hZ⟩ := SiteAverage.toCell hSite
  obtain ⟨P, hP⟩ := Phi4Critical.Proofs.Realization.exists_critical S hZ hH hG hStd
  refine ⟨P, hP, fun _ hQ => Determination.critical_unique hStd hP hQ, ?_⟩
  let X : Phi4Setup := ⟨S, P, hP⟩
  obtain ⟨st1⟩ := Step1Transfer.step1_transfer X hZ hK hH hG
  exact ⟨st1.hmean_zero, Moments.fourth (Step1Transfer.critical_poly_integrable X hZ hH hG),
    fun ν hν => ⟨Moments.fourth (Moments.variance_limit X st1 fStar hfStar ν hν),
      Infrared.variance_limits X hZ hK hH hG hPW hStd st1 fStar hfStar ν hν⟩,
    Step6Theorem1.theorem_1_proved X hZ hK hH hG hPW hStd fStar hfStar⟩

/-- **Lemma 4.1** (Section 4, `\label{covariance}`): Under the cited inputs of `[Z]`, `[K]`,
`[H]`, `[G]`, `[PW]` and `StandardAnalysisInputs`, the unique tempered realization
of the critical zero-field continuum law is Euclidean invariant and reflection positive
across every plane (for real polynomials in smeared fields with compactly supported tests in
the open half-space, with integrable reflection products), and the same holds for every accumulation law of `X_R / √A(R)` as
`R → ∞`. -/
theorem lemma_4_1
    (S : Phi4Data)
    (hSite : ZhaoSiteInputs S)
    (hK : Goel261KInputs S)
    (hH : HuangInputs S)
    (hG : Goel287Inputs S)
    (hPW : PeroniWeberInputs S hG)
    (hStd : StandardAnalysisInputs.{0}) :
    ∃ P : FieldLaw, IsCriticalLaw S P ∧ (∀ Q, IsCriticalLaw S Q → Q = P) ∧
      FiniteReflection P ∧
      (∀ G, RepresentsCovDensity P G → ∀ ν,
        IsAccumulationLaw P (fun r => Real.sqrt (cubeAverage G r)) ν → FiniteReflection ν) ∧
      Lemma2Conclusion P := by
  obtain ⟨hZ⟩ := SiteAverage.toCell hSite
  obtain ⟨P, hP⟩ := Phi4Critical.Proofs.Realization.exists_critical S hZ hH hG hStd
  refine ⟨P, hP, fun _ hQ => Determination.critical_unique hStd hP hQ, ?_⟩
  let X : Phi4Setup := ⟨S, P, hP⟩
  obtain ⟨st1⟩ := Step1Transfer.step1_transfer X hZ hK hH hG
  exact ⟨Step4Lemma2.finite_reflection (Step1Transfer.critical_poly_integrable X hZ hH hG),
    fun G hrep ν hν => Step4Lemma2.finite_reflection (Moments.average_limit X st1 G hrep ν hν),
    Step4Lemma2.lemma_2_proved X hZ hK hH hG hPW hStd⟩

/-- **Lemma 4.2** (Section 4): Under the cited inputs of `[Z]`, `[K]`, `[H]`, `[G]`, `[PW]`,
and `StandardAnalysisInputs`, the critical law has a unique tempered realization.
Every accumulation law at cube-average normalization admits a radial density.
For any radial displacement covariance density `k` of any accumulation law of `X_R / √A(R)` as
`R → ∞`, there are no `a₀, b₀ > 0` with `k(t) = a₀ / t` almost everywhere on `(0, b₀)`. -/
theorem lemma_4_2
    (S : Phi4Data)
    (hSite : ZhaoSiteInputs S)
    (hK : Goel261KInputs S)
    (hH : HuangInputs S)
    (hG : Goel287Inputs S)
    (hPW : PeroniWeberInputs S hG)
    (hStd : StandardAnalysisInputs.{0}) :
    ∃ P : FieldLaw, IsCriticalLaw S P ∧ (∀ Q, IsCriticalLaw S Q → Q = P) ∧
      (∀ G, CompactCovariance P G → ∀ ν,
        IsAccumulationLaw P (fun r => Real.sqrt (cubeAverage G r)) ν → RadialExclusion ν) ∧
      Lemma3Conclusion P := by
  obtain ⟨hZ⟩ := SiteAverage.toCell hSite
  obtain ⟨P, hP⟩ := Phi4Critical.Proofs.Realization.exists_critical S hZ hH hG hStd
  refine ⟨P, hP, fun _ hQ => Determination.critical_unique hStd hP hQ, ?_⟩
  let X : Phi4Setup := ⟨S, P, hP⟩
  obtain ⟨st1⟩ := Step1Transfer.step1_transfer X hZ hK hH hG
  exact ⟨fun _ hg _ hν => Infrared.cube_limits X hZ hK hH hG hPW hStd st1 hg hν,
    Step5Lemma3.lemma_3_proved X hZ hK hH hG hPW hStd⟩

end Phi4Critical.Model
end
