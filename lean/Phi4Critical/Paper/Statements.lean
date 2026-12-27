-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Phi4Critical.Model
import Phi4Critical.Proofs.Step4Lemma2
import Phi4Critical.Proofs.Step5Lemma3
import Phi4Critical.Proofs.Step6Theorem1

/-!
# Compared main statements (version 1 of the paper)

This file declares and proves the three compared results (`theorem_1_1`, `lemma_4_1`,
`lemma_4_2`) in namespace `Phi4Critical.Model`, matching `RegistryChallenge.lean`
declaration-for-declaration.
-/

@[expose] public section
noncomputable section

namespace Phi4Critical.Model

/-- **Theorem 1.1** (Section 1, `\label{main}`): For fixed positive coupling `λ > 0`,
a fixed reference profile `f_*`, and the critical zero-field continuum `ϕ⁴₃` law `Φ`
satisfying the cited external inputs of Zhao ([Z]), Goel 261-K ([K]), Huang ([H]),
Goel 287 ([G]), Peroni--Weber ([PW]), two model-independent standard nuclear-space
compactness hypotheses (`StandardAnalysisInputs`), and three modeling strengthenings
packaged inside `Goel287Inputs` (`torus_mesh_weak_limit` on `𝓢'(ℝ³)` beyond
`[G, Prop 3.2]` in `H⁻³(𝕋_L³)`, a single mass-independent `traceMap` across all real
masses derived in Section 4 from cross-mass equivalence, and the globally
`E(3)`-equivariant a.e.-convergent collar approximation family
`collarApprox_transport`/`collarApprox_tendsto_ae` packaging Section 4's
transported-approximation step beyond `[G, Lemma 3.3]`):
(1) `Φ` has a locally integrable displacement covariance density `G` with `0 < A(r), V_r < ∞`,
    `G(x) ≍ A(|x|)` a.e., and `V_r ≍ A(r)` for all `r > 0`;
(2) Strict two-sided infrared powers `(1.1)`: `c (R/s)^{1+ε} ≤ A(s)/A(R) ≤ C (R/s)^{3/2 - ξ}`
    for `1 ≤ s ≤ R` (and hence pointwise a.e. decay `c' |x|^{-(3/2-ξ)} ≤ G(x) ≤ C' |x|^{-(1+ε)}`
    for `|x| ≥ 1`);
(3) Shape-uniform fourth-cumulant lower bound `(3.2)` and two-sided scaling `(1.2)`:
    `-cum(X_r(f₁),...,X_r(f₄)) ≍ V_r² min(r, 1)` for all `r > 0` and any four profiles
    `f₁, f₂, f₃, f₄` (allowing repetitions and overlaps);
(4) Tightness of the laws of `X_r / √V_r` (`r ≥ 1`) on tempered distributions and strictly
    negative fourth cumulant on every quadruple of nonzero nonnegative smooth compactly
    supported tests for every accumulation law as `r → ∞`. -/
theorem theorem_1_1
    (S : Phi4Setup)
    (hZ : ZhaoInputs S)
    (hK : Goel261KInputs S)
    (hH : HuangInputs S)
    (hG : Goel287Inputs S)
    (hPW : PeroniWeberInputs S hG)
    (hStd : StandardAnalysisInputs)
    (fStar : RealTest) (hfStar : IsProfile fStar) :
    Theorem1Conclusion S fStar :=
  Phi4Critical.Proofs.Step6Theorem1.theorem_1_proved S hZ hK hH hG hPW hStd fStar hfStar

/-- **Lemma 4.1** (Section 4, `\label{covariance}`): Under the cited inputs of `[Z]`, `[K]`,
`[H]`, `[G]`, `[PW]`, `StandardAnalysisInputs`, and the three modeling strengthenings in
`Goel287Inputs` (`torus_mesh_weak_limit` on `𝓢'(ℝ³)`, mass-independent `traceMap`, and
globally `E(3)`-equivariant a.e.-convergent `collarApprox_transport`/`collarApprox_tendsto_ae`),
the critical zero-field continuum `ϕ⁴₃` law is Euclidean invariant and reflection positive
across every plane (for real polynomials in smeared fields with compactly supported tests in
the open half-space), and the same holds for every accumulation law of `X_R / √A(R)` as
`R → ∞`. -/
theorem lemma_4_1
    (S : Phi4Setup)
    (hZ : ZhaoInputs S)
    (hK : Goel261KInputs S)
    (hH : HuangInputs S)
    (hG : Goel287Inputs S)
    (hPW : PeroniWeberInputs S hG)
    (hStd : StandardAnalysisInputs) :
    Lemma2Conclusion S :=
  Phi4Critical.Proofs.Step4Lemma2.lemma_2_proved S hZ hK hH hG hPW hStd

/-- **Lemma 4.2** (Section 4): Under the cited inputs of `[Z]`, `[K]`, `[H]`, `[G]`, `[PW]`,
`StandardAnalysisInputs`, and the three modeling strengthenings in `Goel287Inputs`
(`torus_mesh_weak_limit` on `𝓢'(ℝ³)`, mass-independent `traceMap`, and globally
`E(3)`-equivariant a.e.-convergent `collarApprox_transport`/`collarApprox_tendsto_ae`), for any
radial displacement covariance density `k` of any accumulation law of `X_R / √A(R)` as
`R → ∞`, there are no `a₀, b₀ > 0` with `k(t) = a₀ / t` almost everywhere on `(0, b₀)`. -/
theorem lemma_4_2
    (S : Phi4Setup)
    (hZ : ZhaoInputs S)
    (hK : Goel261KInputs S)
    (hH : HuangInputs S)
    (hG : Goel287Inputs S)
    (hPW : PeroniWeberInputs S hG)
    (hStd : StandardAnalysisInputs) :
    Lemma3Conclusion S :=
  Phi4Critical.Proofs.Step5Lemma3.lemma_3_proved S hZ hK hH hG hPW hStd

end Phi4Critical.Model
end
