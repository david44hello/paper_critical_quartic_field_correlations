<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

This is a partial proof. Lean derives all three main results of the paper (Theorem 1.1, Lemma 4.1, and Lemma 4.2) from cited theorems of five external preprints, two model-independent standard nuclear-space compactness theorems, and these five steps of this paper's own proof that are assumed here, not proved (listed below; zero custom Lean axioms): the tempered realization `criticalLaw` supplied by type in `Phi4Setup`, and four Section 4 hypotheses in `Goel287Inputs` (`torus_mesh_weak_limit` on `S'(R^3)`, `prop_3_2_mass_shift`, mass-independent `traceMap`, and globally `E(3)`-equivariant a.e.-convergent `collarApprox`).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | the proofs typecheck in Lean's kernel using only the three standard axioms | passed |
| nanoda | an independent proof checker verified the exported proofs | passed |
| Comparator | the 3 compared theorems match their stated Lean declarations in RegistryChallenge.lean | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_critical_quartic_field_correlations/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: The Critical 3D Quartic Quantum Field Never Becomes Gaussian, However Far You Zoom Out

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_critical_quartic_field_correlations).

Theorem numbers as in version 1 of the paper.

This folder formalizes and proves the main theorem and both core lemmas of the paper for every law `criticalLaw` in a `Phi4Setup` (with positive coupling `λ > 0`) that satisfies the six explicit hypothesis structures listed below (the paper's critical zero-field continuum `ϕ⁴₃` law is the intended instance):

- **Theorem 1.1** (`Phi4Critical.Model.theorem_1_1`): derived (partial proof), given the cited external hypotheses, two model-independent standard compactness hypotheses, four Section 4 simplifications/derivations in `Goel287Inputs`, and the tempered realization in `Phi4Setup` listed below. Establishes a locally integrable displacement covariance density `G` (for all Schwartz tests), `0 < A(r), V_r < ∞`, almost-everywhere comparability `G(x) ≍ A(‖x‖)` and `V_r ≍ A(r)`, strict two-sided infrared power bounds `(1.1)` (`c (R/s)^(1+ε) ≤ A(s)/A(R) ≤ C (R/s)^(3/2-ξ)` for `1 ≤ s ≤ R`, together with the almost-everywhere pointwise decay corollary for `‖x‖ ≥ 1`), for each `K > 0` a shape-uniform lower bound `(3.2)` (`c_K A(r)² min(r, 1)` on minus half the fourth cumulant for all profiles supported in `Q_K`), the two-sided fourth-cumulant scaling `(1.2)` (`-cum(X_r(f₁),...,X_r(f₄)) ≍ V_r² min(r, 1)` for all `r > 0` and any four profiles, allowing repetitions and overlaps), tightness of `X_r / √V_r` (`r ≥ 1`) on tempered distributions, and strictly negative fourth cumulant on every quadruple of nonzero nonnegative smooth compactly supported tests for every accumulation law as `r → ∞` (finiteness of the fourth moments is proved in the library and is not repeated in the compared statement).
- **Lemma 4.1** (`Phi4Critical.Model.lemma_4_1`): derived (partial proof), given the same six hypothesis structures (including the four Section 4 simplifications/derivations in `Goel287Inputs` and `Phi4Setup`). Establishes Euclidean invariance and reflection positivity across every plane (for real polynomials in smeared fields with compactly supported tests in the open half-space) for `criticalLaw` and for every accumulation law of `X_R / √A(R)` as `R → ∞`.
- **Lemma 4.2** (`Phi4Critical.Model.lemma_4_2`): derived (partial proof), given the same six hypothesis structures and `Phi4Setup`. For any function `k : ℝ → ℝ` such that `k(‖x‖)` represents the covariance density of an accumulation law of `X_R / √A(R)` as `R → ∞`, there are no `a₀, b₀ > 0` with `k(t) = a₀ / t` a.e. on `(0, b₀)` (existence of such a radial density `k` is proved in the library).

## What is assumed

All three compared theorems are conditional (0 unconditional, 3 conditional; zero custom Lean axioms). Six explicit parameter structures in `Phi4Critical/Model.lean` (and mirrored verbatim in `RegistryChallenge.lean`) are passed as theorem parameters carrying the cited external preprint results and two model-independent standard compactness theorems absent from Mathlib, together with four Section 4 simplifications/derivations inside `Goel287Inputs` (each is a named hypothesis of the theorem, rather than proved here):

- `ZhaoInputs` (`[Z]`, Zhao, Zenodo 25449305): Proposition 2 (critical lattice pair comparison `(2.1)`, rough power bounds `(2.2)`, and bubble bound `(2.3)`), the periodic torus comparison `(3.12)` and following paragraph (for large sides and sufficiently fine mesh depending on the side, together with nonnegativity of the periodic pair), and the raw squared-site tree bound `(B.2)`.
- `Goel261KInputs` (`[K]`, Goel, Zenodo 25627788): Proposition 6.1 finite-torus four-row inequality `(3.1)` with diagonal contact term `1 / (12λ)` and paired upper bounds.
- `HuangInputs` (`[H]`, Huang, Hexagon 2612.02399v2, with `[K, §6.1]`): even-moment Gaussian/Wick domination `(2.9)` stated directly for nonnegative smears under the quartic lattice Gibbs law.
- `Goel287Inputs` (`[G]`, Goel, Zenodo 25645977): finite-marginal mesh convergence for compactly supported smooth tests in `[-L/4, L/4]³` (`§7`), weak mesh convergence and tightness of the zero-extended torus laws on `TemperedField = 𝓢'(ℝ³)` for every real mass (`torus_mesh_weak_limit`, stronger than `[G, Prop 3.2]`, which proves convergence in `H⁻³(𝕋_L³)`), finite-marginal volume convergence (`§7`), `d_a → μ_c` and `L²` density convergence (`§7`), the uniform one-shift exponential bound `E_b[exp((δ/2) Q_a)] ≤ C` for every real `δ` and `b ≥ b_high` (derived in the paper from the logarithmic derivative estimate in the proof of Proposition 3.2 and assumed here in this final form), abstract bounded charts and local normality of `criticalLaw` (`§1.1, §7`), abstract bounded `C²` domains, boundary trace spaces with a single mass-independent Borel trace map `traceMap D` across all real masses (derived in Section 4 of this paper from cross-mass equivalence, assumed directly here) and a globally `E(3)`-equivariant a.e.-convergent family of collar approximations (`collarApprox_transport`, `collarApprox_tendsto_ae`, packaging Section 4's transported-approximation step alongside `[G, Lemma 3.3]`) with continuous trace transport (from which Lean proves a.e. compatibility of the sharp traces), interior observables, exterior events, exterior DLR conditional equations with common conditional kernels `κ_{D,m}` (`Theorem 1.1, Prop 5.1`), and uniqueness of the locally normal exterior DLR state at `μ_c` (`Theorem 7.1`).
- `PeroniWeberInputs` (`[PW]`, Peroni–Weber, arXiv:2612.37339v2, with `[G, Prop 5.1 & (5.1)]`): high-mass Euclidean invariance (`Theorems 1.1` and `1.10(i)`), identification of the extension with the atomic-embedding infinite-volume law (`Lemma 1.6`, `(1.19)`), exterior DLR conditional equations, and same-mass mutual local equivalence with enclosing torus laws on bounded charts.
- `StandardAnalysisInputs` (model-independent standard theorems absent from Mathlib): (1) Minlos–Levy continuity / Prokhorov tightness on tempered distributions `𝓢'(ℝ³)` for centered laws with finite second moments and variances bounded by `C(‖f‖₁² + ‖f‖₂²)`, together with a weakly convergent subsequence of every sequence, and (2) Prokhorov sequential compactness on `𝓢'(ℝ³) × ℝ` from first marginals that converge weakly to a tight law and an integrable real coordinate with uniformly bounded first absolute moment.

The continuum laws `torusLaw` and `criticalLaw` are supplied by type as Borel probability measures on tempered distributions `𝓢'(ℝ³)`, and `B_a`, `C_a0`, `b_c`, `G_a`, `mu_c` are abstract data constrained only by the six structures above (the paper's explicit counterterm formula for `B_a`, susceptibility-infimum definition of `μ_c`, and summability definition of `b_c` are not formalized). The joint exponential-tilt marginal identification, boundary trace transport compatibility, local normality of transported critical states, and exterior DLR equations for transported states are all proved in Lean (`Phi4Critical/Proofs/Step4Lemma2.lean`).

## What is not in Lean

- The cited external theorems and two model-independent compactness theorems in the six structures above are hypotheses rather than proved in this repository.
- The paper's explicit formulas defining `B_a`, `C_a`, `χ_{a,L}`, `μ_c`, and `b_c(a)`, and the construction of the continuum tempered realization of `criticalLaw` from compactly supported tests, are not formalized separately.
- The Section 1 prose corollary for two fixed separated averages at large distance `r` is not stated as a separate Lean theorem (Theorem 1.1 states the almost-everywhere pointwise decay of `G(x)` for `‖x‖ ≥ 1`).
- The Section 1 historical comparison remarks on earlier Ising and lattice papers are not formalized.

The one file with open proofs is `RegistryChallenge.lean`. It states the three compared theorems with all definitions for an independent check with `lake comparator`. Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). [CLAIM_MAP.tsv](CLAIM_MAP.tsv) lists the results of the paper one by one. Third-party notices for two adapted PDE helper modules stand in [THIRD_PARTY.md](THIRD_PARTY.md).

## How to verify

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
```

The last line is `PASS Build, source scan and mapped declaration audit.` The script does not build `RegistryChallenge`. The comparator checks that file separately (`lake comparator`). To print the axioms of the compared theorems, run `lake env lean PrintAxioms.lean`. They are Lean's three standard axioms.

Copyright (C) Dave Goel 2026–now. All rights reserved. See `../LICENSE`.
