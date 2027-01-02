<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All three results are conditional on the explicit inputs listed below. These include cited results from Zhao, Goel, Huang and Peroni–Weber, two standard compactness principles and explicit model data.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The proofs typecheck in Lean’s kernel using only the three standard axioms. | passed |
| nanoda | An independent kernel verified the exported proofs. | passed |
| Comparator | The three compared theorems match their stated Lean declarations in RegistryChallenge.lean. | passed |

An accumulation law is a weak limit along a sequence of scales r ≥ 1 tending to infinity. The formalization starts with lattice data, torus laws and the six input structures below. It constructs the critical law on tempered distributions from local limits, proves that a variance-normalized accumulation law exists and shows that every such law has a strictly negative fourth cumulant on the specified tests.

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_critical_quartic_field_correlations/
<!-- LIVE-LINKS-END -->

# The Critical 3D Quartic Quantum Field Never Becomes Gaussian, However Far You Zoom Out

Theorem numbers as in version 2 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_critical_quartic_field_correlations).

 [Paper](https://doi.org/10.5281/zenodo.25684553) · [Reading guide](WHAT_TO_READ.md) · [Claim map](CLAIM_MAP.tsv)

## Compared results

Each theorem in [Statements.lean](Phi4Critical/Paper/Statements.lean) includes existence and uniqueness of a tempered field law matching all compact-test volume limits. Fix a positive coupling and a critical zero-field model satisfying the inputs below. For Theorem 1.1 also fix a reference profile. A profile is a nonnegative smooth compactly supported function of integral one. A dilation at scale r is D_r f(x) = r⁻³ f(x/r). Write X_r(f) for the field applied to D_r f. The variance V_r uses the fixed reference profile. The cube average A(r) is r⁻³ times the integral over Q_r = [−r,r]³, so it uses the inverse cube of the radius.

| Paper | Lean result in `Phi4Critical.Model` | Conclusion |
| --- | --- | --- |
| Theorem 1.1 | `theorem_1_1` | A locally integrable covariance density on Schwartz tests, positivity and comparability of the cube average and variance, the strict powers (1.1) for 1 ≤ s ≤ R and almost everywhere pointwise decay for ‖x‖ ≥ 1. For all r > 0, the lower bound (3.2) on minus half the fourth cumulant is uniform over four profiles supported in a fixed cube Q_K with K > 0. The constants in (1.2) may depend on the four profiles. The variance-normalized laws are tight for scales at least one. The critical law is centered. Fourth moments on compact tests are finite for the critical law and all its variance-normalized limits. At least one accumulation law exists, and each has strictly negative fourth cumulant on every quadruple of nonzero nonnegative smooth compactly supported tests. Each limit admits a radial covariance density on compact smooth tests, and no such density is exactly Coulomb near zero. |
| Lemma 4.1 | `lemma_4_1` | Euclidean invariance and reflection positivity across every plane for the critical law and each accumulation law at cube-average normalization. Reflection products are integrable. Reflection positivity tests real polynomials in fields smeared with smooth tests of compact support in the open half-space. |
| Lemma 4.2 | `lemma_4_2` | No radial covariance density of any such accumulation law agrees almost everywhere with a positive multiple of the reciprocal radius on an interval starting at zero. A radial version exists. The exclusion applies to any radial density representing the covariance on compact smooth tests. |

## Inputs and scope

[Model.lean](Phi4Critical/Model.lean) states the explicit inputs, including the external theorems passed as theorem parameters. The cited results remain assumptions. The kernel checks deductions given these parameters. The package does not construct a simultaneous instance of all the parameters from the physical constants.

| Input | Assumptions used |
| --- | --- |
| `ZhaoSiteInputs` | [Z], Proposition 2 for lattice sums, the periodic comparison at (3.12) and the following paragraph, nonnegativity of the periodic pair on sufficiently large even tori for sufficiently fine meshes depending on the torus, and the squared-site tree bound (B.2) for nonnegative weights at critical bare mass. Lean converts the discrete estimates to cell integrals, absorbing boundary-cell factors into the comparison constants. |
| `Goel261KInputs` | [K], Proposition 6.1, for nonnegative weights at every real bare mass, on every even torus with n ≥ 1, including the four-row inequality with contact term 1/(12λ) for quartic coefficient λ, and the nonnegativity and paired upper bounds for minus half the fourth cumulant. |
| `HuangInputs` | [H], (2.9), for the ferromagnetic Ising blocks, with convergence of the block moments from [K], §6.1. For nonnegative smears the block moments are abstract sequences with an eventual inequality on even moments and the cited limits for every real bare mass, every even torus and n ≥ 1. Lean passes the inequality to the quartic model. |
| `Goel287Inputs` | [G], Theorem 1.1, Proposition 3.2 and its proof, Lemma 3.3, Proposition 5.1, and §7 including Theorem 7.1. These give the fixed-torus Sobolev mesh limits and L² convergence of the lattice density ratio to one for k ≥ k_min, a bound on the real log derivative on compact mass sets at b ≥ b_high for sufficiently fine meshes on these tori, convergence of d_a to μ_c, local volume limits, a sharp trace read at each fixed mass, the conditional equations, local normality and Gibbs uniqueness. The deterministic torus coordinates and local chart conventions are explicit parameters. |
| `PeroniWeberInputs` | [PW], Theorems 1.1 and 1.10(i), Lemma 1.6 and (1.19), with [G], Proposition 5.1, (5.1) and §7 for the atomic limit. The inputs give one fixed m_PW ≥ b_high. For m_PW < m < m_PW + 3 they give the two scalar character limits, a bound tending to zero on the expected absolute difference of the two complex characters at frequency one, and isometry invariance of the extension law. The exterior equations, and same-mass local equivalence on each chart U for every k ≥ chartEnclosing U, are assumed for m > m_PW. The two smears use the same finite lattice Gibbs measure on expanding tori. Lean derives equality of the limiting laws on the stated interval. |
| `StandardAnalysisInputs` | Minlos–Lévy compactness for laws uniformly continuous in probability at the origin of Schwartz space, and Prokhorov product compactness for a weakly converging field marginal with tight limit and an eventually uniformly bounded first absolute moment in the real coordinate. |

The [guide](WHAT_TO_READ.md) explains the deterministic periodization, the fixed exterior observation and the precise local interpretation of [G]. In particular, each trace reader may depend on mass. The proof transports predictions of interior observables and makes no pointwise identification of sharp traces at different masses.

The constants in the formal statements may depend on the setup and on the fixed reference profile. The non-Gaussianity criterion formalized here is strict negativity of the fourth cumulant. The Gaussian fourth-moment identity is outside the formalization. The counterterms, critical mass, critical bare masses, lattice pair function and torus laws are abstract data. The hypotheses tie the torus laws to the lattice for k ≥ k_min. The two high-mass laws are parameters of PeroniWeberInputs. The extension smear is a measurable observation map supplied as an input. Their defining constructions in the cited works, the counterterm and critical-mass formulas in the paper, the separate prose corollary for two fixed separated averages and the historical comparisons are outside this formalization. The Sobolev model, bounded charts, domains, observables, collar sigma-fields and trace kernels have abstract interfaces. The geometric meanings of the parameters, such as bounded open charts and C² domains, are conventions explained in the guide. Constructing these objects and proving the cited results from first principles is outside the package.

## How to verify

Install the version of Lean specified in `lean-toolchain` and run these commands from this folder.

```bash
./scripts/check.sh
lake env lean PrintAxioms.lean
lake comparator
```

The first command checks hashes, scans the source, builds the proofs and audits the mapped declarations. A successful run ends with `PASS Build, source scan and mapped declaration audit.` The last compares the solution with [RegistryChallenge.lean](RegistryChallenge.lean), which alone contains three open comparison goals. The audit permits only the three standard Lean axioms. The comparator configuration enables nanoda. See [third-party notices](THIRD_PARTY.md) for the two adapted PDE modules.

Copyright (C) Dave Goel 2026–now. Licensed under CC-BY-NC-SA-4.0. See `../LICENSE`.
