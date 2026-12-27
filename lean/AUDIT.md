# Kernel axiom audit

Lean reported dependencies for 33 distinct declarations in 18 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 3.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `Phi4Critical.Model.Goel287Inputs.carry_observe` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Phi4Critical.Model.Goel287Inputs.mesh_limit_torus` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `Phi4Critical.Model.Goel287Inputs.torus_mesh_weak_limit` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `Phi4Critical.Model.Goel287Inputs.torus_predict` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Phi4Critical.Model.HuangInputs.wick_even` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `Phi4Critical.Model.PeroniWeberInputs.infVol_predict` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Phi4Critical.Model.PeroniWeberInputs.pw_compact` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `Phi4Critical.Model.TorusFrame.latticeField_apply` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `Phi4Critical.Model.lemma_4_1` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `Phi4Critical.Model.lemma_4_2` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `Phi4Critical.Model.sameLocalLaw_of_char` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `Phi4Critical.Model.theorem_1_1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `Phi4Critical.Proofs.Determination.critical_unique` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `Phi4Critical.Proofs.Determination.eq_of_sameLocalLaw` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `Phi4Critical.Proofs.Infrared.cube_limits` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `Phi4Critical.Proofs.Infrared.variance_limits` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `Phi4Critical.Proofs.LatticeBasics.lattice_exp_moment_of_mass_shift` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `Phi4Critical.Proofs.LatticeBasics.lattice_mass_shift` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `Phi4Critical.Proofs.Moments.fourth` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `Phi4Critical.Proofs.Moments.variance_limit` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `Phi4Critical.Proofs.Realization.exists_critical` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `Phi4Critical.Proofs.SiteAverage.toCell` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `Phi4Critical.Proofs.SiteCounting.siteSum_eq_integral` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `Phi4Critical.Proofs.SiteTorus.torus_cells` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `Phi4Critical.Proofs.Step1Transfer.step1_transfer` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `Phi4Critical.Proofs.Step2Cumulant.fourth_cumulant_two_sided` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `Phi4Critical.Proofs.Step2Cumulant.fourth_cumulant_uniform_lower` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `Phi4Critical.Proofs.Step3Tightness.accumulation_limit_data_A` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Phi4Critical.Proofs.Step3Tightness.accumulation_nongaussian_V` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `Phi4Critical.Proofs.Step3Tightness.rescaled_tight_V` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `Phi4Critical.Proofs.Step4Lemma2.exists_radial_cov_density` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `Phi4Critical.Proofs.Step4Lemma2.transverse_gaussian_monotonicity` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `Phi4Critical.Proofs.Step6Theorem1.lower_power_bound` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
