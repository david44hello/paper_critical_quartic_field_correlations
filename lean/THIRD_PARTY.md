# Third-Party Lean 4 Sources

Two supporting PDE modules in `Phi4Critical/Proofs/` are adapted from upstream third-party Lean 4 sources (their full original license text is preserved in `../third_party/Apache-2.0.txt`):

1. **`Phi4Critical/Proofs/LaplaceMeanValue.lean`** (ball mean-value characterization of harmonic functions in Euclidean space):
   - Upstream origin: `facebookresearch/atlas-lean` (Copyright Meta Platforms, Inc. and affiliates).
   - Modifications made: placed in namespace `Phi4Critical.Proofs.PDE.LaplaceMeanValueWanted`, updated module header and imports for Lean v4.37.1 / Mathlib v4.37.1.
2. **`Phi4Critical/Proofs/WeylLemmaBall.lean`** (Weyl's lemma on balls in `ℝᵈ` via radial mollification):
   - Upstream origin: `facebookresearch/atlas-lean` (Copyright 2026 ATLAS Formalization Project).
   - Modifications made: placed in namespace `Phi4Critical.Proofs.PDE.WeylLemmaBall`, updated `LaplaceMeanValue` import path and module header for Lean v4.37.1 / Mathlib v4.37.1.

All other Lean files, documentation, and verification scripts in this repository are Copyright (C) Dave Goel 2026–now. Licensed under CC-BY-NC-SA-4.0. See `../LICENSE`.
