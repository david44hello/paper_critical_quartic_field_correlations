# The Critical 3D Quartic Quantum Field Never Becomes Gaussian, However Far You Zoom Out

This folder contains conditional Lean 4 proofs for [version 2 of Dave Goel’s paper](https://doi.org/10.5281/zenodo.25684553). It covers Theorem 1.1 and Lemmas 4.1 and 4.2. The results are conditional on explicit input structures for the cited lattice and continuum results, the deterministic Sobolev coordinates, and two standard compactness theorems. The lattice estimates use sums at the original lattice sites. Lean proves the conversion to cell integrals. For m_PW < m < m_PW + 3, Lean proves agreement of the high-mass laws from the individual character limits and the expected absolute difference bound for the two characters under the same lattice measure.

## What is in this repository

- [Lean 4 proofs and verification scripts](lean/README.md). The overview lists the assumptions and points to the guide and the claim map.
- [Third-party license](third_party/Apache-2.0.txt) for the two adapted PDE modules.

## Verification

```bash
cd lean
./scripts/check.sh
```

See [LICENSE](LICENSE), [NOTICE](NOTICE), and [the Apache license](third_party/Apache-2.0.txt) for rights and attribution.

Copyright (C) Dave Goel 2026–now. Licensed under CC-BY-NC-SA-4.0. See `LICENSE`.
