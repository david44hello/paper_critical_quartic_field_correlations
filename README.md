# The Critical 3D Quartic Quantum Field Never Becomes Gaussian, However Far You Zoom Out

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/PKBXM.FKVCQ  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25684553  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25672577

## Abstract

We study the three-dimensional continuum quartic field (φ⁴₃) at its critical mass and at zero external field, for every fixed positive coupling. At large distances r, the density of its two-point covariance decays almost everywhere strictly faster than 1/r and strictly slower than 1/r^(3/2). On both sides we gain a positive power, which may depend on the coupling. This follows from two-sided bounds on the ratio of cube averages of the covariance at any two scales 1 ≤ s ≤ R. We also find the order of the fourth cumulant at every scale. For four fixed smooth compactly supported probability profiles dilated to scale r, minus the fourth cumulant of the four averages of the field, divided by the squared variance of one reference average, is comparable to min(r, 1). Hence, when the field is rescaled and normalized to unit variance on a reference profile, every subsequential limit at large scales is non-Gaussian. The proof combines critical lattice estimates with a four-point inequality that retains the local quartic term. To improve on the power 1, we show that no such limit has an exact Coulomb covariance near the origin, by testing the field against three averages near a line segment.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_critical_quartic_field_correlations/tree/main/lean (checked with `lake comparator` and `nanoda 0.4.32`). All 3 compared results of version 2 (Theorem 1.1, Lemma 4.1, and Lemma 4.2 — 0 unconditional and 3 conditional on the explicit inputs below) are proved using only Lean's three standard axioms, with no custom axioms and no steps of this paper assumed as hypotheses. The formalization starts from explicit lattice data, torus laws, and six named input structures covering the cited results from Zhao (Zenodo 25449305), Goel (Zenodo 25627788), Huang (Hexagon 2612.02399v2), Goel (Zenodo 25645977), and Peroni–Weber (arXiv:2612.37339v2), two standard nuclear-space compactness principles (Minlos–Lévy tightness and Prokhorov product compactness), and the deterministic Sobolev coordinates; Lean constructs the critical law on tempered distributions from local limits, converts discrete lattice estimates to cell integrals, proves agreement of the high-mass laws on `(m_PW, m_PW + 3)`, and proves every conclusion of Theorem 1.1, Lemma 4.1, and Lemma 4.2 from those inputs. Constructing an instance of the inputs from physical constants, proving the cited results from first principles, the separate prose corollary for two fixed separated averages, and historical comparisons are outside this formalization. See [`lean/README.md`](lean/README.md), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and the [claim map](lean/CLAIM_MAP.tsv).

Theorem numbers as in version 2 of the paper.

## Contents

- `paper/critical_quartic_field_correlations_v2.pdf`: the paper (v2, 7 pages).
- `paper/critical_quartic_field_correlations_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `third_party/`: required license texts for earlier or third-party material.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. All rights reserved.
- Earlier public files and adapted portions listed by path or revision in `NOTICE` retain their original Apache-2.0 terms (see `NOTICE` and `third_party/Apache-2.0.txt`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1-lean`** — [`timestamps/v1-lean/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_critical_quartic_field_correlations/blob/main/timestamps/v1-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1-lean/SHA256SUMS.txt`](https://github.com/david44hello/paper_critical_quartic_field_correlations/blob/main/timestamps/v1-lean/SHA256SUMS.txt) (32 files: lean/) | RFC 3161 (DigiCert): `2026-12-27 10:57:49 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981830** (`2026-12-27 12:07:45 UTC`)
- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_critical_quartic_field_correlations/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_critical_quartic_field_correlations/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 01:50:19 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981776** (`2026-12-27 01:58:41 UTC`)
- **`v2-lean`** — [`timestamps/v2-lean/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_critical_quartic_field_correlations/blob/main/timestamps/v2-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2-lean/SHA256SUMS.txt`](https://github.com/david44hello/paper_critical_quartic_field_correlations/blob/main/timestamps/v2-lean/SHA256SUMS.txt) (43 files: lean/) | RFC 3161 (DigiCert): `2026-12-27 18:33:32 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981876** (`2026-12-27 18:51:23 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_critical_quartic_field_correlations/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_critical_quartic_field_correlations/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 11:20:32 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981830** (`2026-12-27 12:07:45 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
