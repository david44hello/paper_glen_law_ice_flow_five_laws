# Five 3D Ice-Flow Laws Proven: Small Bumps Hold Back Thick Shelves Far Less Than Full-Depth Pinning Predicts

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/RNKZV.QSJHD  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25749360  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25749359

## Abstract

How fast an ice sheet loses ice to the sea depends on how the ice creeps, how floating shelves hold it back, how water channels beneath it close, and how it slides over rough rock. Ice is a power-law fluid (Glen's law with exponent n = 3), and most models simplify its three-dimensional flow. We prove five laws with explicit constants from the three-dimensional Stokes equations for such a fluid. (1) Topography: on a no-slip bed, with ice divides, margins of zero thickness or periodicity at the sides, the gravitational power of the full flow is at most (1 + η²/3)² times its shallow-ice value, where η is given explicitly by integrals of the surface slope and curvature. The stiffness of the ice may vary in space. (2) Pinning points: in ice of uniform stiffness B with far-field speed U, a circular rise of radius r through a wide shelf of thickness H feels a drag between 7.192 and 15.997 times B H U^(1/3) r^(2/3). In the limit of a very thick shelf, a hemispherical bump at its base feels only between 7.010 and 18.230 times B U^(1/3) r^(5/3), which is smaller by a factor of order r/H. Depth-integrated models that pin the whole ice column miss this factor. (3) Buttressing: consider a shelf of uniform thickness between no-slip side walls, without pinning points. If damage softens the ice by 70 (85) percent in the outer 5 percent of each half-width, the resistance to a prescribed inflow, without other loads, is at most 47.81 (24.53) percent of the one-dimensional ceiling for undamaged ice. (4) Water channels: in uniform ice of finite extent, shear along a channel of any cross-section never slows its closure, as long as the water pressure is not above the ice pressure. (5) Sliding: for uniform ice that slides without friction over a bed of small slopes and stays in contact with it, we bound the drag (with the usual linearized condition at the bed) for roughness on many scales at once, and for a sinusoidal bed we determine the drag constant to within 3.1 percent. The proofs pair explicit flow fields with explicit stress fields, and interval arithmetic certifies the integrals behind the decimal constants. Numerical solutions agree with the bounds in all tests that satisfy the hypotheses. Observations from Antarctica and Greenland show the scale of the problem, but they do not test the theorems.

## Lean 4 Source (Partial)

Lean 4 source: https://github.com/david44hello/paper_glen_law_ice_flow_five_laws/tree/main/lean (checked with lake comparator and nanoda 0.4.32).

Theorem numbers as in version 1 of the paper.

This formalization is partial: 6 composite declarations (`2` direct sub-result bundles and `4` conditional sub-result bundles) formalize abstract parts of Proposition 1 and algebraic, calculus, integral, asymptotic, and kernel-certified numerical-enclosure sub-results of Theorems 1–5 using only Lean's three standard axioms. The 4 conditional bundles assume explicit typed hypotheses for eleven bridge steps of this paper's own proof (including `StrongDualityInput` and softening minimality); the 3D PDE boundary-value formulations, piecewise-smooth velocity spaces, Proposition 1 uniqueness, settings (a)–(c), and Eq. (16), the `N = 0` case of Theorem 4 Claim 3a, SOS convexity of `I_dual`, and the variational drag, power, buttressing, compliance, and sliding functionals and bounds are not formalized in this repository. See [`lean/README.md`](lean/README.md), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for exact statement scope, hypotheses, and verification instructions.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_glen_law_ice_flow_five_laws/

## Contents

- `paper/glen_law_ice_flow_five_laws_v1.pdf`: the paper (v1, 37 pages).
- `paper/glen_law_ice_flow_five_laws_v1.tex`: its LaTeX source.
- `paper/fig1_laws2_4_exact.pdf, paper/fig2_laws3_5_exact.pdf, paper/fig3_continental_obs.pdf`: the figures.
- `lean/`: the Lean 4 partial formalization.
- `LICENSE`: repository license and copyright notice.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`) and Lean 4 partial formalization (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_glen_law_ice_flow_five_laws/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_glen_law_ice_flow_five_laws/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 12:06:49 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982168** (`2026-12-29 12:53:27 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_glen_law_ice_flow_five_laws/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_glen_law_ice_flow_five_laws/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (27 files under `lean/`) | RFC 3161 (DigiCert): `2026-12-29 14:33:00 UTC` (verified) | Bitcoin (OpenTimestamps): submitted `2026-12-29 14:33 UTC` (pending confirmation)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
