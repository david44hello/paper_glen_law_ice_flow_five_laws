<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

**Partial formalization:** formalizes abstract parts of Proposition 1 and algebraic, calculus, integral, asymptotic, and kernel-certified numerical-enclosure sub-results of Theorems 1–5 in Lean 4 with zero custom axioms, given explicit typed hypotheses for eleven bridge steps of this paper's own proof (including `StrongDualityInput` and softening minimality `J₁(u₁) ≤ J₁(u₂)`) listed below. **Not formalized in this repository:** the 3D `W^{1,p}_div` PDE boundary-value formulations, piecewise-smooth `W^{1,p}` velocity spaces, Proposition 1 uniqueness, settings (a)–(c), and Eq. (16), the `N = 0` case of Theorem 4 Claim 3a, SOS convexity of `I_dual`, and the variational drag, power, buttressing, compliance, and sliding functionals and bounds (`P_FS`, `F_rise`, `F_rumple`, `F_tot`, `F_butt`, `F_drive`, `W_ex`, `τ̄_b^{att}`, `τ̄_b^{cav}`).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | Every proof passes Lean 4's own kernel | passed |
| nanoda | An independent proof checker verifies the proof export | passed |
| Comparator | The Lean theorems that are proved are exactly the Lean declarations stated in `RegistryChallenge.lean` | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_glen_law_ice_flow_five_laws/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# Lean 4 Partial Formalization: Five 3D Ice-Flow Laws Proven: Small Bumps Hold Back Thick Shelves Far Less Than Full-Depth Pinning Predicts

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_glen_law_ice_flow_five_laws).

Machine-checked Lean 4 (`v4.37.1`, Mathlib) partial formalization of abstract parts of Proposition 1 and algebraic, calculus, integral, asymptotic, and numerical-enclosure sub-results of Theorems 1–5 of *Five 3D Ice-Flow Laws Proven: Small Bumps Hold Back Thick Shelves Far Less Than Full-Depth Pinning Predicts* (version 1).

## Scope, Direct Proofs, Explicit Hypotheses, and Unformalized Parts

Six composite theorem declarations (partial Proposition 1 and sub-results of Theorems 1–5) are stated in `GlenStokesIceLaw/Statements.lean`, mirrored with identical definitions in `RegistryChallenge.lean`, and re-exported in `GlenStokesIceLaw.lean` and `RegistrySolution.lean`:

| Paper Result (version 1) | Lean Declaration | Proof Modules |
|---|---|---|
| Proposition 1 (partial: Claims 1–3 excluding uniqueness, settings (a)–(c), and Eq. (16); Eqs. (5)–(15)) | `GlenStokesIceLaw.prop1_variational_duality` | `Prop1_Duality.lean` |
| Theorem 1 (partial: pointwise `siaCurvStress` under 2nd partial `DifferentiableAt`, `n = 3` Cauchy–Schwarz `P_dual` bound, solenoidal shallow lifts, weak softening & passive-ice lemmas; Eqs. (17)–(19), `P_dual` part of (22), Eq. (23)) | `GlenStokesIceLaw.thm1_law1_sia_lift_and_monotonicity` | `Thm1_Law1.lean` |
| Theorem 2 (partial: `n = 3` constants, 5 kernel-certified trial integrals, 1D radial/polynomial integrals, `n = 1` log limit, numeric ratio `18.230 / (6π · 4^(-1/3)) < 1.5353`, scalar `O(r/H)` division, discrete Hölder & `λ = 3` ratios) | `GlenStokesIceLaw.thm2_law2_p_capacity_and_fragmentation` | `Thm2_Law2.lean`, `NumCertEngine.lean`, `NumCert_2D_Core.lean`, `NumCert_2D.lean`, `NumCert_3D.lean` |
| Theorem 3 (partial: 1D Weertman integral, `x`-component `divTensor3` shift invariance, `D_1d / U_GL` algebra, `marginDamageCap` & `47.81%`/`24.53%` bounds, 3D div-free `embaymentHermiteStress` & `K_3` / `K_{3,lin}` integrals and limit `→ 1`) | `GlenStokesIceLaw.thm3_law3_shelf_buttressing_and_margin_collapse` | `Thm3_Law3.lean` |
| Theorem 4 (partial: 1D annulus radial integral & Nye limit, `n = 1` ellipse algebra, coaxial kinematics & Euler Beta-integral form of `₂F₁`, scalar `3 u_R - 2 arctan u_R` integral, `N > 0` weak antiplane inequality, dipole algebra & limits) | `GlenStokesIceLaw.thm4_law4_subglacial_conduit_closure` | `Thm4_Law4.lean` |
| Theorem 5 (partial: abstract probability-measure Jensen, exact rational Airy dual `I_dual` & its derivative, numeric `3.1%` bracket & elementary/`n = 1` constants, single-mode `\|cos φ\|` factor & `2^(-2/3) < 0.6300`, weighted-average bound & `U_c`) | `GlenStokesIceLaw.thm5_law5_rough_bed_sliding_and_cavitation` | `Thm5_Law5.lean`, `NumCertEngine.lean`, `NumCert_2D_Core.lean`, `NumCert_2D.lean` |

- **Zero custom axioms, zero `sorry`, zero `native_decide`:** all six declarations depend only on Lean's three standard axioms, verified by `PrintAxioms.lean`.
- **Proved directly from Mathlib:** pointwise Glen Young–Fenchel duality and inverse constitutive equivalence, extension independence, global weak duality, Euler stationarity, homogeneous power and pure linear resistance inequalities (from assumed minimizers and abstract virtual-work admissibility); pointwise `siaCurvStress` free-surface vanishing, symmetry, `τ_e²`, and 3D equilibrium (assuming pointwise 1st/2nd partial `DifferentiableAt`), `n = 3` Cauchy–Schwarz `P_dual` bound, parallel-slab algebra, solenoidal shallow lifts (`shallowLift`, `noSlipSIALift`); exact constants `c_-^{3D}(3)`, `c_-^{2D}(3)`, `C_{3,-}(3)`, `C_{3,-}(1)`, 1D radial/polynomial integrals and `n = 1` log limit, numeric prefactor `6π · 4^(-1/3)` and ratio `< 1.5353`, discrete Hölder inequality and `λ = 3` ratios; 1D Weertman integral, `x`-component `divTensor3` shift invariance (under `DifferentiableAt` of `σ_xx`), `D_1d / U_GL` algebra, `marginDamageCap` and `47.81%`/`24.53%` bounds, 3D divergence-free `embaymentHermiteStress` with `x = 0, L` tractions, plane-stress `τ_e²`, and exact polynomial `K_3(λ)` / `K_{3,lin}(λ)` integrals with limit `→ 1`; 1D annulus radial integral, Nye limit, `n = 1` ellipse inequalities, coaxial kinematics and Beta-integral substitution for `hypergeom2F1_13_12_32`, scalar `3 u_R - 2 arctan u_R` integral and small-argument limits, finite-annulus harmonic dipole BCs, Fourier identity, exact `R_out → ∞` limit `(22π/3) R² τ_bg⁴`, primal-lower algebra, and `n = 1` limit `2π`; abstract probability-measure concave Jensen, exact rational Airy dual `I_dual`, its derivative, `1.1389 < 1.138988 < I_dual(0.814)^(-1/3)`, elementary and `n = 1` constants, single-mode `|cos φ|` factor and `2^(-2/3) < 0.6300`, weighted-average integral bound and scalar `U_c` algebra; and six non-elementary trial integral upper bounds (`< 15.997`, `< 18.220`, `< 40.68`, `< 27.436`, `< 1.1741`, `< 18.230`) plus `cNKPlusElem 3 < 1.2170` (via `Γ(7/3) = (4/3) ∫_0^∞ e^(-x^3) dx`) certified inside Lean's kernel via pure-`Nat` `decide +kernel`.
- **Explicit typed hypotheses (own-proof bridge steps assumed, not proved in this repository):**
  1. `StrongDualityInput P` in Proposition 1 Claim 1b (which assumes the full strong-duality conclusion of Proposition 1 Claim 1 / Appendix A — existence of primal/dual optimizers and zero duality gap, packaging this paper's Appendix A application of Nečas 2012, Diening–Růžička–Schumacher 2010, Ekeland–Témam 1999, Galdi 2011), together with the abstract virtual-work predicate `GlenStokesProblem.IsStaticallyAdmissible`, classical pointwise `DifferentiableAt` on velocity fields in Proposition 1 Claims 1b, 2, and 3 (excluding non-smooth or piecewise-smooth `W^{1,p}` fields), and direct assumed minimizer `uStar` plus integrability hypotheses in Proposition 1 Claims 2 and 3.
  2. The remaining bridge steps of this paper's own proof assumed as hypotheses: (a) softening minimality `J₁(u₁) ≤ J₁(u₂)`, Euler stationarity `J_k(u_k) = -L(u_k)/(n+1)`, domain-restriction minimality `bulkDiss Ω₁ B n u₁ ≤ bulkDiss Ω₁ B n u₂`, classical pointwise `DifferentiableAt` on `Ω₁`, and the Appendix B Euler–Lagrange test identity in Theorem 1 Claim 3; (b) scalar drag-bound hypotheses on bare reals `Frumple` and `Frise` in Theorem 2 Claim 2; and (c) strictly positive `N > 0` (omitting `N = 0`) together with the Appendix E 2.5D orthogonal block energy identity and zero-shear dual-bound inequality on bare reals `Sdot_coupled`, `Sdot_zero` in Theorem 4 Claim 3.
- **Unformalized paper results:** Proposition 1 Claim 1 uniqueness, settings (a)–(c), and Eq. (16); `C^{1,1}` weak regularity, `O(ε²)` scaling, strict softening monotonicity, and passive-ice PDE geometry/(i)–(iii) in Theorem 1; SOS convexity of `I_dual` in Theorem 5; and all 3D `W^{1,p}_div` PDE boundary-value formulations, stress/velocity fields (in Theorems 2, 4, 5), and variational drag, power, buttressing, compliance, and sliding functionals and bounds (`P_FS`, `F_rise`, `F_rumple`, `F_tot`, `F_butt`, `F_drive`, `W_ex`, `τ̄_b^{att}`, `τ̄_b^{cav}`) across Theorems 1–5 (Eqs. (20)–(22), (24), (26), (28)–(30), (32)–(47), plus the Gamma identities of Eq. (25)).

## How to Verify

Install Lean 4 via `elan` (matching `lean-toolchain`: `leanprover/lean4:v4.37.1`), then run:

```bash
./scripts/check.sh
```

Expected final output: `PrintAxioms.lean` lists only Lean's three standard axioms for all six declarations, followed by `ALL CHECKS PASSED`.

To compare the proved declarations against `RegistryChallenge.lean` using Comparator:

```bash
lake --no-cache comparator
```

Expected final output: `Your solution is okay!`

See `WHAT_TO_READ.md` for a guided reading order and `CLAIM_MAP.tsv` for the claim-by-claim correspondence with version 1 of the paper.

## Rights

Copyright (C) Dave Goel 2026–now. All rights reserved. See `LICENSE`.
