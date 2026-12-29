# Reading Guide

Theorem numbers as in version 1 of the paper (*Five 3D Ice-Flow Laws Proven: Small Bumps Hold Back Thick Shelves Far Less Than Full-Depth Pinning Predicts*).

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## Reading Order

1. **Definitions (`GlenStokesIceLaw/Defs.lean`):** Single consolidated definitions file containing 3D vector/tensor operations, Glen's flow law, `GlenStokesProblem`, `StrongDualityInput`, and selected physical functionals, constants, integrands, and stress/velocity expressions used by `Statements.lean`.
2. **Formal Statements (`GlenStokesIceLaw/Statements.lean`):** Six composite theorem declarations formalizing partial Proposition 1 and algebraic, calculus, integral, asymptotic, and numerical-enclosure sub-results of Theorems 1–5 of version 1 of the paper, with docstrings naming their hypotheses and omissions.
3. **Standalone Statement Mirror (`RegistryChallenge.lean` & `RegistrySolution.lean`):** Self-contained challenge file (identical definitions and theorem signatures with `sorry`) and solution module (`public import GlenStokesIceLaw`) checked against `comparator.json`.
4. **Axiom Check (`PrintAxioms.lean`):** Prints `#print axioms` for all six compared declarations (relying solely on Lean's three standard axioms, with zero custom axioms and zero `sorry`).
5. **Non-Vacuity Witnesses (`GlenStokesIceLaw/Examples.lean`):** Compiled concrete witnesses instantiating key definitions and theorems on explicit nonzero parameters.
6. **Proof Modules (`GlenStokesIceLaw/Proofs/`):**
   - `Prop1_Duality.lean` — Pointwise Young–Fenchel, inverse constitutive equivalence, extension independence, global weak duality, Euler stationarity, homogeneous power and pure linear resistance inequalities (Eqs. (5)–(15)).
   - `Thm1_Law1.lean` — Pointwise `siaCurvStress` equilibrium (under 2nd partial `DifferentiableAt`), `n = 3` Cauchy–Schwarz `P_dual` bound, solenoidal shallow lifts, weak softening and passive-ice forward/converse lemmas.
   - `Thm2_Law2.lean` — Exact `c_-^{3D}`, `c_-^{2D}`, `C_{3,-}` constants, 1D radial/polynomial integrals and `n = 1` log limit, prefactor `6π · 4^{-1/3}` and ratio `< 1.5353`, scalar `O(r/H)` division, discrete Hölder inequality and `λ = 3` ratios.
   - `Thm3_Law3.lean` — 1D Weertman integral, `x`-component `divTensor3` shift invariance, `D_1d / U_GL` algebra, `marginDamageCap` and `47.81%`/`24.53%` bounds, 3D divergence-free `embaymentHermiteStress`, exact `K_3(λ)` and `K_{3,lin}(λ)` polynomial integrals and limit `→ 1`.
   - `Thm4_Law4.lean` — 1D annulus radial integral and Nye limit, `n = 1` ellipse inequalities, 3D coaxial kinematics and Euler Beta-integral form of `₂F₁`, scalar `3 u_R - 2 arctan u_R` integral, `N > 0` weak antiplane inequality, finite-annulus harmonic dipole BCs, Fourier identity, and `R_out → ∞` limits.
   - `Thm5_Law5.lean` — Abstract probability-measure concave Jensen, exact rational Airy dual `I_dual`, derivative of `I_dual` (and positivity of an unlinked rational term), lower endpoint and gap arithmetic of the `3.1%` bracket, `cNKMinus 3 > 1.1006`, and `n = 1` constants (upper bounds `< 1.1741` and `cNKPlusElem 3 < 1.2170` are in `NumCert_2D.lean` / `NumCertEngine.lean`), single-mode `|cos φ|` factor and `2^{-2/3} < 0.6300`, weighted-average integral bound and scalar `U_c` algebra.
   - `NumCertEngine.lean`, `NumCert_2D_Core.lean`, `NumCert_2D.lean`, `NumCert_3D.lean` — Elementary kernel-certified enclosures for the six non-elementary trial integrals and `cNKPlusElem 3 < 1.2170` (`decide +kernel`, pure `Nat` arithmetic).
7. **Manuscript Correspondence (`CLAIM_MAP.tsv`):** Claim-by-claim map between version 1 propositions, theorems, and equations and Lean declarations, marking partial coverage and unformalized PDE links explicitly.

## Explicit Hypotheses and Unformalized 3D PDE Bridges

This is a **partial formalization**. Because Mathlib (`v4.37.1`) lacks 3D `W^{1,p}_div` Sobolev spaces, `L^p` Korn's inequality, Fenchel–Rockafellar strong duality, `L^p` Bogovskii / de Rham pressure reconstruction, Gauss–Green trace theorems on 3D Lipschitz domains, and `(1,p)`-capacity cutoffs, the formalization models the abstract variational problem via `GlenStokesProblem` (with classical pointwise `DifferentiableAt` on velocity fields rather than general `W^{1,p}`) and encodes both the full strong-duality conclusion of Proposition 1 Claim 1 / Appendix A (`StrongDualityInput`) and the remaining bridge steps of this paper's own proof (assumed minimizers `uStar` in Proposition 1 Claims 2–3; softening minimality `J₁(u₁) ≤ J₁(u₂)`, Euler stationarity, domain-restriction minimality `bulkDiss Ω₁ B n u₁ ≤ bulkDiss Ω₁ B n u₂`, classical pointwise `DifferentiableAt` on `Ω₁`, and Appendix B Euler–Lagrange test identity in Theorem 1 Claim 3; scalar drag-bound hypotheses on bare reals `Frumple` and `Frise` in Theorem 2 Claim 2; and `0 < N` — omitting `N = 0` — plus Appendix E 2.5D orthogonal block energy/dual-bound identities in Theorem 4 Claim 3) as explicit typed `Prop` hypotheses rather than axioms. The 3D PDE boundary-value formulations, variational drag/power/buttressing/compliance/sliding functionals (`P_FS`, `F_rise`, `F_rumple`, `F_tot`, `F_butt`, `F_drive`, `W_ex`, `τ̄_b^{att}`, `τ̄_b^{cav}`), Proposition 1 uniqueness/settings (a)–(c)/Eq. (16), and SOS convexity of `I_dual` are not formalized. The algebraic, calculus, integral, and numerical-enclosure sub-lemmas stated in `Statements.lean` are verified directly from Mathlib inside Lean's kernel.

## Independent Verification Checks

- **Lean 4 kernel (`./scripts/check.sh`):** compiles all library modules and prints `#print axioms` via `PrintAxioms.lean` for inspection and greps source files for `sorry`, `admit`, `native_decide`, or custom axioms.
- **Comparator (`lake --no-cache comparator`):** verifies that the proved Lean theorems in `RegistrySolution.lean` match the Lean declarations in `RegistryChallenge.lean` identically.
- **Independent proof checker (`nanoda`):** independently re-checks the proof export produced for the solution.

## Rights

Copyright (C) Dave Goel 2026–now. All rights reserved. See `LICENSE`.
