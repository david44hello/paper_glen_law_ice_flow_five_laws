-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import GlenStokesIceLaw.Defs
public import GlenStokesIceLaw.Proofs.Prop1_Duality
public import GlenStokesIceLaw.Proofs.Thm1_Law1
public import GlenStokesIceLaw.Proofs.Thm2_Law2
public import GlenStokesIceLaw.Proofs.Thm3_Law3
public import GlenStokesIceLaw.Proofs.Thm4_Law4
public import GlenStokesIceLaw.Proofs.Thm5_Law5
public import GlenStokesIceLaw.Proofs.NumCertEngine
public import GlenStokesIceLaw.Proofs.NumCert_2D
public import GlenStokesIceLaw.Proofs.NumCert_3D

@[expose] public section

/-!
# Formal Statements: Partial 3D Glen's-Law p-Stokes Variational Formalization

This file states and proves six composite theorem declarations covering abstract parts of
Proposition 1 and algebraic, calculus, integral, asymptotic, and kernel-certified
numerical-enclosure sub-results of Theorems 1–5 of:
*Five 3D Ice-Flow Laws Proven: Small Bumps Hold Back Thick Shelves Far Less Than Full-Depth
Pinning Predicts* (version 1):
1. `prop1_variational_duality` — Proposition 1 (`prop:duality`), Claims 1–3 excluding
   uniqueness, settings (a)–(c), and Eq. (16) (Eqs. (5)–(15)).
2. `thm1_law1_sia_lift_and_monotonicity` — Theorem 1 (`thm:law1`), pointwise `siaCurvStress`
   identities, `n = 3` Cauchy–Schwarz `P_dual` bound, solenoidal shallow lifts, and weak
   softening / passive-ice lemmas (Eqs. (17)–(19), `P_dual` part of (22), Eq. (23)).
3. `thm2_law2_p_capacity_and_fragmentation` — Theorem 2 (`thm:law2`), exact `n = 3` constants,
   five kernel-certified trial integrals, 1D radial/polynomial integrals, `n = 1` log limit,
   numeric ratio `18.230 / (6π · 4^{-1/3}) < 1.5353`, scalar `O(r/H)` division, and discrete
   Hölder fragmentation with `λ = 3` numeric ratios.
4. `thm3_law3_shelf_buttressing_and_margin_collapse` — Theorem 3 (`thm:law3`), 1D Weertman
   integral, `divTensor3` shift invariance, `D_1d / U_GL` algebra, `marginDamageCap` and
   `47.81%` / `24.53%` bounds, and 3D div-free `embaymentHermiteStress` with `K₃` / `K_{3,lin}`
   integrals and limit `→ 1`.
5. `thm4_law4_subglacial_conduit_closure` — Theorem 4 (`thm:law4`), 1D annulus radial integral
   and Nye limit, `n = 1` ellipse algebra, coaxial kinematics and Euler Beta-integral form of
   `₂F₁`, scalar `3 u_R - 2 arctan u_R` integral, `N > 0` weak antiplane inequality, and
   finite-annulus dipole algebra and limits.
6. `thm5_law5_rough_bed_sliding_and_cavitation` — Theorem 5 (`thm:law5`), abstract
   probability-measure Jensen, exact rational Airy dual `I_dual` and its derivative, numeric
   `3.1%` bracket and elementary / `n = 1` constants, single-mode `|cos φ|` factor and
   `2^{-2/3} < 0.6300`, and weighted-average integral bound with `U_c`.

Every theorem uses only Lean's three standard axioms.
This is a partial formalization: the 3D `W^{1,p}_div` PDE boundary-value formulations,
drag/power/buttressing/compliance/sliding functionals (`P_FS`, `F_rise`, `F_rumple`, `F_tot`,
`F_butt`, `F_drive`, `W_ex`, `τ̄_b^{att}`, `τ̄_b^{cav}`), `StrongDualityInput`, and the eight
3D PDE/virtual-work bridge steps of this paper's own proof are either explicit typed `Prop`
hypotheses or not formalized in this repository.
-/

open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace GlenStokesIceLaw

/-! ## Proposition 1: Exact 3D Convex Primal–Dual Variational Principle -/

/-- **Proposition 1 (`prop:duality`, partial: Claims 1–3 excluding uniqueness, settings (a)–(c),
and Eq. (16); Eqs. (5)–(15)).**
- (1a) Pointwise Glen–Young–Fenchel inequality, equality at `τ = glenStress B n D`, and inverse
  constitutive equivalence (`1 ≤ n`, `0 < B`, `A = B^(-n)`).
- (1b) For any `P : GlenStokesProblem` (requiring classical pointwise `DifferentiableAt` on
  `P.V₀`): extension independence of `Bfunc` (under `IsStaticallyAdmissible`, `uhat₁ - uhat₂ ∈ V₀`,
  pointwise `DifferentiableAt` of `uhat₂`, and integrability of bulk/basal work), global weak
  duality `Jdual σ τb ≤ J u` (under `u ∈ P.V`, `IsStaticallyAdmissible`, and six integrability
  hypotheses), and strong-duality existence/equality given `StrongDualityInput P` (which assumes
  the full strong-duality conclusion of Claim 1 / Appendix A; omits uniqueness of `u*`).
- (2) Homogeneous power enclosure (Eqs. (12)–(13)) for `P` with `uD_hat = 0` and `(C = 0 ∨ m = 1/n)`,
  given an assumed primal minimizer `uStar ∈ P.V₀` directly (plus positivity/nonnegativity for the
  scale-invariant bound and four integrability hypotheses for the dual bound).
- (3) Pure linear resistance enclosure (Eqs. (14)–(15); omits Eq. (16) and settings (a)–(c)) on
  measurable `Ω`, `1 ≤ n`, `0 ≤ U`, `0 < B`, `A = B^(-n)`, given divergence-free classically
  partially differentiable `V₀` and `u₁`, an assumed minimizer `uStar` with `uStar - U u₁ ∈ V₀`,
  `0 ≤ bulkDiss Ω B n uStar`, and virtual-work/unit-load/integrability hypotheses on `σ₁`. -/
theorem prop1_variational_duality :
    -- (1a) Pointwise Glen–Young–Fenchel, equality, and inverse constitutive equivalence
    (∀ {n B A : ℝ}, 1 ≤ n → 0 < B → A = B ^ (-n) → ∀ τ D : Mat3,
      matInner τ D ≤ (2 * B / glenP n) * (epsEff D) ^ (glenP n) +
        (2 * A / glenPConj n) * (tauEff τ) ^ (glenPConj n) ∧
      (τ = glenStress B n D ↔ D = glenStrainRate A n τ) ∧
      matInner (glenStress B n D) D =
        (2 * B / glenP n) * (epsEff D) ^ (glenP n) +
        (2 * A / glenPConj n) * (tauEff (glenStress B n D)) ^ (glenPConj n)) ∧
    -- (1b) Extension independence, global weak duality, and strong duality from `StrongDualityInput`
    (∀ (P : GlenStokesProblem),
      (∀ {σ : Vec3 → Mat3} {τb uhat₁ uhat₂ : Vec3 → Vec3},
        P.IsStaticallyAdmissible σ τb →
        (fun x i => uhat₁ x i - uhat₂ x i) ∈ P.V₀ →
        (∀ x ∈ P.Ω, ∀ i j, DifferentiableAt ℝ (fun t => uhat₂ (Function.update x j t) i) (x j)) →
        IntegrableOn (fun x => matInner (σ x) (strainRate3 uhat₂ x)) P.Ω volume →
        Integrable (fun x => dot3 (τb x) (P.ut uhat₂ x)) P.μb →
        P.Bfunc σ τb uhat₁ = P.Bfunc σ τb uhat₂) ∧
      (∀ {u : Vec3 → Vec3} {σ : Vec3 → Mat3} {τb : Vec3 → Vec3},
        u ∈ P.V → P.IsStaticallyAdmissible σ τb →
        IntegrableOn (fun x => (2 * P.B x / glenP P.n) * (epsEff (strainRate3 u x)) ^ (glenP P.n)) P.Ω volume →
        IntegrableOn (fun x => (2 * P.A x / glenPConj P.n) * (tauEff (dev (σ x))) ^ (glenPConj P.n)) P.Ω volume →
        IntegrableOn (fun x => matInner (σ x) (strainRate3 P.uD_hat x)) P.Ω volume →
        Integrable (fun x => (P.C x / (P.m + 1)) * (norm3 (P.ut u x)) ^ (P.m + 1)) P.μb →
        Integrable (fun x => (P.m / (P.m + 1)) * (P.C x) ^ (-(1 / P.m)) * (norm3 (τb x)) ^ (1 + 1 / P.m)) P.μb →
        Integrable (fun x => dot3 (τb x) (P.ut P.uD_hat x)) P.μb →
        P.Jdual σ τb ≤ P.J u) ∧
      (StrongDualityInput P →
        ∃ uStar ∈ P.V, ∃ σStar τbStar,
          (∀ u ∈ P.V, P.J uStar ≤ P.J u) ∧
          P.IsStaticallyAdmissible σStar τbStar ∧
          P.Jdual σStar τbStar = P.J uStar)) ∧
    -- (2) Homogeneous power enclosure (Eqs. (12)–(13))
    (∀ (P : GlenStokesProblem), P.uD_hat = (fun _ _ => 0) →
      ((∀ x, P.C x = 0) ∨ P.m = 1 / P.n) →
      ∀ {uStar : Vec3 → Vec3}, uStar ∈ P.V₀ → (∀ u ∈ P.V₀, P.J uStar ≤ P.J u) →
        let Pstar := P.L uStar
        Pstar = glenP P.n * (bulkPhi P.Ω P.B P.n uStar + basalPsi P.μb P.C P.m P.ut uStar) ∧
        P.J uStar = -(Pstar / (P.n + 1)) ∧
        (∀ u ∈ P.V₀, (P.n + 1) * (P.L u - bulkPhi P.Ω P.B P.n u - basalPsi P.μb P.C P.m P.ut u) ≤ Pstar) ∧
        (∀ u ∈ P.V₀, 0 < bulkPhi P.Ω P.B P.n u + basalPsi P.μb P.C P.m P.ut u → 0 ≤ P.L u →
          (P.L u) ^ (P.n + 1) / (glenP P.n * (bulkPhi P.Ω P.B P.n u + basalPsi P.μb P.C P.m P.ut u)) ^ P.n ≤ Pstar) ∧
        (∀ (σ : Vec3 → Mat3) (τb : Vec3 → Vec3), P.IsStaticallyAdmissible σ τb →
          IntegrableOn (fun x => (2 * P.B x / glenP P.n) * (epsEff (strainRate3 uStar x)) ^ (glenP P.n)) P.Ω volume →
          IntegrableOn (fun x => (2 * P.A x / glenPConj P.n) * (tauEff (dev (σ x))) ^ (glenPConj P.n)) P.Ω volume →
          Integrable (fun x => (P.C x / (P.m + 1)) * (norm3 (P.ut uStar x)) ^ (P.m + 1)) P.μb →
          Integrable (fun x => (P.m / (P.m + 1)) * (P.C x) ^ (-(1 / P.m)) * (norm3 (τb x)) ^ (1 + 1 / P.m)) P.μb →
          Pstar ≤ (P.n + 1) * (bulkPhiStar P.Ω P.A P.n σ + basalPsiStar P.μb P.C P.m τb))) ∧
    -- (3) Pure linear resistance enclosure (Eqs. (14)–(15))
    (∀ {Ω : Set Vec3}, MeasurableSet Ω → ∀ {n U : ℝ}, 1 ≤ n → 0 ≤ U →
      ∀ {B A : Vec3 → ℝ}, (∀ x ∈ Ω, 0 < B x) → (∀ x ∈ Ω, A x = (B x) ^ (-n)) →
      ∀ {V₀ : Set (Vec3 → Vec3)},
        (∀ v ∈ V₀, ∀ x ∈ Ω, divVec3 v x = 0) →
        (∀ v ∈ V₀, ∀ x ∈ Ω, ∀ i j, DifferentiableAt ℝ (fun t => v (Function.update x j t) i) (x j)) →
      ∀ {u₁ uStar : Vec3 → Vec3},
        (∀ x ∈ Ω, divVec3 u₁ x = 0) →
        (∀ x ∈ Ω, ∀ i j, DifferentiableAt ℝ (fun t => u₁ (Function.update x j t) i) (x j)) →
        (fun x i => uStar x i - U * u₁ x i) ∈ V₀ →
        (∀ u, (fun x i => u x i - U * u₁ x i) ∈ V₀ → bulkPhi Ω B n uStar ≤ bulkPhi Ω B n u) →
        0 ≤ bulkDiss Ω B n uStar →
        let Fstar := if U = 0 then 0 else bulkDiss Ω B n uStar / U
        (∀ u, (fun x i => u x i - U * u₁ x i) ∈ V₀ → Fstar * U ≤ bulkDiss Ω B n u) ∧
        (∀ σ₁ : Vec3 → Mat3,
          (∀ v ∈ V₀, IntegrableOn (fun x => matInner (σ₁ x) (strainRate3 v x)) Ω volume ∧
            (∫ x in Ω, matInner (σ₁ x) (strainRate3 v x)) = 0) →
          IntegrableOn (fun x => matInner (σ₁ x) (strainRate3 u₁ x)) Ω volume →
          (∫ x in Ω, matInner (σ₁ x) (strainRate3 u₁ x)) = 1 →
          IntegrableOn (fun x => 2 * A x * (tauEff (dev (σ₁ x))) ^ (n + 1)) Ω volume →
          IntegrableOn (fun x => 2 * B x * (epsEff (strainRate3 uStar x)) ^ (glenP n)) Ω volume →
          U ^ (n + 1) ≤ (Fstar * U) ^ n * (∫ x in Ω, 2 * A x * (tauEff (dev (σ₁ x))) ^ (n + 1)))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n B A hn hB hA τ D
    refine ⟨?_, glenStress_iff_glenStrainRate hn hB hA τ D, (pointwise_glen_young_eq hn hB hA D).symm⟩
    have hy := pointwise_glen_young_fenchel hn hB hA τ D
    exact le_trans hy.1 hy.2
  · intro P
    refine ⟨fun hadm hd hdiff hs ht => prop1_Bfunc_ext_indep P hadm hd hdiff hs ht,
      fun hu hadm h1 h2 h3 h4 h5 h6 => prop1_weak_duality P hu hadm h1 h2 h3 h4 h5 h6, ?_⟩
    rintro ⟨⟨uStar, huStar_V, huStar_min⟩, ⟨σStar, τbStar, hadm, heq⟩⟩
    exact ⟨uStar, huStar_V, σStar, τbStar, huStar_min, hadm, heq uStar huStar_V huStar_min⟩
  · intro P huD0 hHom uStar huStar_mem huStar_min
    exact prop1_claim2_power_enclosure P huD0 hHom huStar_mem huStar_min
  · intro Ω hΩ n U hn hU B A hB hA V₀ hV₀_div hV₀_diff u₁ uStar hu₁_div hu₁_diff huStar_mem huStar_min hDnn
    have h := prop1_claim3_resistance_enclosure hΩ hn hU hB hA hV₀_div hV₀_diff hu₁_div hu₁_diff
      huStar_mem huStar_min hDnn
    exact ⟨h.1, h.2.1⟩

/-! ## Theorem 1 (Law 1): Exact 3D SIA-Curvature Stress Lift, Kinematic Lifts, and Monotonicity -/

/-- **Theorem 1 (`thm:law1`, partial: pointwise stress/lift identities, `P_dual` bound, and weak
monotonicity/passive-ice lemmas; Eqs. (17)–(19), `P_dual` part of (22), Eq. (23)).**
Omits `P_FS`, Eqs. (20)–(21), `P_FS ≤ P_dual` in Eq. (22), `O(ε²)` scaling, Eq. (24), strict
softening monotonicity, and passive-ice PDE geometry/hypotheses (i)–(iii).
1. Pointwise `siaCurvStress` free-surface vanishing, symmetry, `τₑ(dev σ̃)²` (Eq. (19)), and
   3D equilibrium `∇ · σ̃ = (0, 0, ρᵢ g)` assuming pointwise 1st and 2nd partial `DifferentiableAt`
   of `s` at `x`; `n = 3` Cauchy–Schwarz bound `pDualNoSlipN3 ≤ pSIA (1 + η²/3)²` assuming
   measurable `Ω`, `0 ≤ A`, three integrability hypotheses, and `0 < pSIA`; and exact parallel-slab
   algebraic identities (`0 ≤ α`, `|∇_h s|² = α²`, `Δ_h s = 0`).
2. Solenoidal `shallowLift` with basal kinematic BC (Eq. (23)), and solenoidal `noSlipSIALift`
   with zero-velocity basal BC assuming `Continuous` horizontal divergence integrand.
3. Weak softening monotonicity (`L u₂ ≤ L u₁`, assuming measurable `Ω`, `1 ≤ n`, `0 < m`,
   `B₁ ≤ B₂`, `C₁ ≤ C₂`, minimality, both Euler-stationarity identities, and four integrability
   hypotheses); passive-ice forward monotonicity and a.e. zero strain rate on `Ω₂ \ Ω₁` (assuming
   measurable `Ω₁ ⊆ Ω₂`, `1 ≤ n`, `0 < U`, `0 < B`, `bulkDiss Ω₁ B n u₁ ≤ bulkDiss Ω₁ B n u₂`,
   and integrability on `Ω₂`); and passive-ice converse (further assuming classical pointwise
   `DifferentiableAt` of `u₁, u₂` on `Ω₁`, a.e. zero strain rate on `Ω₂ \ Ω₁`, the Appendix B
   Euler–Lagrange test identity on `Ω₁`, and six integrability hypotheses). -/
theorem thm1_law1_sia_lift_and_monotonicity :
    -- Claim 1a: Pointwise free-surface, symmetry, τₑ², and exact 3D equilibrium
    (∀ (rho_i g : ℝ) (s : ℝ → ℝ → ℝ) (x : Vec3),
      (x 2 = s (x 0) (x 1) → siaCurvStress rho_i g s x = 0) ∧
      (siaCurvStress rho_i g s x).IsSymm ∧
      tauEffSq (dev (siaCurvStress rho_i g s x)) =
        (tauSIA rho_i g s x) ^ 2 + (1 / 3 : ℝ) * (deltaN rho_i g s x) ^ 2 ∧
      (DifferentiableAt ℝ (fun x' => s x' (x 1)) (x 0) →
       DifferentiableAt ℝ (fun y' => s (x 0) y') (x 1) →
       DifferentiableAt ℝ (fun x' => partialX2 s x' (x 1)) (x 0) →
       DifferentiableAt ℝ (fun y' => partialY2 s (x 0) y') (x 1) →
       divTensor3 (siaCurvStress rho_i g s) x = ![0, 0, rho_i * g])) ∧
    -- Claim 1b: No-slip n = 3 Cauchy–Schwarz P_dual bound (Eq. (22)) & parallel slab
    (∀ {Ω : Set Vec3}, MeasurableSet Ω → ∀ {A : Vec3 → ℝ}, (∀ x ∈ Ω, 0 ≤ A x) →
      ∀ (rho_i g : ℝ) (s : ℝ → ℝ → ℝ),
        IntegrableOn (fun x => 2 * A x * (tauSIA rho_i g s x) ^ 4) Ω volume →
        IntegrableOn (fun x => 2 * A x * ((2 / 3 : ℝ) * (tauSIA rho_i g s x) ^ 2 * (deltaN rho_i g s x) ^ 2)) Ω volume →
        IntegrableOn (fun x => 2 * A x * (deltaN rho_i g s x) ^ 4) Ω volume →
        0 < pSIA Ω A rho_i g s →
        pDualNoSlipN3 Ω A rho_i g s ≤
          pSIA Ω A rho_i g s * (1 + (1 / 3 : ℝ) * (etaCurv Ω A rho_i g s) ^ 2) ^ 2) ∧
    (∀ {rho_i g alpha : ℝ}, 0 ≤ alpha → ∀ {s : ℝ → ℝ → ℝ} {x : Vec3},
      (partialX2 s (x 0) (x 1)) ^ 2 + (partialY2 s (x 0) (x 1)) ^ 2 = alpha ^ 2 →
      laplacian2 s (x 0) (x 1) = 0 →
      deltaN rho_i g s x = alpha * tauSIA rho_i g s x ∧
      ((tauSIA rho_i g s x) ^ 2 + (1 / 3 : ℝ) * (deltaN rho_i g s x) ^ 2) ^ 2 =
        (tauSIA rho_i g s x) ^ 4 * (1 + (2 / 3 : ℝ) * alpha ^ 2 + (1 / 9 : ℝ) * alpha ^ 4)) ∧
    -- Claim 2: Exact 3D solenoidal kinematic shallow lifts (Eq. (23))
    (∀ (b uh vh : ℝ → ℝ → ℝ) (x : Vec3),
      divVec3 (shallowLift b uh vh) x = 0 ∧
      (x 2 = b (x 0) (x 1) →
        shallowLift b uh vh x 2 =
          uh (x 0) (x 1) * partialX2 b (x 0) (x 1) + vh (x 0) (x 1) * partialY2 b (x 0) (x 1))) ∧
    (∀ (b : ℝ → ℝ → ℝ) (uh vh : ℝ → ℝ → ℝ → ℝ) (x : Vec3),
      Continuous (fun z' =>
        deriv (fun x' => uh x' (x 1) z') (x 0) + deriv (fun y' => vh (x 0) y' z') (x 1)) →
      divVec3 (noSlipSIALift b uh vh) x = 0 ∧
      (x 2 = b (x 0) (x 1) → uh (x 0) (x 1) (x 2) = 0 → vh (x 0) (x 1) (x 2) = 0 →
        noSlipSIALift b uh vh x = fun _ => 0)) ∧
    -- Claim 3: Softening monotonicity & passive-ice forward + converse characterization
    (∀ {Ω : Set Vec3}, MeasurableSet Ω → ∀ {n m : ℝ}, 1 ≤ n → 0 < m →
      ∀ {B₁ B₂ C₁ C₂ : Vec3 → ℝ}, (∀ x ∈ Ω, B₁ x ≤ B₂ x) → (∀ x, C₁ x ≤ C₂ x) →
      ∀ {μb : Measure Vec3} {ut : (Vec3 → Vec3) → Vec3 → Vec3} {L : (Vec3 → Vec3) → ℝ}
        {u₁ u₂ : Vec3 → Vec3},
        bulkPhi Ω B₁ n u₁ + basalPsi μb C₁ m ut u₁ - L u₁ ≤
          bulkPhi Ω B₁ n u₂ + basalPsi μb C₁ m ut u₂ - L u₂ →
        bulkPhi Ω B₁ n u₁ + basalPsi μb C₁ m ut u₁ - L u₁ = -(L u₁ / (n + 1)) →
        bulkPhi Ω B₂ n u₂ + basalPsi μb C₂ m ut u₂ - L u₂ = -(L u₂ / (n + 1)) →
        IntegrableOn (fun x => (2 * B₁ x / glenP n) * (epsEff (strainRate3 u₂ x)) ^ (glenP n)) Ω volume →
        IntegrableOn (fun x => (2 * B₂ x / glenP n) * (epsEff (strainRate3 u₂ x)) ^ (glenP n)) Ω volume →
        Integrable (fun x => (C₁ x / (m + 1)) * (norm3 (ut u₂ x)) ^ (m + 1)) μb →
        Integrable (fun x => (C₂ x / (m + 1)) * (norm3 (ut u₂ x)) ^ (m + 1)) μb →
        L u₂ ≤ L u₁) ∧
    (∀ {Ω₁ Ω₂ : Set Vec3}, MeasurableSet Ω₁ → MeasurableSet Ω₂ → Ω₁ ⊆ Ω₂ →
      ∀ {n U : ℝ}, 1 ≤ n → 0 < U → ∀ {B : Vec3 → ℝ}, (∀ x ∈ Ω₂, 0 < B x) →
      ∀ {u₁ u₂ : Vec3 → Vec3},
        bulkDiss Ω₁ B n u₁ ≤ bulkDiss Ω₁ B n u₂ →
        IntegrableOn (fun x => 2 * B x * (epsEff (strainRate3 u₂ x)) ^ (glenP n)) Ω₂ volume →
        bulkDiss Ω₁ B n u₁ / U ≤ bulkDiss Ω₂ B n u₂ / U ∧
        (bulkDiss Ω₁ B n u₁ / U = bulkDiss Ω₂ B n u₂ / U →
          ∀ᵐ x ∂(volume.restrict (Ω₂ \ Ω₁)), epsEff (strainRate3 u₂ x) = 0)) ∧
    (∀ {Ω₁ Ω₂ : Set Vec3}, MeasurableSet Ω₁ → MeasurableSet Ω₂ → Ω₁ ⊆ Ω₂ →
      ∀ {n U : ℝ}, 1 ≤ n → ∀ {B : Vec3 → ℝ}, (∀ x ∈ Ω₂, 0 < B x) →
      ∀ {u₁ u₂ : Vec3 → Vec3},
        bulkDiss Ω₁ B n u₁ ≤ bulkDiss Ω₁ B n u₂ →
        (∀ x ∈ Ω₁, ∀ i j, DifferentiableAt ℝ (fun t => u₁ (Function.update x j t) i) (x j)) →
        (∀ x ∈ Ω₁, ∀ i j, DifferentiableAt ℝ (fun t => u₂ (Function.update x j t) i) (x j)) →
        (∀ᵐ x ∂(volume.restrict (Ω₂ \ Ω₁)), epsEff (strainRate3 u₂ x) = 0) →
        (∫ x in Ω₁, matInner (glenStress (B x) n (strainRate3 u₂ x))
          (strainRate3 (fun y i => u₁ y i - u₂ y i) x)) = 0 →
        IntegrableOn (fun x => (2 * B x / glenP n) * (epsEff (strainRate3 u₁ x)) ^ (glenP n)) Ω₁ volume →
        IntegrableOn (fun x => (2 * B x / glenP n) * (epsEff (strainRate3 u₂ x)) ^ (glenP n)) Ω₁ volume →
        IntegrableOn (fun x => (2 * (B x) ^ (-n) / glenPConj n) *
          (tauEff (glenStress (B x) n (strainRate3 u₂ x))) ^ (glenPConj n)) Ω₁ volume →
        IntegrableOn (fun x => matInner (glenStress (B x) n (strainRate3 u₂ x)) (strainRate3 u₁ x)) Ω₁ volume →
        IntegrableOn (fun x => matInner (glenStress (B x) n (strainRate3 u₂ x)) (strainRate3 u₂ x)) Ω₁ volume →
        IntegrableOn (fun x => 2 * B x * (epsEff (strainRate3 u₂ x)) ^ (glenP n)) Ω₂ volume →
        bulkDiss Ω₁ B n u₁ / U = bulkDiss Ω₂ B n u₂ / U) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro rho_i g s x
    exact ⟨law1_siaCurvStress_free_surface rho_i g s x,
      law1_siaCurvStress_isSymm rho_i g s x,
      law1_siaCurvStress_tauEffSq rho_i g s x,
      law1_siaCurvStress_equilibrium rho_i g s x⟩
  · intro Ω hΩ A hA rho_i g s h1 h2 h3 hpos
    exact (law1_noslip_n3_excess_bound hΩ hA rho_i g s h1 h2 h3 hpos).2
  · intro rho_i g alpha ha s x hgrad hlap
    exact law1_parallel_slab_exact ha hgrad hlap
  · exact law1_shallowLift_admissible
  · exact law1_noSlipSIALift_admissible
  · intro Ω hΩ n m hn hm B₁ B₂ C₁ C₂ hB hC μb ut L u₁ u₂ hmin h1 h2 h3 h4 h5 h6
    exact law1_softening_monotonicity hΩ hn hm hB hC hmin h1 h2 h3 h4 h5 h6
  · intro Ω₁ Ω₂ h1 h2 hsub n U hn hU B hB u₁ u₂ hmin hint
    exact law1_passive_ice_forward h1 h2 hsub hn hU hB hmin hint
  · intro Ω₁ Ω₂ h1 h2 hsub n U hn B hB u₁ u₂ hmin hd1 hd2 hpas hEL h3 h4 h5 h6 h7 h8
    exact law1_passive_ice_converse h1 h2 hsub hn hB hmin hd1 hd2 hpas hEL h3 h4 h5 h6 h7 h8

/-! ## Theorem 2 (Law 2): 3D Non-Newtonian p-Capacity and M-Pinning Fragmentation -/

/-- **Theorem 2 (`thm:law2`, partial: constants, five kernel-certified trial integrals, 1D
integrals, scalar `O(r/H)` division, and discrete Hölder fragmentation).**
Does not define `F_rise`, `F_rumple`, `F_tot`, 3D stress/streamfunction fields, or slab cutoff `Ψ_H`,
and does not formalize the variational drag bounds in Eqs. (25)–(26), (28)–(30), (32).
1. Exact `cMinus3D 3 > 7.1924` and `cMinus2D 3 > 8.7130` (Eq. (27)); four kernel-certified `n = 3`
   trial integral upper bounds (`< 15.997`, `< 18.220`, `< 40.68`, `< 27.436`); 1D radial integral
   `∫_{r_in}^{R_out} ρ^{-n} dρ` (`1 < n`, `0 < r_in < R_out`); 1D polynomial integrals `6/5`, `12`
   and `Tendsto ... atTop (𝓝 0)` for `0 < r_out`.
2. Exact `C3Minus 3 > 7.0102` and `C3Minus 1 = π` (Eq. (31)); kernel-certified 3D trial integral
   `< 18.230`; numeric bounds `6π · 4^{-1/3} ∈ (11.8744, 11.8746)` and
   `18.230 / (6π · 4^{-1/3}) < 1.5353`; and scalar `O(r/H)` ratio inequality for positive reals
   `n > 1, B, H, U, r_in, r_out, cm3`, `0 ≤ C3p`, and bare reals `Frumple, Frise` satisfying the
   two assumed scalar drag-bound hypotheses.
3. Discrete Hölder inequality on `Fin M` (`1 < n`, `0 ≤ r j`) and numeric ratios
   `27.436 / cMinus3D 3 < 3.815` and `27.436 / cMinus2D 3 < 3.149`. -/
theorem thm2_law2_p_capacity_and_fragmentation :
    -- Claim 1: Piercing ice-rise exact lower constants, kernel-certified upper bounds, and n = 1 Stokes paradox
    (cMinus3D 3 = (12 * Real.pi ^ 3) ^ ((1 : ℝ) / 3) ∧ (71924 : ℝ) / 10000 < cMinus3D 3 ∧
     cMinus2D 3 = ((64 : ℝ) / 3 * Real.pi ^ 3) ^ ((1 : ℝ) / 3) ∧ (87130 : ℝ) / 10000 < cMinus2D 3) ∧
    ((∫ u in Ioi (0 : ℝ), ∫ θ in (0 : ℝ)..(Real.pi / 2), riseOptIntegrandU (880 / 1000) u θ) < (15997 : ℝ) / 1000 ∧
     (∫ t in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(Real.pi / 2), riseElemIntegrandT t θ) < (18220 : ℝ) / 1000 ∧
     (∫ s in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(Real.pi / 2), riseHermiteIntegrandS 2 s θ) < (4068 : ℝ) / 100 ∧
     (∫ s in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(Real.pi / 2), riseHermiteIntegrandS 3 s θ) < (27436 : ℝ) / 1000) ∧
    (∀ {n r_in R_out : ℝ}, 1 < n → 0 < r_in → r_in < R_out →
      (∫ ρ in r_in..R_out, ρ ^ (-n)) = r_in ^ (1 - n) * (1 - (r_in / R_out) ^ (n - 1)) / (n - 1)) ∧
    (∀ {B H U r_out : ℝ}, 0 < r_out →
      (∫ s in (0 : ℝ)..1, (6 * s - 6 * s ^ 2) ^ 2) = 6 / 5 ∧
      (∫ s in (0 : ℝ)..1, (6 - 12 * s) ^ 2) = 12 ∧
      Tendsto (fun R_in : ℝ =>
        2 * Real.pi * B * H * U * (6 / (5 * Real.log (R_in / r_out)) +
          3 / (Real.log (R_in / r_out)) ^ 3)) atTop (𝓝 0)) ∧
    -- Claim 2: Submerged 3D basal rumple exact lower constant, kernel-certified upper bound, reflection X(1/3), O(r/H)
    (C3Minus 3 = ((100 : ℝ) / 9 * Real.pi ^ 3) ^ ((1 : ℝ) / 3) ∧ (70102 : ℝ) / 10000 < C3Minus 3 ∧
     C3Minus 1 = Real.pi ∧
     (∫ u in Ioi (0 : ℝ), ∫ θ in (0 : ℝ)..(Real.pi / 2), rumpleOptIntegrandU (1667 / 1000) u θ) < (18230 : ℝ) / 1000 ∧
     (118744 : ℝ) / 10000 < 6 * Real.pi * (4 : ℝ) ^ (-(1 / 3 : ℝ)) ∧
     6 * Real.pi * (4 : ℝ) ^ (-(1 / 3 : ℝ)) < (118746 : ℝ) / 10000 ∧
     (18230 : ℝ) / 1000 / (6 * Real.pi * (4 : ℝ) ^ (-(1 / 3 : ℝ))) < (15353 : ℝ) / 10000) ∧
    (∀ {n B H U r_in r_out C3p cm3 Frumple Frise : ℝ},
      1 < n → 0 < B → 0 < H → 0 < U → 0 < r_in → 0 < r_out → 0 ≤ C3p → 0 < cm3 →
      Frumple ≤ C3p * B * U ^ (1 / n) * r_out ^ ((2 * n - 1) / n) →
      cm3 * B * H * U ^ (1 / n) * r_in ^ ((n - 1) / n) ≤ Frise →
      Frumple / Frise ≤ (C3p / cm3) * (r_out / H) * (r_out / r_in) ^ ((n - 1) / n)) ∧
    -- Claim 3: M-pinning fragmentation Hölder ceiling (Eq. (32)) & certified λ = 3 relative ratios
    (∀ {M : ℕ} {n : ℝ}, 1 < n → ∀ r : Fin M → ℝ, (∀ j, 0 ≤ r j) →
      (∑ j : Fin M, (r j) ^ ((n - 1) / n)) ≤
        ((∑ j : Fin M, Real.pi * (r j) ^ 2) / Real.pi) ^ ((n - 1) / (2 * n)) *
          (M : ℝ) ^ ((n + 1) / (2 * n))) ∧
    ((27436 : ℝ) / 1000 / cMinus3D 3 < (3815 : ℝ) / 1000 ∧
     (27436 : ℝ) / 1000 / cMinus2D 3 < (3149 : ℝ) / 1000) := by
  refine ⟨⟨law2_cMinus3D_n3.1, law2_cMinus3D_n3.2, law2_cMinus2D_n3.1, law2_cMinus2D_n3.2⟩,
    ⟨NumCert.law2_rise_opt_lt, NumCert.law2_rise_elem_lt,
     NumCert.law2_rise_hermite2_lt, NumCert.law2_rise_hermite3_lt⟩,
    fun hn hr hR => law2_flamant_radial_integral hn hr hR,
    fun hr => law2_stokes_paradox_n1_upper hr,
    ⟨law2_C3Minus_n3_and_n1.1, law2_C3Minus_n3_and_n1.2.1, law2_C3Minus_n3_and_n1.2.2,
     NumCert.law2_rumple_opt_lt, law2_sphere_reflection_X13.1,
     law2_sphere_reflection_X13.2.1, law2_sphere_reflection_X13.2.2⟩,
    fun hn hB hH hU hri hro hC hcm hu hl => law2_rumple_over_rise_suppression hn hB hH hU hri hro hC hcm hu hl,
    fun hn r hr => law2_fragmentation_holder hn r hr,
    law2_fragmentation_ratios_lam3⟩

/-! ## Theorem 3 (Law 3): 3D Shelf Buttressing, Shear-Margin Collapse, and Cubic-Hermite Dual -/

/-- **Theorem 3 (`thm:law3`, partial: 1D Weertman integral, `divTensor3` shift invariance,
`D_1d / U_GL` algebra, `marginDamageCap` bounds, and `embaymentHermiteStress` & `K₃` integrals).**
Does not define `F_butt` or `F_drive` or formalize the variational buttressing balance/bounds of
Eqs. (33)–(37).
1. 1D hydrostatic Weertman integral (`0 < rho_i < rho_w`, `0 < H0`) and `divTensor3` `x`-component
   shift invariance for `sigmaEx` assuming pointwise `DifferentiableAt` of `σ_xx`.
2. Algebraic identity `D_1d / U_GL = 2 B_eff ((n + 2) U_GL / W)^{1/n}` (`1 ≤ n`, positive
   `W, H0, U_GL, J`), two-zone ratio `effectiveHarmonicB / (B0 L H0) = marginDamageCap` (`1 ≤ n`,
   positive `B0, L, H0, W`, `0 < eta_m < 1`, `0 ≤ D < 1`), and `n = 3, η_m = 5%` bounds
   `≤ 47.81%` (`D = 70%`) and `≤ 24.53%` (`D = 85%`).
3. Pointwise `divTensor3 = 0`, symmetry, and `x = 0, L` tractions for `embaymentHermiteStress`
   (`L ≠ 0`); plane-stress `tauEffSq`; exact polynomial integrals `embaymentK3` and
   `embaymentK3Lin`; strict ratio `< 1` (`0 < λ`) and limit `→ 1` as `λ → ∞`. -/
theorem thm3_law3_shelf_buttressing_and_margin_collapse :
    -- Claim 1: Weertman hydrostatic integral & ocean-excess horizontal balance
    (∀ {rho_i rho_w g H0 : ℝ}, 0 < rho_i → rho_i < rho_w → 0 < H0 →
      (∫ z in (-(rho_i / rho_w) * H0)..((1 - rho_i / rho_w) * H0),
        (rho_i * g * ((1 - rho_i / rho_w) * H0 - z) - pWater rho_w g z)) =
      (1 / 2 : ℝ) * rho_i * (g * (1 - rho_i / rho_w)) * H0 ^ 2) ∧
    (∀ (σ : Vec3 → Mat3) (rho_w g : ℝ) (x : Vec3),
      DifferentiableAt ℝ (fun t => σ (Function.update x 0 t) 0 0) (x 0) →
      divTensor3 (sigmaEx σ rho_w g) x 0 = divTensor3 σ x 0) ∧
    -- Claim 2: D_1d/U_GL algebra, two-zone damage ratio (Eqs. (35)–(36)), & certified 47.81% / 24.53% caps
    (∀ {n W H0 U_GL J : ℝ}, 1 ≤ n → 0 < W → 0 < H0 → 0 < U_GL → 0 < J →
      let C_EL := U_GL * W * H0 / (2 * H0 * J)
      let D_1d := 2 * ((1 / 2 : ℝ) ^ (1 / n)) * C_EL ^ (1 + 1 / n) * J
      let B_eff := (((n + 2) / (W / 2) ^ (n + 2)) * J) ^ (-(1 / n))
      D_1d / U_GL = 2 * B_eff * ((n + 2) * U_GL / W) ^ (1 / n)) ∧
    (∀ {n B0 L H0 W eta_m D : ℝ},
      1 ≤ n → 0 < B0 → 0 < L → 0 < H0 → 0 < W → 0 < eta_m → eta_m < 1 → 0 ≤ D → D < 1 →
      let y0 := (1 - eta_m) * (W / 2)
      let Btilde : ℝ → ℝ := fun y => if y ≤ y0 then B0 * L * H0 else (1 - D) * B0 * L * H0
      effectiveHarmonicB n W Btilde / (B0 * L * H0) = marginDamageCap n eta_m D) ∧
    (marginDamageCap 3 (5 / 100 : ℝ) (70 / 100 : ℝ) ≤ (4781 : ℝ) / 10000 ∧
     marginDamageCap 3 (5 / 100 : ℝ) (85 / 100 : ℝ) ≤ (2453 : ℝ) / 10000) ∧
    -- Claim 3: 3D cubic-Hermite dual stress, K₃(λ) (Eq. (37)), K_{3,lin}(λ), & short-embayment limit
    (∀ {sigBar L W : ℝ}, L ≠ 0 → ∀ x : Vec3,
      divTensor3 (embaymentHermiteStress sigBar L W) x = ![0, 0, 0] ∧
      (embaymentHermiteStress sigBar L W x).IsSymm ∧
      (x 0 = 0 → embaymentHermiteStress sigBar L W x 0 0 = -sigBar ∧
        embaymentHermiteStress sigBar L W x 0 1 = 0) ∧
      (x 0 = L → embaymentHermiteStress sigBar L W x 0 0 = 0 ∧
        embaymentHermiteStress sigBar L W x 0 1 = 0)) ∧
    (∀ sxx sxy syy : ℝ,
      tauEffSq (dev (Matrix.of ![![sxx, sxy, 0], ![sxy, syy, 0], ![0, 0, 0]])) =
        (1 / 3 : ℝ) * (sxx ^ 2 - sxx * syy + syy ^ 2) + sxy ^ 2) ∧
    (∀ lam : ℝ,
      (∫ u in (0 : ℝ)..1, ∫ v in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
        let g := 1 - 3 * u ^ 2 + 2 * u ^ 3
        let gp := -6 * u + 6 * u ^ 2
        let gpp := -6 + 12 * u
        let sxx := -g
        let sxy := gp * lam * v
        let syy := -(1 / 2 : ℝ) * gpp * lam ^ 2 * (v ^ 2 - 1 / 12)
        ((1 / 3 : ℝ) * (sxx ^ 2 - sxx * syy + syy ^ 2) + sxy ^ 2) ^ 2) = embaymentK3 lam ∧
      (∫ u in (0 : ℝ)..1, ∫ v in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
        ((1 / 3 : ℝ) * (1 - u) ^ 2 + (lam * v) ^ 2) ^ 2) = embaymentK3Lin lam) ∧
    ((∀ lam : ℝ, 0 < lam → ((lam ^ 4 / 80) / embaymentK3Lin lam) ^ ((1 : ℝ) / 3) < 1) ∧
     Tendsto (fun lam : ℝ => ((lam ^ 4 / 80) / embaymentK3Lin lam) ^ ((1 : ℝ) / 3)) atTop (𝓝 1)) := by
  refine ⟨fun {_ _ g _} h1 h2 h3 => by
      have h := law3_weertman_vertical_integral (g := g) h1 (lt_trans h1 h2) (le_of_lt h2) (le_of_lt h3)
      dsimp only at h; rw [h]; ring,
    law3_ocean_excess_balance,
    fun hn hW hH hU hJ => law3_harmonic_ceiling_algebra hn hW hH hU hJ,
    fun hn hB hL hH hW he0 he1 hD0 hD1 => law3_two_zone_damage_ratio hn hB hL hH hW he0 he1 hD0 hD1,
    ⟨law3_damage_cap_70, law3_damage_cap_85⟩,
    fun hL x => law3_embaymentHermiteStress_admissible hL x,
    plane_stress_tauEffSq,
    fun lam => ⟨law3_embaymentK3_integral lam, law3_embaymentK3Lin_integral lam⟩,
    law3_linear_ratio_lt_one_and_limit⟩

/-! ## Theorem 4 (Law 4): Subglacial Conduit Closure, Cross-Shear Laws, and Excess Compliance -/

/-- **Theorem 4 (`thm:law4`, partial: 1D annulus integral & Nye limit, `n = 1` ellipse algebra,
coaxial/scalar integrals, `N > 0` weak antiplane inequality, and dipole algebra/limits).**
Omits Eq. (38) arbitrary-shape enclosure/bed reflection, PDE/ODE derivations of Eqs. (39)–(40),
large-`N` asymptotic, `N = 0` / `n = 1` equality / strictness in Eq. (41), and `W_ex` variational
bounds in Eq. (42).
1. 1D annulus radial integral (`1 ≤ n`, `0 < r < R`, `0 ≤ c`), `R → ∞` Nye limit (`1 ≤ n`, `0 < r`),
   and algebraic inequalities `2πabN/B < π(a²+b²)N/B < 2πa²N/B` (`0 < b < a`, `0 < N`, `0 < B`).
2. 3D coaxial kinematics (`r ≠ 0`), `coaxialClosureIntegral 3 sR = sR · hypergeom2F1_13_12_32 (-sR²)`
   for `0 ≤ sR` (where `hypergeom2F1_13_12_32` is defined via its Euler Beta-integral form),
   scalar integral `scalarCrossShearN`, and small-argument limits `→ 1` plus algebraic `27 (τ_bg/N)²`
   identity (`tauBg ≠ 0`, `N ≠ 0`).
3. Weak antiplane inequality `Sdot_zero ≤ Sdot_coupled` on measurable `Ω`, `1 ≤ n`, `0 < A`, `0 < N`
   (omitting `N = 0`), `0 ≤ tauIn` on `Ω`, given explicit Appendix E 2.5D orthogonal block energy
   identity, zero-shear dual-bound inequality, and two integrability hypotheses; plus dipole
   boundary/Fourier identities (`R, Rout, r, 1 - R²/Rout² ≠ 0`), `n = 3` radial integral limit
   `(22π/3) R² τ_bg⁴` (`0 < R`), primal-lower algebraic identity, and `n = 1` limit `2π R² A τ_bg²`. -/
theorem thm4_law4_subglacial_conduit_closure :
    -- Claim 1: Annulus radial integral, Nye limit, and n = 1 ellipse comparison
    (∀ {n B c r R : ℝ}, 1 ≤ n → 0 < r → r < R → 0 ≤ c →
      (∫ ρ in r..R, 2 * B * (c / ρ ^ 2) ^ (1 / n) / ρ) =
        n * B * (c / r ^ 2) ^ (1 / n) * (1 - (r / R) ^ (2 / n))) ∧
    (∀ {n A r N : ℝ}, 1 ≤ n → 0 < r →
      Tendsto (fun R : ℝ => annulusClosureRate n A r R N) atTop (𝓝 (nyeClosureRate n A r N))) ∧
    (∀ {a b N B : ℝ}, 0 < b → b < a → 0 < N → 0 < B →
      2 * Real.pi * a * b * N / B < Real.pi * (a ^ 2 + b ^ 2) * N / B ∧
      Real.pi * (a ^ 2 + b ^ 2) * N / B < 2 * Real.pi * a ^ 2 * N / B) ∧
    -- Claim 2: 3D coaxial kinematics + Beta-integral ₂F₁ (Eq. (39)), scalar cross-shear (Eq. (40)), and shared 27(τ_bg/N)²
    (∀ {c eps0 r : ℝ}, r ≠ 0 →
      let ur : ℝ → ℝ := fun r' => -c / r' - (1 / 2 : ℝ) * eps0 * r'
      let Drr := c / r ^ 2 - (1 / 2 : ℝ) * eps0
      HasDerivAt ur Drr r ∧ (Drr + ur r / r + eps0 = 0) ∧
      ((1 / 2 : ℝ) * (Drr ^ 2 + (ur r / r) ^ 2 + eps0 ^ 2) = (c / r ^ 2) ^ 2 + (3 / 4 : ℝ) * eps0 ^ 2)) ∧
    (∀ {sR : ℝ}, 0 ≤ sR → coaxialClosureIntegral 3 sR = sR * hypergeom2F1_13_12_32 (-(sR ^ 2))) ∧
    (∀ uR : ℝ, (∫ u in (0 : ℝ)..uR, (1 + 3 * u ^ 2) / (1 + u ^ 2)) = scalarCrossShearN uR) ∧
    (Tendsto (fun sR : ℝ => coaxialClosureIntegral 3 sR / sR) (𝓝[>] 0) (𝓝 1) ∧
     Tendsto (fun uR : ℝ => scalarCrossShearN uR / uR) (𝓝[>] 0) (𝓝 1) ∧
     (∀ A tauBg N : ℝ, tauBg ≠ 0 → N ≠ 0 →
       A * tauBg ^ 2 * N = 27 * (tauBg / N) ^ 2 * (A * (N / 3) ^ 3))) ∧
    -- Claim 3: Universal 2.5D antiplane inequality (Eq. (41)) & finite-annulus dipole excess (Eq. (42))
    (∀ {Ω : Set Vec3}, MeasurableSet Ω → ∀ {n A N : ℝ}, 1 ≤ n → 0 < A → 0 < N →
      ∀ {tauIn tauAnti : Vec3 → ℝ}, (∀ x ∈ Ω, 0 ≤ tauIn x) →
      ∀ {Sdot_coupled Sdot_zero : ℝ},
        N * Sdot_coupled = ∫ x in Ω, 2 * A * ((tauIn x) ^ 2 + (tauAnti x) ^ 2) ^ ((n - 1) / 2) * (tauIn x) ^ 2 →
        N * Sdot_zero ≤ ∫ x in Ω, 2 * A * (tauIn x) ^ (n + 1) →
        IntegrableOn (fun x => 2 * A * ((tauIn x) ^ 2 + (tauAnti x) ^ 2) ^ ((n - 1) / 2) * (tauIn x) ^ 2) Ω volume →
        IntegrableOn (fun x => 2 * A * (tauIn x) ^ (n + 1)) Ω volume →
        Sdot_zero ≤ Sdot_coupled) ∧
    (∀ {tauBg R Rout r θ : ℝ}, R ≠ 0 → Rout ≠ 0 → r ≠ 0 → 1 - R ^ 2 / Rout ^ 2 ≠ 0 →
      dipoleTauRZ tauBg R Rout R θ = 0 ∧
      dipoleTauRZ tauBg R Rout Rout θ = tauBg * Real.cos θ ∧
      (dipoleTauRZ tauBg R Rout r θ) ^ 2 + (dipoleTauThetaZ tauBg R Rout r θ) ^ 2 =
        (tauBg / (1 - R ^ 2 / Rout ^ 2)) ^ 2 * ((1 + R ^ 4 / r ^ 4) - 2 * (R ^ 2 / r ^ 2) * Real.cos (2 * θ))) ∧
    (∀ {tauBg R : ℝ}, 0 < R →
      Tendsto (fun Rout : ℝ =>
        (∫ r in R..Rout,
          (tauBg / (1 - R ^ 2 / Rout ^ 2)) ^ 4 * (1 + 4 * R ^ 4 / r ^ 4 + R ^ 8 / r ^ 8) *
            (2 * Real.pi * r)) - Real.pi * Rout ^ 2 * tauBg ^ 4)
        atTop (𝓝 ((22 / 3 : ℝ) * Real.pi * R ^ 2 * tauBg ^ 4))) ∧
    (∀ A R Rout tauBg : ℝ,
      2 * A * Real.pi * Rout ^ 2 * tauBg ^ 4 -
        (3 / 2 : ℝ) * A * Real.pi * (Rout ^ 2 - R ^ 2) * tauBg ^ 4 -
        (1 / 2 : ℝ) * A * Real.pi * Rout ^ 2 * tauBg ^ 4 =
      (3 / 2 : ℝ) * Real.pi * R ^ 2 * A * tauBg ^ 4) ∧
    (∀ A R tauBg : ℝ,
      Tendsto (fun Rout : ℝ => 2 * Real.pi * R ^ 2 * A * tauBg ^ 2 / (1 - R ^ 2 / Rout ^ 2))
        atTop (𝓝 (2 * Real.pi * R ^ 2 * A * tauBg ^ 2))) := by
  refine ⟨fun hn hr hrR hc => law4_annulus_radial_integral hn hr hrR hc,
    fun hn hr => law4_annulus_tendsto_nye hn hr,
    fun hb hab hN hB => law4_newtonian_ellipse_comparison hb hab hN hB,
    fun hr => law4_coaxial_kinematics hr,
    fun hsR => law4_coaxial_eq_hypergeom hsR,
    law4_scalar_cross_shear_integral,
    law4_cross_shear_asymptotics,
    by intro _ hΩ _ _ _ hn hA hN _ _ hti _ _ he hd hc h0; exact law4_universal_antiplane_acceleration hΩ hn hA hN hti he hd hc h0,
    fun hR hRout hr hden => law4_dipole_admissible_and_fourier hR hRout hr hden,
    fun hR => law4_dipole_n3_excess_limit hR,
    law4_dipole_primal_lower_algebra,
    fun _ _ _ => law4_dipole_n1_calibration⟩

/-! ## Theorem 5 (Law 5): 3D Rough-Bed Sliding, 3.1% Sinusoidal Bracket, Bypass, and Cavitation -/

/-- **Theorem 5 (`thm:law5`, partial: abstract Jensen, Airy/trial integrals & numeric bracket,
single-mode `|cos φ|` factor, weighted-average bound & `U_c`).**
Does not define `τ̄_b^{att}`, `τ̄_b^{cav}`, or `K_n[b]`, does not prove SOS strict convexity of
`airyDualPolyI`, and does not formalize the 3D sliding/cavitation drag bounds of Eqs. (43)–(47).
1. Abstract concave Jensen inequality for `t ↦ t^{(n+1)/(2n)}` on a probability space (`1 ≤ n`,
   a.e. `0 ≤ f`, integrability of `f` and `f^{(n+1)/(2n)}`).
2. Exact rational `n = 3` Airy dual integral `airyDualPolyI α` (`0 < α`), derivative formula for
   `airyDualPolyI`, certified lower bounds `1.1389 < 1.138988 < I_dual(0.814)^{-1/3}`,
   kernel-certified trial integral `< 1.1741` (numeric gap `< 3.091%`), elementary constants
   `1.1006 < cNKMinus 3 = (4/3)^{1/3}`, kernel-certified `cNKPlusElem 3 < 1.2170`, and `n = 1`
   values `cNKMinus 1 = cNKPlusElem 1 = 1/2`.
3. Single-mode algebraic `|cos φ|^{1+1/n}` identity (`1 ≤ n`, `0 < a`, `0 < k0`, `0 < z`) and
   `|cos(π/4)|^{4/3} = 2^{-2/3} < 0.6300`, `|cos(π/4)|² = 1/2`.
4. Weighted-average bound `∫ pEff * bx ≤ N * M_slope` (assuming `0 ≤ pEff`, `bx ≤ M_slope`,
   `∫ pEff = N`, and integrability of `pEff * bx` and `pEff`) and scalar algebra for
   `cavitationCrossoverU` (`1 ≤ n`, positive `N, M_slope, Kn, B`, and `U_c = 0` at `N = 0`). -/
theorem thm5_law5_rough_bed_sliding_and_cavitation :
    -- Claim 1: Abstract concave Jensen inequality (Eq. (43))
    (∀ {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
      {n : ℝ}, 1 ≤ n → ∀ {f : α → ℝ},
      (∀ᵐ x ∂μ, 0 ≤ f x) → Integrable f μ →
      Integrable (fun x => (f x) ^ ((n + 1) / (2 * n))) μ →
      (∫ x, (f x) ^ ((n + 1) / (2 * n)) ∂μ) ≤ (∫ x, f x ∂μ) ^ ((n + 1) / (2 * n))) ∧
    -- Claim 2: Exact rational Airy dual, derivative, 3.1% numeric bracket (Eq. (46)), elementary & n = 1
    (∀ {alpha : ℝ}, 0 < alpha →
      let F : ℝ → ℝ := fun u =>
        let Ad := ((1 - alpha ^ 2) + (1 + alpha ^ 2) * u) * Real.exp (-u)
        let Bd := -2 * alpha * u * Real.exp (-u)
        (3 * Ad ^ 4 + 2 * Ad ^ 2 * Bd ^ 2 + 3 * Bd ^ 4) / 8
      (2 / alpha) * (∫ u in Ioi (0 : ℝ), F u) = airyDualPolyI alpha) ∧
    ((∀ alpha : ℝ, 0 < alpha →
        HasDerivAt airyDualPolyI
          ((315 * alpha ^ 8 - 1100 * alpha ^ 6 + 1842 * alpha ^ 4 - 364 * alpha ^ 2 - 309) /
            (512 * alpha ^ 2)) alpha) ∧
     (1138988 : ℝ) / 1000000 < (airyDualPolyI (814 / 1000)) ^ (-(1 / 3 : ℝ)) ∧
     (11389 : ℝ) / 10000 < (airyDualPolyI (814 / 1000)) ^ (-(1 / 3 : ℝ)) ∧
     (∫ u in Ioi (0 : ℝ), ∫ θ in (0 : ℝ)..(Real.pi / 2),
       slidingOptIntegrandU (1251 / 1000) (1163 / 1000) u θ) < (11741 : ℝ) / 10000 ∧
     cNKMinus 3 = ((4 : ℝ) / 3) ^ ((1 : ℝ) / 3) ∧
     (11006 : ℝ) / 10000 < cNKMinus 3 ∧
     cNKPlusElem 3 < (12170 : ℝ) / 10000 ∧
     cNKMinus 1 = 1 / 2 ∧ cNKPlusElem 1 = 1 / 2 ∧
     (11741 : ℝ) / 10000 / ((11389 : ℝ) / 10000) - 1 < (3091 : ℝ) / 100000) ∧
    -- Claim 3: 3D transverse-bypass scaling & 2^(-2/3) < 0.6300
    (∀ {n a k0 phi : ℝ}, 1 ≤ n → 0 < a → 0 < k0 →
      (∀ z : ℝ, 0 < z →
        (2 * z ^ 2 * (4 * (k0 * Real.cos phi) ^ 2 * k0 ^ 4 * (a / (2 * Real.sqrt 2)) ^ 2 *
          Real.exp (-2 * k0 * z))) ^ ((n + 1) / (2 * n)) =
        |Real.cos phi| ^ (1 + 1 / n) *
          (2 * z ^ 2 * (2 * k0 ^ 2 * k0 ^ 4 * (a / 2) ^ 2 *
            Real.exp (-2 * k0 * z))) ^ ((n + 1) / (2 * n))) ∧
      |Real.cos (Real.pi / 4)| ^ ((4 : ℝ) / 3) = (2 : ℝ) ^ (-(2 / 3 : ℝ)) ∧
      (2 : ℝ) ^ (-(2 / 3 : ℝ)) < (6300 : ℝ) / 10000 ∧
      |Real.cos (Real.pi / 4)| ^ (1 + 1 / (1 : ℝ)) = 1 / 2) ∧
    -- Claim 4: Weighted-average integral bound (Eq. (47)) & cavitation crossover U_c (Eq. (48))
    (∀ {α : Type*} [MeasurableSpace α] {μ : Measure α}
      {pEff bx : α → ℝ} {N M_slope n Kn B : ℝ},
      (∀ x, 0 ≤ pEff x) → (∀ x, bx x ≤ M_slope) → (∫ x, pEff x ∂μ = N) →
      Integrable (fun x => pEff x * bx x) μ → Integrable pEff μ →
      (∫ x, pEff x * bx x ∂μ) ≤ N * M_slope ∧
      (1 ≤ n → 0 < N → 0 < M_slope → 0 < Kn → 0 < B →
        0 < cavitationCrossoverU n N M_slope Kn B ∧
        Kn * B * (cavitationCrossoverU n N M_slope Kn B) ^ (1 / n) = N * M_slope) ∧
      (1 ≤ n → cavitationCrossoverU n 0 M_slope Kn B = 0)) := by
  refine ⟨by intro _ _ _ _ _ hn _ hnn hi hip; exact law5_slice_jensen hn hnn hi hip,
    fun ha => law5_airy_dual_poly_exact ha,
    ⟨law5_airy_dual_convex_and_bound.1, law5_airy_dual_convex_and_bound.2.2.1,
     law5_airy_dual_convex_and_bound.2.2.2, NumCert.law5_sliding_opt_lt,
     law5_elem_and_n1_constants.1, law5_elem_and_n1_constants.2.1,
     NumCert.law5_cNKPlusElem_n3_lt, law5_elem_and_n1_constants.2.2.1,
     law5_elem_and_n1_constants.2.2.2.1, law5_elem_and_n1_constants.2.2.2.2⟩,
    fun hn ha hk => law5_transverse_bypass_scaling hn ha hk,
    fun hp hb hN h1 h2 => law5_iken_schoof_cap_and_crossover hp hb hN h1 h2⟩

end GlenStokesIceLaw
