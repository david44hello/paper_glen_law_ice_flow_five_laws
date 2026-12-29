-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

/-!
# Core definitions for 3D Glen's-law p-Stokes variational laws

This file defines the mathematical objects, selected physical functionals, constants,
integrands, explicit stress/velocity expressions, and typed `Prop` hypotheses used in the
partial formalization of:
*Five 3D Ice-Flow Laws Proven: Small Bumps Hold Back Thick Shelves Far Less Than Full-Depth
Pinning Predicts* (version 1).

All definitions are built directly on Mathlib's `ℝ`, `Fin 3 → ℝ`, `Matrix (Fin 3) (Fin 3) ℝ`,
`fderiv`, `deriv`, `MeasureTheory.integral`, `intervalIntegral`, `Real.rpow`, `Real.sqrt`,
`Real.Gamma`, `Real.arctan`, `Real.sin`, `Real.cos`, and `Real.exp`.
Explicit typed `Prop` hypotheses encode the full strong-duality conclusion of Proposition 1
Claim 1 / Appendix A (`StrongDualityInput`, packaging this paper's application of standard
PDE existence and duality results) and the 3D PDE/virtual-work bridge steps not formalized in
Mathlib, with zero custom axioms.
-/

open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace GlenStokesIceLaw

/-! ## 1. 3D Vectors, Symmetric Tensors, Glen's Flow Law, and 3D Calculus -/

/-- Three-dimensional Euclidean position or velocity vector `x = (x₀, x₁, x₂) = (x, y, z)`. -/
abbrev Vec3 := Fin 3 → ℝ

/-- Three-by-three real tensor (velocity gradient, strain-rate, or Cauchy stress). -/
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

/-- Two-dimensional horizontal planform point `(x, y)`. -/
abbrev Vec2 := ℝ × ℝ

/-- Euclidean dot product on `Vec3`. -/
def dot3 (u v : Vec3) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Squared Euclidean norm on `Vec3`. -/
def normSq3 (u : Vec3) : ℝ :=
  dot3 u u

/-- Euclidean norm on `Vec3`. -/
noncomputable def norm3 (u : Vec3) : ℝ :=
  Real.sqrt (normSq3 u)

/-- Standard unit basis vectors in `ℝ³`. -/
def eX : Vec3 := ![1, 0, 0]
def eY : Vec3 := ![0, 1, 0]
def eZ : Vec3 := ![0, 0, 1]

/-- Frobenius double contraction `A : B = ∑ᵢⱼ Aᵢⱼ Bᵢⱼ`. -/
def matInner (A B : Mat3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, A i j * B i j

/-- Symmetric part `sym(J) = ½ (J + Jᵀ)` of a `3 × 3` matrix. -/
noncomputable def symGrad (J : Mat3) : Mat3 :=
  (1 / 2 : ℝ) • (J + J.transpose)

/-- Deviatoric (trace-free) part `dev(A) = A - (tr(A) / 3) I` of a `3 × 3` tensor. -/
noncomputable def dev (A : Mat3) : Mat3 :=
  A - ((A.trace / 3 : ℝ) • (1 : Mat3))

/-- Second invariant squared of strain rate: `ε̇ₑ(D)² = ½ D : D`. -/
noncomputable def epsEffSq (D : Mat3) : ℝ :=
  (1 / 2 : ℝ) * matInner D D

/-- Effective strain rate `ε̇ₑ(D) = √(½ D : D)`. -/
noncomputable def epsEff (D : Mat3) : ℝ :=
  Real.sqrt (epsEffSq D)

/-- Second invariant squared of deviatoric stress: `τₑ(τ)² = ½ τ : τ`. -/
noncomputable def tauEffSq (τ : Mat3) : ℝ :=
  (1 / 2 : ℝ) * matInner τ τ

/-- Effective deviatoric stress `τₑ(τ) = √(½ τ : τ)`. -/
noncomputable def tauEff (τ : Mat3) : ℝ :=
  Real.sqrt (tauEffSq τ)

/-- Glen's-law primal exponent `p = 1 + 1 / n`. -/
noncomputable def glenP (n : ℝ) : ℝ :=
  1 + 1 / n

/-- Glen's-law dual conjugate exponent `p' = n + 1`. -/
def glenPConj (n : ℝ) : ℝ :=
  n + 1

/-- Glen's constitutive stress map `τ = B ε̇ₑ(D)^(1/n - 1) D` (continuously `0` at `D = 0`). -/
noncomputable def glenStress (B n : ℝ) (D : Mat3) : Mat3 :=
  if epsEff D = 0 then 0 else (B * (epsEff D) ^ (1 / n - 1)) • D

/-- Inverse Glen constitutive strain-rate map `D = A τₑ(τ)^(n - 1) τ` (`0` at `τ = 0`). -/
noncomputable def glenStrainRate (A n : ℝ) (τ : Mat3) : Mat3 :=
  if tauEff τ = 0 then 0 else (A * (tauEff τ) ^ (n - 1)) • τ

/-- Partial derivative `∂f / ∂xⱼ` of a scalar field `f : Vec3 → ℝ` along coordinate `j : Fin 3`. -/
noncomputable def partial3 (f : Vec3 → ℝ) (j : Fin 3) (x : Vec3) : ℝ :=
  deriv (fun t : ℝ => f (Function.update x j t)) (x j)

/-- Jacobian matrix `(∇u)ᵢⱼ = ∂uᵢ / ∂xⱼ` of a 3D velocity field. -/
noncomputable def jac3 (u : Vec3 → Vec3) (x : Vec3) : Mat3 :=
  Matrix.of fun i j => partial3 (fun y => u y i) j x

/-- Symmetric strain-rate tensor `Du = ½(∇u + (∇u)ᵀ)` of a 3D velocity field. -/
noncomputable def strainRate3 (u : Vec3 → Vec3) (x : Vec3) : Mat3 :=
  symGrad (jac3 u x)

/-- Divergence `∇ · u = ∑ᵢ ∂uᵢ / ∂xᵢ` of a 3D vector field. -/
noncomputable def divVec3 (u : Vec3 → Vec3) (x : Vec3) : ℝ :=
  ∑ i : Fin 3, partial3 (fun y => u y i) i x

/-- Row-wise tensor divergence `(∇ · σ)ᵢ = ∑ⱼ ∂σᵢⱼ / ∂xⱼ` of a 3D stress tensor field. -/
noncomputable def divTensor3 (σ : Vec3 → Mat3) (x : Vec3) : Vec3 :=
  fun i => ∑ j : Fin 3, partial3 (fun y => σ y i j) j x

/-- Horizontal partial derivatives of a 2D planform function `f : ℝ → ℝ → ℝ`. -/
noncomputable def partialX2 (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun x' => f x' y) x

noncomputable def partialY2 (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun y' => f x y') y

noncomputable def laplacian2 (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun x' => partialX2 f x' y) x + deriv (fun y' => partialY2 f x y') y

/-! ## 2. Proposition 1: 3D Convex Primal–Dual Variational Framework -/

/-- Bulk primal Glen dissipation potential `Φ(u) = ∫_Ω (2 B(x) / p) ε̇ₑ(Du)ᵖ dx`. -/
noncomputable def bulkPhi (Ω : Set Vec3) (B : Vec3 → ℝ) (n : ℝ) (u : Vec3 → Vec3) : ℝ :=
  ∫ x in Ω, (2 * B x / glenP n) * (epsEff (strainRate3 u x)) ^ (glenP n)

/-- Total bulk viscous dissipation `D(u) = p Φ(u) = ∫_Ω 2 B(x) ε̇ₑ(Du)ᵖ dx`. -/
noncomputable def bulkDiss (Ω : Set Vec3) (B : Vec3 → ℝ) (n : ℝ) (u : Vec3 → Vec3) : ℝ :=
  ∫ x in Ω, 2 * B x * (epsEff (strainRate3 u x)) ^ (glenP n)

/-- Bulk dual complementary stress potential `Φ*(dev σ) = ∫_Ω (2 A(x) / p') τₑ(dev σ)^p' dx`. -/
noncomputable def bulkPhiStar (Ω : Set Vec3) (A : Vec3 → ℝ) (n : ℝ) (σ : Vec3 → Mat3) : ℝ :=
  ∫ x in Ω, (2 * A x / glenPConj n) * (tauEff (dev (σ x))) ^ (glenPConj n)

/-- Basal sliding primal potential `Ψ_b(u) = ∫_{Γ_b} (C(x)/(m+1)) |u_t|^(m+1) dS`. -/
noncomputable def basalPsi (μb : Measure Vec3) (C : Vec3 → ℝ) (m : ℝ)
    (ut : (Vec3 → Vec3) → Vec3 → Vec3) (u : Vec3 → Vec3) : ℝ :=
  ∫ x, (C x / (m + 1)) * (norm3 (ut u x)) ^ (m + 1) ∂μb

/-- Basal sliding dual potential `Ψ_b*(τ_b) = ∫_{Γ_b} (m/(m+1)) C(x)^(-1/m) |τ_b|^(1+1/m) dS`. -/
noncomputable def basalPsiStar (μb : Measure Vec3) (C : Vec3 → ℝ) (m : ℝ)
    (τb : Vec3 → Vec3) : ℝ :=
  ∫ x, (m / (m + 1)) * (C x) ^ (-(1 / m)) * (norm3 (τb x)) ^ (1 + 1 / m) ∂μb

/-- A concrete 3D Glen–Stokes variational problem on a domain `Ω ⊆ ℝ³` with heterogeneous
stiffness `B`, fluidity `A = B^(-n)`, basal measure `μb`, tangential projection `ut`,
homogeneous test space `V₀`, Dirichlet extension `uD_hat`, and external linear work functional `L`.
All integrability and regularity conditions required for Bochner integration are carried explicitly. -/
structure GlenStokesProblem where
  Ω : Set Vec3
  hΩ_meas : MeasurableSet Ω
  n : ℝ
  hn : 1 ≤ n
  B : Vec3 → ℝ
  A : Vec3 → ℝ
  hB_pos : ∀ x ∈ Ω, 0 < B x
  hA_eq : ∀ x ∈ Ω, A x = (B x) ^ (-n)
  μb : Measure Vec3
  C : Vec3 → ℝ
  m : ℝ
  hm_pos : 0 < m
  hC_nonneg : ∀ x, 0 ≤ C x
  ut : (Vec3 → Vec3) → Vec3 → Vec3
  hut_linear : ∀ (a : ℝ) (u v : Vec3 → Vec3) (x : Vec3) (i : Fin 3),
    ut (fun y k => a * u y k + v y k) x i = a * ut u x i + ut v x i
  V₀ : Set (Vec3 → Vec3)
  hV₀_zero : (fun _ _ => (0 : ℝ)) ∈ V₀
  hV₀_add : ∀ u ∈ V₀, ∀ v ∈ V₀, (fun x i => u x i + v x i) ∈ V₀
  hV₀_smul : ∀ (c : ℝ), ∀ u ∈ V₀, (fun x i => c * u x i) ∈ V₀
  hV₀_div : ∀ u ∈ V₀, ∀ x ∈ Ω, divVec3 u x = 0
  hV₀_diff : ∀ u ∈ V₀, ∀ x ∈ Ω, ∀ i j : Fin 3,
    DifferentiableAt ℝ (fun t : ℝ => u (Function.update x j t) i) (x j)
  uD_hat : Vec3 → Vec3
  huD_div : ∀ x ∈ Ω, divVec3 uD_hat x = 0
  huD_diff : ∀ x ∈ Ω, ∀ i j : Fin 3,
    DifferentiableAt ℝ (fun t : ℝ => uD_hat (Function.update x j t) i) (x j)
  L : (Vec3 → Vec3) → ℝ
  hL_linear : ∀ (a : ℝ) (u v : Vec3 → Vec3),
    L (fun x i => a * u x i + v x i) = a * L u + L v

/-- Affine feasible velocity set `V = uD_hat + V₀`. -/
def GlenStokesProblem.V (P : GlenStokesProblem) : Set (Vec3 → Vec3) :=
  {u | (fun x i => u x i - P.uD_hat x i) ∈ P.V₀}

/-- Primal energy functional `J(u) = Φ(u) + Ψ_b(u) - L(u)`. -/
noncomputable def GlenStokesProblem.J (P : GlenStokesProblem) (u : Vec3 → Vec3) : ℝ :=
  bulkPhi P.Ω P.B P.n u + basalPsi P.μb P.C P.m P.ut u - P.L u

/-- Global virtual-work static admissibility `(σ, τ_b) ∈ Σ_adm` (Eq. (9)). -/
def GlenStokesProblem.IsStaticallyAdmissible (P : GlenStokesProblem)
    (σ : Vec3 → Mat3) (τb : Vec3 → Vec3) : Prop :=
  (∀ x ∈ P.Ω, (σ x).IsSymm) ∧
  (∀ x, P.C x = 0 → τb x = fun _ => 0) ∧
  (∀ v ∈ P.V₀,
    IntegrableOn (fun x => matInner (σ x) (strainRate3 v x)) P.Ω volume ∧
    Integrable (fun x => dot3 (τb x) (P.ut v x)) P.μb ∧
    (∫ x in P.Ω, matInner (σ x) (strainRate3 v x)) =
      P.L v + ∫ x, dot3 (τb x) (P.ut v x) ∂P.μb)

/-- Extension-independent boundary-work functional `B(σ, τ_b; uD_hat)` (Eq. (10)). -/
noncomputable def GlenStokesProblem.Bfunc (P : GlenStokesProblem)
    (σ : Vec3 → Mat3) (τb : Vec3 → Vec3) (uhat : Vec3 → Vec3) : ℝ :=
  (∫ x in P.Ω, matInner (σ x) (strainRate3 uhat x)) - P.L uhat -
    ∫ x, dot3 (τb x) (P.ut uhat x) ∂P.μb

/-- Dual functional `D_dual(σ, τ_b) = B(σ, τ_b; uD_hat) - Φ*(dev σ) - Ψ_b*(τ_b)`. -/
noncomputable def GlenStokesProblem.Jdual (P : GlenStokesProblem)
    (σ : Vec3 → Mat3) (τb : Vec3 → Vec3) : ℝ :=
  P.Bfunc σ τb P.uD_hat - bulkPhiStar P.Ω P.A P.n σ - basalPsiStar P.μb P.C P.m τb

/-- Explicit typed strong-duality hypothesis assuming the full strong-duality conclusion of
Proposition 1 Claim 1 / Appendix A for a given problem `P` (existence of primal and statically
admissible dual optimizers with zero duality gap, packaging this paper's Appendix A argument
combining Korn's inequality, the Direct Method, Fenchel–Rockafellar duality, and Bogovskii /
de Rham pressure reconstruction). -/
def StrongDualityInput (P : GlenStokesProblem) : Prop :=
  (∃ uStar ∈ P.V, ∀ u ∈ P.V, P.J uStar ≤ P.J u) ∧
  (∃ σStar τbStar, P.IsStaticallyAdmissible σStar τbStar ∧
    ∀ uStar ∈ P.V, (∀ u ∈ P.V, P.J uStar ≤ P.J u) → P.Jdual σStar τbStar = P.J uStar)

/-! ## 3. Law 1 Definitions: 3D SIA-Curvature Stress Lift and Kinematic Shallow Lifts -/

/-- Classical SIA shear stress magnitude `τ_SIA(x,y,z) = ρᵢ g (s - z) |∇_h s|`. -/
noncomputable def tauSIA (rho_i g : ℝ) (s : ℝ → ℝ → ℝ) (x : Vec3) : ℝ :=
  rho_i * g * (s (x 0) (x 1) - x 2) *
    Real.sqrt ((partialX2 s (x 0) (x 1)) ^ 2 + (partialY2 s (x 0) (x 1)) ^ 2)

/-- Exact non-hydrostatic curvature stress correction
`Δ_N(x,y,z) = ρᵢ g (s - z) |∇_h s|² + ½ ρᵢ g (s - z)² Δ_h s` (Eq. (17)). -/
noncomputable def deltaN (rho_i g : ℝ) (s : ℝ → ℝ → ℝ) (x : Vec3) : ℝ :=
  rho_i * g * (s (x 0) (x 1) - x 2) *
      ((partialX2 s (x 0) (x 1)) ^ 2 + (partialY2 s (x 0) (x 1)) ^ 2) +
    (1 / 2 : ℝ) * rho_i * g * (s (x 0) (x 1) - x 2) ^ 2 * laplacian2 s (x 0) (x 1)

/-- Explicit 3D curvature-corrected equilibrium stress tensor `σ̃` (Eq. (18)). -/
noncomputable def siaCurvStress (rho_i g : ℝ) (s : ℝ → ℝ → ℝ) (x : Vec3) : Mat3 :=
  let h := s (x 0) (x 1) - x 2
  let sx := partialX2 s (x 0) (x 1)
  let sy := partialY2 s (x 0) (x 1)
  let dN := deltaN rho_i g s x
  Matrix.of ![
    ![-rho_i * g * h, 0, -rho_i * g * h * sx],
    ![0, -rho_i * g * h, -rho_i * g * h * sy],
    ![-rho_i * g * h * sx, -rho_i * g * h * sy, -rho_i * g * h - dN]
  ]

/-- SIA reference power `P_SIA = ∫_Ω 2 A(x) τ_SIA⁴ dx` at `n = 3` (Eq. (21)). -/
noncomputable def pSIA (Ω : Set Vec3) (A : Vec3 → ℝ) (rho_i g : ℝ) (s : ℝ → ℝ → ℝ) : ℝ :=
  ∫ x in Ω, 2 * A x * (tauSIA rho_i g s x) ^ 4

/-- Curvature-corrected dual power upper bound at `n = 3`, no-slip (Eq. (21)). -/
noncomputable def pDualNoSlipN3 (Ω : Set Vec3) (A : Vec3 → ℝ) (rho_i g : ℝ)
    (s : ℝ → ℝ → ℝ) : ℝ :=
  ∫ x in Ω, 2 * A x * ((tauSIA rho_i g s x) ^ 2 + (1 / 3 : ℝ) * (deltaN rho_i g s x) ^ 2) ^ 2

/-- Integrated curvature-to-SIA stress ratio `η = ((∫ 2 A Δ_N⁴) / P_SIA)^(1/4)` (Eq. (22)). -/
noncomputable def etaCurv (Ω : Set Vec3) (A : Vec3 → ℝ) (rho_i g : ℝ) (s : ℝ → ℝ → ℝ) : ℝ :=
  ((∫ x in Ω, 2 * A x * (deltaN rho_i g s x) ^ 4) / pSIA Ω A rho_i g s) ^ ((1 : ℝ) / 4)

/-- Exact 3D solenoidal kinematic shallow lift `u^lift` for sliding beds (Eq. (23)). -/
noncomputable def shallowLift (b : ℝ → ℝ → ℝ) (uh vh : ℝ → ℝ → ℝ) (x : Vec3) : Vec3 :=
  let u0 := uh (x 0) (x 1)
  let v0 := vh (x 0) (x 1)
  let bx := partialX2 b (x 0) (x 1)
  let by_ := partialY2 b (x 0) (x 1)
  let divh := partialX2 uh (x 0) (x 1) + partialY2 vh (x 0) (x 1)
  ![u0, v0, u0 * bx + v0 * by_ - (x 2 - b (x 0) (x 1)) * divh]

/-- Exact 3D no-slip SIA integral lift `u_z^SIA(x,y,z) = -∫_{b(x,y)}^z (∇_h · u_h^SIA) dz'`. -/
noncomputable def noSlipSIALift (b : ℝ → ℝ → ℝ) (uh vh : ℝ → ℝ → ℝ → ℝ) (x : Vec3) : Vec3 :=
  ![uh (x 0) (x 1) (x 2),
    vh (x 0) (x 1) (x 2),
    -∫ z' in b (x 0) (x 1)..(x 2),
      (deriv (fun x' => uh x' (x 1) z') (x 0) + deriv (fun y' => vh (x 0) y' z') (x 1))]

/-! ## 4. Law 2 Definitions: 3D p-Capacity Constants & Trial Integrals -/

/-- Angular integral `I_m = ∫_0^{2π} |cos θ|^m dθ` (Eq. (25) / `eq:IJ_consts`). -/
noncomputable def angularI (m : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos θ| ^ m

/-- Angular integral `J_m = ∫_0^{π/2} (sin θ)^m dθ` (Eq. (25) / `eq:IJ_consts`). -/
noncomputable def angularJ (m : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ) ^ m

/-- Exact 3D Flamant dual lower constant `c_-^{3D}(n)` for piercing ice rises (Eq. (27)). -/
noncomputable def cMinus3D (n : ℝ) : ℝ :=
  (((Real.sqrt 3 * Real.pi) ^ (n + 1) * (n - 1)) / (2 * angularI (n + 1))) ^ (1 / n)

/-- Exact 2D plane-strain Flamant dual lower constant `c_-^{2D}(n)`. -/
noncomputable def cMinus2D (n : ℝ) : ℝ :=
  (((2 * Real.pi) ^ (n + 1) * (n - 1)) / (2 * angularI (n + 1))) ^ (1 / n)

/-- Exact 3D Boussinesq–Cerruti dual lower constant `C_{3,-}(n)` for basal rumples (Eq. (31)). -/
noncomputable def C3Minus (n : ℝ) : ℝ :=
  (((2 * Real.pi / Real.sqrt 3) ^ (n + 1) * (2 * n - 1)) /
    (2 * angularI (n + 1) * angularJ (n + 2))) ^ (1 / n)

/-- Dimensionless 2D infinite-domain solenoidal trial integral at `n = 3` in log variable
`u = ln x ∈ (0, ∞)` for `f(x) = x^(-a) (1 + (a + 1) ln x)` (`a = 0.880`). -/
noncomputable def riseOptIntegrandU (a u θ : ℝ) : ℝ :=
  let gam := (2 : ℝ) / 3 + (4 : ℝ) / 3 * a
  let c := (a + 1) ^ 2
  let A := -c * u
  let B := (1 / 2 : ℝ) * c * (1 - (a + 1) * u)
  8 * Real.exp (-gam * u) *
    (A ^ 2 * (Real.cos θ) ^ 2 + B ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3)

/-- Dimensionless 2D elementary trial `f(x) = 2 - x⁻¹` in `t = x⁻¹/² ∈ [0, 1]` at `n = 3`. -/
noncomputable def riseElemIntegrandT (t θ : ℝ) : ℝ :=
  let A := 2 * (1 - t ^ 3)
  let B := 2 * t ^ 3 - 1
  24 * t * (A ^ 2 * (Real.cos θ) ^ 2 + B ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3)

/-- Cubic Hermite spline `f_Herm` on `[1, λ]` with `s = (x - 1)/(λ - 1)`. -/
def hermiteProfile (lam s : ℝ) : ℝ :=
  (2 * s ^ 3 - 3 * s ^ 2 + 1) + (lam - 1) * (s ^ 3 - 2 * s ^ 2 + s)

/-- Dimensionless Hermite trial integral integrand on `s ∈ [0, 1], θ ∈ [0, π/2]` at `n = 3`. -/
noncomputable def riseHermiteIntegrandS (lam s θ : ℝ) : ℝ :=
  let dm1 := lam - 1
  let x := 1 + dm1 * s
  let fv := (2 * s ^ 3 - 3 * s ^ 2 + 1) + dm1 * (s ^ 3 - 2 * s ^ 2 + s)
  let fp := ((6 * s ^ 2 - 6 * s) + dm1 * (3 * s ^ 2 - 4 * s + 1)) / dm1
  let fpp := ((12 * s - 6) + dm1 * (6 * s - 4)) / dm1 ^ 2
  let A := fp / x - fv / x ^ 2
  let B := (1 / 2 : ℝ) * (A - fpp)
  8 * dm1 * x * (A ^ 2 * (Real.cos θ) ^ 2 + B ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3)

/-- Dimensionless 3D axisymmetric hemispherical rumple trial integrand in `u = ln x ∈ (0, ∞)`
and polar angle `θ ∈ [0, π/2]` for `g(x) = x^(-a) (1 + (a + 2) ln x)` at `n = 3`. -/
noncomputable def rumpleOptIntegrandU (a u θ : ℝ) : ℝ :=
  let gam := 1 + (4 : ℝ) / 3 * a
  let c1 := a + 2
  let gv := 1 + c1 * u
  let gp := 2 - a * c1 * u
  let gpp := -2 * (a + 1) - a * c1 + a * (a + 1) * c1 * u
  let A := gp - 2 * gv
  let B := (1 / 2 : ℝ) * (-(1 / 2 : ℝ) * gpp + gp - gv)
  4 * Real.pi * Real.exp (-gam * u) * Real.sin θ *
    ((3 / 4 : ℝ) * A ^ 2 * (Real.cos θ) ^ 2 + B ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3)

/-! ## 5. Law 3 Definitions: 3D Ice-Shelf Buttressing, Margin Damage, and Cubic-Hermite Dual -/

/-- Hydrostatic ocean pressure `p_w(z) = ρ_w g max(-z, 0)`. -/
def pWater (rho_w g z : ℝ) : ℝ :=
  rho_w * g * max (-z) 0

/-- Ocean-excess shifted Cauchy stress `σ_ex(x) = σ(x) + p_w(z) I`. -/
def sigmaEx (σ : Vec3 → Mat3) (rho_w g : ℝ) (x : Vec3) : Mat3 :=
  σ x + (pWater rho_w g (x 2)) • (1 : Mat3)

/-- Effective `Lⁿ`-harmonic lateral shear-margin stiffness `B̄_eff` (Eq. (35)). -/
noncomputable def effectiveHarmonicB (n W : ℝ) (Btilde : ℝ → ℝ) : ℝ :=
  (((n + 2) / (W / 2) ^ (n + 2)) *
    ∫ y in (0 : ℝ)..(W / 2), y ^ (n + 1) / (Btilde y) ^ n) ^ (-(1 / n))

/-- Two-zone shear-margin damage collapse ratio ceiling (Eq. (36)). -/
noncomputable def marginDamageCap (n eta_m D : ℝ) : ℝ :=
  ((1 - eta_m) ^ (n + 2) + (1 - (1 - eta_m) ^ (n + 2)) / (1 - D) ^ n) ^ (-(1 / n))

/-- Cubic-Hermite longitudinal profile `g(s) = 1 - 3 s² + 2 s³`. -/
def cubicHermiteG (s : ℝ) : ℝ :=
  1 - 3 * s ^ 2 + 2 * s ^ 3

/-- Exact 3D divergence-free cubic-Hermite dual embayment stress tensor `σ_1` (Thm 3 Claim 3). -/
noncomputable def embaymentHermiteStress (sigBar L W : ℝ) (x : Vec3) : Mat3 :=
  let s := x 0 / L
  let g := 1 - 3 * s ^ 2 + 2 * s ^ 3
  let gp := -6 * s + 6 * s ^ 2
  let gpp := -6 + 12 * s
  let sxx := -sigBar * g
  let sxy := (sigBar / L) * gp * x 1
  let syy := -(sigBar / (2 * L ^ 2)) * gpp * ((x 1) ^ 2 - W ^ 2 / 12)
  Matrix.of ![
    ![sxx, sxy, 0],
    ![sxy, syy, 0],
    ![0, 0, 0]
  ]

/-- Exact degree-8 dual embayment polynomial `K₃(λ)` (Eq. (37)). -/
noncomputable def embaymentK3 (lam : ℝ) : ℝ :=
  (191 : ℝ) / 6435 + (29 : ℝ) / 1386 * lam ^ 2 + (557 : ℝ) / 18900 * lam ^ 4 +
    (41 : ℝ) / 44100 * lam ^ 6 + (1 : ℝ) / 8400 * lam ^ 8

/-- Constrained-end linear-profile dual embayment polynomial `K_{3,lin}(λ)`. -/
noncomputable def embaymentK3Lin (lam : ℝ) : ℝ :=
  (1 : ℝ) / 45 + (1 : ℝ) / 54 * lam ^ 2 + (1 : ℝ) / 80 * lam ^ 4

/-! ## 6. Law 4 Definitions: Subglacial Conduit Closure & Cross-Shear Laws -/

/-- Exact concentric-annulus zero-shear closure rate `2 A (π r²) (N/n)ⁿ (1 - (r/R)^(2/n))^(-n)`. -/
noncomputable def annulusClosureRate (n A r R N : ℝ) : ℝ :=
  2 * A * (Real.pi * r ^ 2) * (N / n) ^ n * (1 - (r / R) ^ (2 / n)) ^ (-n)

/-- Nye's infinite-ice circular conduit closure rate `2 A (π r²) (N / n)ⁿ`. -/
noncomputable def nyeClosureRate (n A r N : ℝ) : ℝ :=
  2 * A * (Real.pi * r ^ 2) * (N / n) ^ n

/-- Classical 3D coaxial cylindrical-void integral `∫_0^{s_R} (1 + s²)^((1-n)/(2n)) ds` (Eq. (39)). -/
noncomputable def coaxialClosureIntegral (n sR : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..sR, (1 + s ^ 2) ^ ((1 - n) / (2 * n))

/-- Euler Beta-integral representation of `₂F₁(1/3, 1/2; 3/2; z)` for `z ≤ 0`:
`(1/2) ∫_0^1 t^(-1/2) (1 - z t)^(-1/3) dt`. -/
noncomputable def hypergeom2F1_13_12_32 (z : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, t ^ (-(1 / 2 : ℝ)) * (1 - z * t) ^ (-(1 / 3 : ℝ))

/-- Scalar constant-orthogonal-stress normalized pressure function `3 u_R - 2 arctan(u_R)` (Eq. (40)). -/
noncomputable def scalarCrossShearN (uR : ℝ) : ℝ :=
  3 * uR - 2 * Real.arctan uR

/-- Radial component `τ_rz = (1/r) ∂_θ χ_{R_out}` of the finite-annulus harmonic dipole. -/
noncomputable def dipoleTauRZ (tauBg R Rout r θ : ℝ) : ℝ :=
  (tauBg / (1 - R ^ 2 / Rout ^ 2)) * (1 - R ^ 2 / r ^ 2) * Real.cos θ

/-- Azimuthal component `τ_θz = -∂_r χ_{R_out}` of the finite-annulus harmonic dipole. -/
noncomputable def dipoleTauThetaZ (tauBg R Rout r θ : ℝ) : ℝ :=
  -(tauBg / (1 - R ^ 2 / Rout ^ 2)) * (1 + R ^ 2 / r ^ 2) * Real.sin θ

/-! ## 7. Law 5 Definitions: 3D Rough-Bed Sliding, Nye–Kamb Bracket, and Cavitation Scale -/

/-- Elementary `α_d = 1` Airy–Nye dual lower constant `c_{NK,-}(n)` (Eq. (44)). -/
noncomputable def cNKMinus (n : ℝ) : ℝ :=
  (((n + 1) ^ (n + 2)) / (2 ^ (n + 2) * Real.Gamma (n + 2))) ^ (1 / n)

/-- Elementary `α_p = β_p = 1` sinusoidal primal upper constant `2 (n/(n+1))^((2n+1)/n) Γ((2n+1)/n)`. -/
noncomputable def cNKPlusElem (n : ℝ) : ℝ :=
  2 * (n / (n + 1)) ^ ((2 * n + 1) / n) * Real.Gamma ((2 * n + 1) / n)

/-- Exact closed-form rational integral `I_dual(α_d)` for the `n = 3` Airy stress family. -/
noncomputable def airyDualPolyI (alpha : ℝ) : ℝ :=
  (45 * alpha ^ 8 - 220 * alpha ^ 6 + 614 * alpha ^ 4 - 364 * alpha ^ 2 + 309) / (512 * alpha)

/-- Dimensionless two-parameter solenoidal primal sliding trial integrand in `u = α_p k z ∈ (0, ∞)`
and phase `θ ∈ [0, π/2]` at `n = 3`. -/
noncomputable def slidingOptIntegrandU (alpha_p beta_p u θ : ℝ) : ℝ :=
  let b0 := (1 / 2 : ℝ) * (2 * alpha_p * beta_p - alpha_p ^ 2 - 1)
  let b1 := -(1 / 2 : ℝ) * (alpha_p * beta_p + beta_p / alpha_p)
  let A := (alpha_p - beta_p) + beta_p * u
  let B := b0 + b1 * u
  (4 / (Real.pi * alpha_p)) * Real.exp (-((4 : ℝ) / 3) * u) *
    (A ^ 2 * (Real.cos θ) ^ 2 + B ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3)

/-- Characteristic model-matching cavitation crossover velocity scale `U_c` (Eq. (48)). -/
noncomputable def cavitationCrossoverU (n N maxSlopePos Kn B : ℝ) : ℝ :=
  (N * maxSlopePos / (Kn * B)) ^ n

end GlenStokesIceLaw
