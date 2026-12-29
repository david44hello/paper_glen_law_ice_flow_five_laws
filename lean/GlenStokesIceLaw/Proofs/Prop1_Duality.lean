-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import GlenStokesIceLaw.Defs
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Bochner.L1
public import Mathlib.MeasureTheory.Integral.MeanInequalities

@[expose] public section

/-!
# Proposition 1: Exact 3D Convex Primal–Dual Variational Principle

This file proves all analytical components of Proposition 1 (`prop:duality`):
1. Pointwise Glen constitutive duality & Young–Fenchel inequality (general `n ≥ 1`, `B > 0`,
   `A = B^(-n)`), including equality characterization `τ = glenStress B n D ↔ D = glenStrainRate A n τ`.
2. Extension independence of the boundary-work functional `B(σ, τ_b; uD_hat)` and global
   weak convex duality `Jdual(σ, τ_b) ≤ J(u)` for every `u ∈ V` and `(σ, τ_b) ∈ Σ_adm`.
3. Strong duality equivalence given the published external PDE hypothesis `StrongDualityInput P`
   (Ekeland–Témam 1999, Nečas 2012, Diening–Růžička–Schumacher 2010, Galdi 2011).
4. Claim 2 (Homogeneous gravitational/traction power enclosure, Eqs. (10)–(11)):
   exact Euler stationarity `P* = L(u*) = p(Φ(u*) + Ψ_b(u*))`, `J(u*) = -P*/(n+1)`,
   complementary upper/lower power bounds, and scale-optimized ratio bound.
5. Claim 3 (Linear resistance / inhomogeneous essential-data enclosure, Eqs. (12)–(14)):
   primal dissipation upper bound `F* U ≤ D(u)`, dual Hölder lower bound
   `U^(n+1) ≤ (F* U)^n ∫_Ω 2 A τₑ(dev σ₁)^(n+1)`, and ratio form.
-/

open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace GlenStokesIceLaw

/-! ### 1. Conjugate exponents and matrix algebra -/

theorem glenP_pos {n : ℝ} (hn : 1 ≤ n) : 0 < glenP n := by
  unfold glenP
  have hn0 : (0 : ℝ) < n := by linarith
  have : 0 < 1 / n := div_pos zero_lt_one hn0
  linarith

theorem glenP_gt_one {n : ℝ} (hn : 1 ≤ n) : 1 < glenP n := by
  unfold glenP
  have hn0 : (0 : ℝ) < n := by linarith
  have : 0 < 1 / n := div_pos zero_lt_one hn0
  linarith

theorem glenPConj_gt_one {n : ℝ} (hn : 1 ≤ n) : 1 < glenPConj n := by
  unfold glenPConj; linarith

theorem glenP_holderConjugate {n : ℝ} (hn : 1 ≤ n) :
    Real.HolderConjugate (glenP n) (glenPConj n) := by
  rw [Real.holderConjugate_iff]
  refine ⟨glenP_gt_one hn, ?_⟩
  unfold glenP glenPConj
  have hn0 : n ≠ 0 := by linarith
  have hn1 : n + 1 ≠ 0 := by linarith
  field_simp

theorem matInner_comm (A B : Mat3) : matInner A B = matInner B A := by
  unfold matInner
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem matInner_nonneg_self (A : Mat3) : 0 ≤ matInner A A := by
  unfold matInner
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _

theorem epsEffSq_nonneg (D : Mat3) : 0 ≤ epsEffSq D := by
  unfold epsEffSq
  linarith [matInner_nonneg_self D]

theorem tauEffSq_nonneg (τ : Mat3) : 0 ≤ tauEffSq τ := by
  unfold tauEffSq
  linarith [matInner_nonneg_self τ]

theorem epsEff_nonneg (D : Mat3) : 0 ≤ epsEff D := Real.sqrt_nonneg _

theorem tauEff_nonneg (τ : Mat3) : 0 ≤ tauEff τ := Real.sqrt_nonneg _

theorem epsEff_sq (D : Mat3) : (epsEff D) ^ 2 = epsEffSq D :=
  Real.sq_sqrt (epsEffSq_nonneg D)

theorem tauEff_sq (τ : Mat3) : (tauEff τ) ^ 2 = tauEffSq τ :=
  Real.sq_sqrt (tauEffSq_nonneg τ)

theorem normSq3_nonneg (v : Vec3) : 0 ≤ normSq3 v := by
  unfold normSq3 dot3
  nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2)]

theorem norm3_nonneg (v : Vec3) : 0 ≤ norm3 v := Real.sqrt_nonneg _

theorem matInner_self_eq_zero_iff (A : Mat3) : matInner A A = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    unfold matInner at h
    have hsum : ∀ i' ∈ (Finset.univ : Finset (Fin 3)),
        (∑ j' : Fin 3, A i' j' * A i' j') = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ =>
        Finset.sum_nonneg fun j' _ => mul_self_nonneg (A i' j'))).mp h
    have hi := hsum i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ =>
      mul_self_nonneg (A i j'))).mp hi j (Finset.mem_univ j)
    exact mul_self_eq_zero.mp hj
  · rintro rfl
    simp [matInner]

theorem epsEff_eq_zero_iff (D : Mat3) : epsEff D = 0 ↔ D = 0 := by
  rw [epsEff, Real.sqrt_eq_zero (epsEffSq_nonneg D)]
  unfold epsEffSq
  constructor
  · intro h
    exact (matInner_self_eq_zero_iff D).mp (by linarith)
  · rintro rfl
    simp [matInner]

theorem tauEff_eq_zero_iff (τ : Mat3) : tauEff τ = 0 ↔ τ = 0 := by
  rw [tauEff, Real.sqrt_eq_zero (tauEffSq_nonneg τ)]
  unfold tauEffSq
  constructor
  · intro h
    exact (matInner_self_eq_zero_iff τ).mp (by linarith)
  · rintro rfl
    simp [matInner]

theorem dev_trace (A : Mat3) : (dev A).trace = 0 := by
  unfold dev
  simp [Matrix.trace, Fin.sum_univ_three]
  ring

theorem matInner_dev_eq (σ D : Mat3) (hDtr : D.trace = 0) :
    matInner (dev σ) D = matInner σ D := by
  unfold dev matInner
  have htr : D 0 0 + D 1 1 + D 2 2 = 0 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_three] using hDtr
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Fin.sum_univ_three, Fin.isValue]
  simp only [↓reduceIte, Fin.reduceEq, mul_one, mul_zero, sub_zero]
  linear_combination -(σ.trace / 3) * htr

theorem matInner_smul_left (c : ℝ) (A B : Mat3) : matInner (c • A) B = c * matInner A B := by
  unfold matInner
  simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

theorem matInner_smul_right (c : ℝ) (A B : Mat3) : matInner A (c • B) = c * matInner A B := by
  rw [matInner_comm, matInner_smul_left, matInner_comm]

theorem matInner_add_right (A B C : Mat3) : matInner A (B + C) = matInner A B + matInner A C := by
  unfold matInner
  simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]

theorem matInner_sub_right (A B C : Mat3) : matInner A (B - C) = matInner A B - matInner A C := by
  unfold matInner
  simp only [Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem matInner_cauchy_schwarz (τ D : Mat3) :
    matInner τ D ≤ 2 * tauEff τ * epsEff D := by
  have hsq : (matInner τ D) ^ 2 ≤ matInner τ τ * matInner D D := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (Fin 3 × Fin 3))
      (fun p => τ p.1 p.2) (fun p => D p.1 p.2)
    have h1 : (∑ p : Fin 3 × Fin 3, τ p.1 p.2 * D p.1 p.2) = matInner τ D := by
      unfold matInner; rw [Fintype.sum_prod_type]
    have h2 : (∑ p : Fin 3 × Fin 3, (τ p.1 p.2) ^ 2) = matInner τ τ := by
      unfold matInner; rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => sq _
    have h3 : (∑ p : Fin 3 × Fin 3, (D p.1 p.2) ^ 2) = matInner D D := by
      unfold matInner; rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => sq _
    rw [h1, h2, h3] at hcs
    exact hcs
  have hrhs : (2 * tauEff τ * epsEff D) ^ 2 = matInner τ τ * matInner D D := by
    have ht : (tauEff τ) ^ 2 = (1 / 2 : ℝ) * matInner τ τ := tauEff_sq τ
    have hd : (epsEff D) ^ 2 = (1 / 2 : ℝ) * matInner D D := epsEff_sq D
    calc (2 * tauEff τ * epsEff D) ^ 2
        = 4 * (tauEff τ) ^ 2 * (epsEff D) ^ 2 := by ring
      _ = 4 * ((1 / 2 : ℝ) * matInner τ τ) * ((1 / 2 : ℝ) * matInner D D) := by rw [ht, hd]
      _ = matInner τ τ * matInner D D := by ring
  have hnn : 0 ≤ 2 * tauEff τ * epsEff D := by
    positivity [tauEff_nonneg τ, epsEff_nonneg D]
  nlinarith [sq_abs (matInner τ D)]

theorem epsEff_smul (c : ℝ) (D : Mat3) : epsEff (c • D) = |c| * epsEff D := by
  unfold epsEff epsEffSq
  rw [matInner_smul_left, matInner_smul_right]
  have h : (1 / 2 : ℝ) * (c * (c * matInner D D)) = c ^ 2 * ((1 / 2 : ℝ) * matInner D D) := by ring
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem tauEff_smul (c : ℝ) (τ : Mat3) : tauEff (c • τ) = |c| * tauEff τ := by
  unfold tauEff tauEffSq
  rw [matInner_smul_left, matInner_smul_right]
  have h : (1 / 2 : ℝ) * (c * (c * matInner τ τ)) = c ^ 2 * ((1 / 2 : ℝ) * matInner τ τ) := by ring
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem norm3_smul (c : ℝ) (v : Vec3) : norm3 (fun i => c * v i) = |c| * norm3 v := by
  unfold norm3 normSq3 dot3
  have h : (c * v 0) * (c * v 0) + (c * v 1) * (c * v 1) + (c * v 2) * (c * v 2) =
      c ^ 2 * (v 0 * v 0 + v 1 * v 1 + v 2 * v 2) := by ring
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-! ### 2. Pointwise Glen–Young–Fenchel duality & constitutive inverse -/

/-- Pointwise Glen Young–Fenchel inequality (Proposition 1 proof):
for `n ≥ 1`, `B > 0`, `A = B^(-n)`, and any `3 × 3` tensors `τ, D`:
`(2 B / p) ε̇ₑ(D)ᵖ + (2 A / p') τₑ(τ)^p' ≥ 2 τₑ(τ) ε̇ₑ(D) ≥ τ : D`. -/
theorem pointwise_glen_young_fenchel {n B A : ℝ} (hn : 1 ≤ n) (hB : 0 < B)
    (hA : A = B ^ (-n)) (τ D : Mat3) :
    matInner τ D ≤ 2 * tauEff τ * epsEff D ∧
    2 * tauEff τ * epsEff D ≤
      (2 * B / glenP n) * (epsEff D) ^ (glenP n) +
      (2 * A / glenPConj n) * (tauEff τ) ^ (glenPConj n) := by
  refine ⟨matInner_cauchy_schwarz τ D, ?_⟩
  have hconj := glenP_holderConjugate hn
  set p := glenP n
  set q := glenPConj n
  have hp0 : 0 < p := glenP_pos hn
  have hq0 : 0 < q := by unfold q glenPConj; linarith
  have hBp : 0 < B ^ (1 / p) := Real.rpow_pos_of_pos hB _
  have hAq : 0 < A ^ (1 / q) := by
    rw [hA]
    exact Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hB _) _
  have hBA : B ^ (1 / p) * A ^ (1 / q) = 1 := by
    rw [hA, ← Real.rpow_mul (le_of_lt hB), ← Real.rpow_add hB]
    have hexp : 1 / p + -n * (1 / q) = 0 := by
      unfold p q glenP glenPConj
      have hn0 : n ≠ 0 := by linarith
      have hn1 : n + 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [hexp, Real.rpow_zero]
  set x := B ^ (1 / p) * epsEff D
  set y := A ^ (1 / q) * tauEff τ
  have hx0 : 0 ≤ x := mul_nonneg (le_of_lt hBp) (epsEff_nonneg D)
  have hy0 : 0 ≤ y := mul_nonneg (le_of_lt hAq) (tauEff_nonneg τ)
  have hyoung := Real.young_inequality x y hconj
  rw [abs_of_nonneg hx0, abs_of_nonneg hy0] at hyoung
  have hxy : x * y = tauEff τ * epsEff D := by
    calc x * y = (B ^ (1 / p) * A ^ (1 / q)) * (tauEff τ * epsEff D) := by ring
      _ = 1 * (tauEff τ * epsEff D) := by rw [hBA]
      _ = tauEff τ * epsEff D := one_mul _
  have hxp : x ^ p = B * (epsEff D) ^ p := by
    dsimp only [x]
    rw [Real.mul_rpow (le_of_lt hBp) (epsEff_nonneg D), ← Real.rpow_mul (le_of_lt hB)]
    have : 1 / p * p = 1 := one_div_mul_cancel (ne_of_gt hp0)
    rw [this, Real.rpow_one]
  have hyq : y ^ q = A * (tauEff τ) ^ q := by
    have hApos : 0 < A := by rw [hA]; exact Real.rpow_pos_of_pos hB _
    dsimp only [y]
    rw [Real.mul_rpow (le_of_lt hAq) (tauEff_nonneg τ), ← Real.rpow_mul (le_of_lt hApos)]
    have : 1 / q * q = 1 := one_div_mul_cancel (ne_of_gt hq0)
    rw [this, Real.rpow_one]
  rw [hxy, hxp, hyq] at hyoung
  calc 2 * tauEff τ * epsEff D
      = 2 * (tauEff τ * epsEff D) := by ring
    _ ≤ 2 * (B * (epsEff D) ^ p / p + A * (tauEff τ) ^ q / q) := by linarith
    _ = (2 * B / p) * (epsEff D) ^ p + (2 * A / q) * (tauEff τ) ^ q := by ring

/-- Exact Glen constitutive law equivalence `τ = glenStress B n D ↔ D = glenStrainRate A n τ`
for `n ≥ 1`, `B > 0`, `A = B^(-n)`. -/
theorem glenStress_iff_glenStrainRate {n B A : ℝ} (hn : 1 ≤ n) (hB : 0 < B)
    (hA : A = B ^ (-n)) (τ D : Mat3) :
    τ = glenStress B n D ↔ D = glenStrainRate A n τ := by
  have hn0 : n ≠ 0 := by linarith
  have hApos : 0 < A := by rw [hA]; exact Real.rpow_pos_of_pos hB _
  constructor
  · rintro rfl
    unfold glenStress glenStrainRate
    by_cases hD : epsEff D = 0
    · simp [hD, tauEff_eq_zero_iff]
      exact (epsEff_eq_zero_iff D).mp hD
    · simp only [hD, ↓reduceIte]
      have hDpos : 0 < epsEff D := lt_of_le_of_ne (epsEff_nonneg D) (Ne.symm hD)
      have hc_pos : 0 < B * (epsEff D) ^ (1 / n - 1) :=
        mul_pos hB (Real.rpow_pos_of_pos hDpos _)
      have htau : tauEff ((B * (epsEff D) ^ (1 / n - 1)) • D) = B * (epsEff D) ^ (1 / n) := by
        rw [tauEff_smul, abs_of_pos hc_pos]
        have hte : tauEff D = epsEff D := rfl
        rw [hte, mul_assoc, ← Real.rpow_add_one (ne_of_gt hDpos)]
        congr 2; ring
      have hval_ne : B * (epsEff D) ^ (1 / n) ≠ 0 :=
        ne_of_gt (mul_pos hB (Real.rpow_pos_of_pos hDpos _))
      rw [htau]
      simp only [hval_ne, ↓reduceIte, smul_smul]
      have hcoeff : A * (B * (epsEff D) ^ (1 / n)) ^ (n - 1) * (B * (epsEff D) ^ (1 / n - 1)) = 1 := by
        rw [Real.mul_rpow (le_of_lt hB) (le_of_lt (Real.rpow_pos_of_pos hDpos _)),
          ← Real.rpow_mul (le_of_lt hDpos), hA]
        have hBpow : B ^ (-n) * B ^ (n - 1) * B = 1 := by
          rw [← Real.rpow_add hB, ← Real.rpow_add_one (ne_of_gt hB)]
          have : -n + (n - 1) + 1 = 0 := by ring
          rw [this, Real.rpow_zero]
        have hEpow : (epsEff D) ^ (1 / n * (n - 1)) * (epsEff D) ^ (1 / n - 1) = 1 := by
          rw [← Real.rpow_add hDpos]
          have : 1 / n * (n - 1) + (1 / n - 1) = 0 := by field_simp; ring
          rw [this, Real.rpow_zero]
        calc B ^ (-n) * (B ^ (n - 1) * (epsEff D) ^ (1 / n * (n - 1))) *
              (B * (epsEff D) ^ (1 / n - 1))
            = (B ^ (-n) * B ^ (n - 1) * B) *
              ((epsEff D) ^ (1 / n * (n - 1)) * (epsEff D) ^ (1 / n - 1)) := by ring
          _ = 1 * 1 := by rw [hBpow, hEpow]
          _ = 1 := one_mul 1
      rw [hcoeff, one_smul]
  · rintro rfl
    unfold glenStress glenStrainRate
    by_cases hT : tauEff τ = 0
    · simp [hT, epsEff_eq_zero_iff]
      exact (tauEff_eq_zero_iff τ).mp hT
    · simp only [hT, ↓reduceIte]
      have hTpos : 0 < tauEff τ := lt_of_le_of_ne (tauEff_nonneg τ) (Ne.symm hT)
      have hc_pos : 0 < A * (tauEff τ) ^ (n - 1) :=
        mul_pos hApos (Real.rpow_pos_of_pos hTpos _)
      have heps : epsEff ((A * (tauEff τ) ^ (n - 1)) • τ) = A * (tauEff τ) ^ n := by
        rw [epsEff_smul, abs_of_pos hc_pos]
        have het : epsEff τ = tauEff τ := rfl
        rw [het, mul_assoc, ← Real.rpow_add_one (ne_of_gt hTpos)]
        congr 2; ring
      have hval_ne : A * (tauEff τ) ^ n ≠ 0 :=
        ne_of_gt (mul_pos hApos (Real.rpow_pos_of_pos hTpos _))
      rw [heps]
      simp only [hval_ne, ↓reduceIte, smul_smul]
      have hcoeff : B * (A * (tauEff τ) ^ n) ^ (1 / n - 1) * (A * (tauEff τ) ^ (n - 1)) = 1 := by
        rw [Real.mul_rpow (le_of_lt hApos) (le_of_lt (Real.rpow_pos_of_pos hTpos _)),
          ← Real.rpow_mul (le_of_lt hTpos), hA, ← Real.rpow_mul (le_of_lt hB)]
        have hBpow : B * B ^ (-n * (1 / n - 1)) * B ^ (-n) = 1 := by
          have h1 : B * B ^ (-n * (1 / n - 1)) = B ^ (1 + -n * (1 / n - 1)) := by
            rw [Real.rpow_add hB, Real.rpow_one]
          rw [h1, ← Real.rpow_add hB]
          have : 1 + -n * (1 / n - 1) + -n = 0 := by field_simp; ring
          rw [this, Real.rpow_zero]
        have hTpow : (tauEff τ) ^ (n * (1 / n - 1)) * (tauEff τ) ^ (n - 1) = 1 := by
          rw [← Real.rpow_add hTpos]
          have : n * (1 / n - 1) + (n - 1) = 0 := by field_simp; ring
          rw [this, Real.rpow_zero]
        calc B * (B ^ (-n * (1 / n - 1)) * (tauEff τ) ^ (n * (1 / n - 1))) *
              (B ^ (-n) * (tauEff τ) ^ (n - 1))
            = (B * B ^ (-n * (1 / n - 1)) * B ^ (-n)) *
              ((tauEff τ) ^ (n * (1 / n - 1)) * (tauEff τ) ^ (n - 1)) := by ring
          _ = 1 * 1 := by rw [hBpow, hTpow]
          _ = 1 := one_mul 1
      rw [hcoeff, one_smul]

/-- Exact equality in pointwise Glen–Young–Fenchel when `τ = glenStress B n D`. -/
theorem pointwise_glen_young_eq {n B A : ℝ} (hn : 1 ≤ n) (hB : 0 < B)
    (hA : A = B ^ (-n)) (D : Mat3) :
    (2 * B / glenP n) * (epsEff D) ^ (glenP n) +
    (2 * A / glenPConj n) * (tauEff (glenStress B n D)) ^ (glenPConj n) =
    matInner (glenStress B n D) D := by
  by_cases hD : epsEff D = 0
  · have hD0 : D = 0 := (epsEff_eq_zero_iff D).mp hD
    subst hD0
    have hp0 : glenP n ≠ 0 := ne_of_gt (glenP_pos hn)
    have hq0 : glenPConj n ≠ 0 := ne_of_gt (by unfold glenPConj; linarith)
    have hte0 : tauEff 0 = 0 := (tauEff_eq_zero_iff 0).mpr rfl
    simp [glenStress, hD, hte0, matInner, Real.zero_rpow hp0, Real.zero_rpow hq0]
  · have hDpos : 0 < epsEff D := lt_of_le_of_ne (epsEff_nonneg D) (Ne.symm hD)
    have hn0 : n ≠ 0 := by linarith
    have hc_pos : 0 < B * (epsEff D) ^ (1 / n - 1) :=
      mul_pos hB (Real.rpow_pos_of_pos hDpos _)
    have hgs : glenStress B n D = (B * (epsEff D) ^ (1 / n - 1)) • D := by
      unfold glenStress; simp [hD]
    rw [hgs, matInner_smul_left, tauEff_smul, abs_of_pos hc_pos]
    have hte : tauEff D = epsEff D := rfl
    have hDD : matInner D D = 2 * (epsEff D) ^ 2 := by
      rw [epsEff_sq]; unfold epsEffSq; ring
    rw [hte, hDD]
    have htau : B * (epsEff D) ^ (1 / n - 1) * epsEff D = B * (epsEff D) ^ (1 / n) := by
      rw [mul_assoc, ← Real.rpow_add_one (ne_of_gt hDpos)]
      congr 2; ring
    rw [htau]
    have hq : A * (B * (epsEff D) ^ (1 / n)) ^ (glenPConj n) = B * (epsEff D) ^ (glenP n) := by
      rw [Real.mul_rpow (le_of_lt hB) (le_of_lt (Real.rpow_pos_of_pos hDpos _)),
        ← Real.rpow_mul (le_of_lt hDpos), hA, ← mul_assoc, ← Real.rpow_add hB]
      have h1 : -n + glenPConj n = 1 := by unfold glenPConj; ring
      have h2 : 1 / n * glenPConj n = glenP n := by
        unfold glenP glenPConj; field_simp
      rw [h1, Real.rpow_one, h2]
    have hrhs : B * (epsEff D) ^ (1 / n - 1) * (2 * (epsEff D) ^ 2) =
        2 * B * (epsEff D) ^ (glenP n) := by
      have hsq : (epsEff D) ^ (2 : ℕ) = (epsEff D) ^ (2 : ℝ) := (Real.rpow_two _).symm
      rw [hsq]
      calc B * (epsEff D) ^ (1 / n - 1) * (2 * (epsEff D) ^ (2 : ℝ))
          = 2 * B * ((epsEff D) ^ (1 / n - 1) * (epsEff D) ^ (2 : ℝ)) := by ring
        _ = 2 * B * (epsEff D) ^ (1 / n - 1 + 2) := by rw [← Real.rpow_add hDpos]
        _ = 2 * B * (epsEff D) ^ (glenP n) := by unfold glenP; congr 2; ring
    rw [hrhs]
    have hconj : 1 / glenP n + 1 / glenPConj n = 1 := by
      have hc := (Real.holderConjugate_iff.mp (glenP_holderConjugate hn)).2
      simpa [one_div] using hc
    calc (2 * B / glenP n) * (epsEff D) ^ (glenP n) +
          (2 * A / glenPConj n) * (B * (epsEff D) ^ (1 / n)) ^ (glenPConj n)
        = (2 * B / glenP n) * (epsEff D) ^ (glenP n) +
          (2 / glenPConj n) * (A * (B * (epsEff D) ^ (1 / n)) ^ (glenPConj n)) := by ring
      _ = (2 * B / glenP n) * (epsEff D) ^ (glenP n) +
          (2 / glenPConj n) * (B * (epsEff D) ^ (glenP n)) := by rw [hq]
      _ = (1 / glenP n + 1 / glenPConj n) * (2 * B * (epsEff D) ^ (glenP n)) := by ring
      _ = 1 * (2 * B * (epsEff D) ^ (glenP n)) := by rw [hconj]
      _ = 2 * B * (epsEff D) ^ (glenP n) := one_mul _

/-! ### 3. Pointwise basal sliding Young–Fenchel inequality -/

theorem pointwise_basal_young {m C : ℝ} (hm : 0 < m) (hC : 0 ≤ C) (τb ut : Vec3)
    (hC0 : C = 0 → τb = fun _ => 0) :
    dot3 τb ut ≤
      (C / (m + 1)) * (norm3 ut) ^ (m + 1) +
      (m / (m + 1)) * C ^ (-(1 / m)) * (norm3 τb) ^ (1 + 1 / m) := by
  by_cases hCz : C = 0
  · have hτ0 := hC0 hCz
    subst hCz
    have hdot : dot3 τb ut = 0 := by simp [dot3, hτ0]
    have hnn : 0 ≤ (m / (m + 1)) * (0 : ℝ) ^ (-(1 / m)) * (norm3 τb) ^ (1 + 1 / m) := by
      have hm1 : 0 < m + 1 := by linarith
      have h0p : (0 : ℝ) ≤ (0 : ℝ) ^ (-(1 / m)) := Real.rpow_nonneg (le_refl 0) _
      have hnp : 0 ≤ (norm3 τb) ^ (1 + 1 / m) := Real.rpow_nonneg (norm3_nonneg _) _
      positivity
    rw [hdot]; simp only [zero_div, zero_mul, zero_add]; exact hnn
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hCz)
    have hcs : dot3 τb ut ≤ norm3 τb * norm3 ut := by
      have hsq : (dot3 τb ut) ^ 2 ≤ normSq3 τb * normSq3 ut := by
        unfold normSq3 dot3
        nlinarith [sq_nonneg (τb 0 * ut 1 - τb 1 * ut 0),
                   sq_nonneg (τb 0 * ut 2 - τb 2 * ut 0),
                   sq_nonneg (τb 1 * ut 2 - τb 2 * ut 1)]
      have hnn : 0 ≤ norm3 τb * norm3 ut := mul_nonneg (norm3_nonneg _) (norm3_nonneg _)
      have hsq2 : (norm3 τb * norm3 ut) ^ 2 = normSq3 τb * normSq3 ut := by
        unfold norm3
        rw [mul_pow, Real.sq_sqrt (normSq3_nonneg τb), Real.sq_sqrt (normSq3_nonneg ut)]
      nlinarith [sq_abs (dot3 τb ut)]
    set p := m + 1
    set q := 1 + 1 / m
    have hp_gt : 1 < p := by unfold p; linarith
    have hconj : Real.HolderConjugate p q := by
      rw [Real.holderConjugate_iff]
      refine ⟨hp_gt, ?_⟩
      unfold p q
      have hm0 : m ≠ 0 := ne_of_gt hm
      have hm1 : m + 1 ≠ 0 := by linarith
      field_simp; ring
    have hCp : 0 < C ^ (1 / p) := Real.rpow_pos_of_pos hCpos _
    have hCq : 0 < C ^ (-(1 / p)) := Real.rpow_pos_of_pos hCpos _
    have hprod : C ^ (1 / p) * C ^ (-(1 / p)) = 1 := by
      rw [← Real.rpow_add hCpos, add_neg_cancel, Real.rpow_zero]
    set x := C ^ (1 / p) * norm3 ut
    set y := C ^ (-(1 / p)) * norm3 τb
    have hx0 : 0 ≤ x := mul_nonneg (le_of_lt hCp) (norm3_nonneg _)
    have hy0 : 0 ≤ y := mul_nonneg (le_of_lt hCq) (norm3_nonneg _)
    have hy := Real.young_inequality x y hconj
    rw [abs_of_nonneg hx0, abs_of_nonneg hy0] at hy
    have hxy : x * y = norm3 τb * norm3 ut := by
      calc x * y = (C ^ (1 / p) * C ^ (-(1 / p))) * (norm3 τb * norm3 ut) := by ring
        _ = 1 * (norm3 τb * norm3 ut) := by rw [hprod]
        _ = norm3 τb * norm3 ut := one_mul _
    have hxp : x ^ p / p = (C / (m + 1)) * (norm3 ut) ^ (m + 1) := by
      dsimp only [x]
      rw [Real.mul_rpow (le_of_lt hCp) (norm3_nonneg _), ← Real.rpow_mul (le_of_lt hCpos)]
      have : 1 / p * p = 1 := one_div_mul_cancel (by unfold p; linarith)
      rw [this, Real.rpow_one]; unfold p; ring
    have hyq : y ^ q / q = (m / (m + 1)) * C ^ (-(1 / m)) * (norm3 τb) ^ (1 + 1 / m) := by
      dsimp only [y]
      rw [Real.mul_rpow (le_of_lt hCq) (norm3_nonneg _), ← Real.rpow_mul (le_of_lt hCpos)]
      have h1 : -(1 / p) * q = -(1 / m) := by
        unfold p q; have hm0 : m ≠ 0 := ne_of_gt hm; have hm1 : m + 1 ≠ 0 := by linarith
        field_simp
      have h2 : 1 / q = m / (m + 1) := by
        unfold q; have hm0 : m ≠ 0 := ne_of_gt hm; have hm1 : m + 1 ≠ 0 := by linarith
        field_simp
      rw [h1]
      calc C ^ (-(1 / m)) * (norm3 τb) ^ q / q
          = (1 / q) * C ^ (-(1 / m)) * (norm3 τb) ^ q := by ring
        _ = (m / (m + 1)) * C ^ (-(1 / m)) * (norm3 τb) ^ (1 + 1 / m) := by rw [h2]
    rw [hxy, hxp, hyq] at hy
    exact le_trans hcs hy

/-! ### 4. Linearity of partial3, strainRate3, divergence, and Proposition 1 Claims 1–3 -/

lemma partial3_add {f g : Vec3 → ℝ} {j : Fin 3} {x : Vec3}
    (hf : DifferentiableAt ℝ (fun t => f (Function.update x j t)) (x j))
    (hg : DifferentiableAt ℝ (fun t => g (Function.update x j t)) (x j)) :
    partial3 (fun y => f y + g y) j x = partial3 f j x + partial3 g j x :=
  deriv_add hf hg

lemma partial3_sub {f g : Vec3 → ℝ} {j : Fin 3} {x : Vec3}
    (hf : DifferentiableAt ℝ (fun t => f (Function.update x j t)) (x j))
    (hg : DifferentiableAt ℝ (fun t => g (Function.update x j t)) (x j)) :
    partial3 (fun y => f y - g y) j x = partial3 f j x - partial3 g j x :=
  deriv_sub hf hg

lemma partial3_const_mul {c : ℝ} {f : Vec3 → ℝ} {j : Fin 3} {x : Vec3}
    (hf : DifferentiableAt ℝ (fun t => f (Function.update x j t)) (x j)) :
    partial3 (fun y => c * f y) j x = c * partial3 f j x :=
  deriv_const_mul c hf

lemma strainRate3_add {u v : Vec3 → Vec3} {x : Vec3}
    (hu : ∀ i j, DifferentiableAt ℝ (fun t => u (Function.update x j t) i) (x j))
    (hv : ∀ i j, DifferentiableAt ℝ (fun t => v (Function.update x j t) i) (x j)) :
    strainRate3 (fun y i => u y i + v y i) x = strainRate3 u x + strainRate3 v x := by
  ext i j
  simp only [strainRate3, symGrad, jac3, Matrix.add_apply, Matrix.smul_apply,
    Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul]
  rw [partial3_add (hu i j) (hv i j), partial3_add (hu j i) (hv j i)]
  ring

lemma strainRate3_smul {c : ℝ} {u : Vec3 → Vec3} {x : Vec3}
    (hu : ∀ i j, DifferentiableAt ℝ (fun t => u (Function.update x j t) i) (x j)) :
    strainRate3 (fun y i => c * u y i) x = c • strainRate3 u x := by
  ext i j
  simp only [strainRate3, symGrad, jac3, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul]
  rw [partial3_const_mul (hu i j), partial3_const_mul (hu j i)]
  ring

lemma strainRate3_trace_eq_divVec3 (u : Vec3 → Vec3) (x : Vec3) :
    (strainRate3 u x).trace = divVec3 u x := by
  unfold strainRate3 symGrad jac3 divVec3
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]
  ring

lemma divVec3_add {u v : Vec3 → Vec3} {x : Vec3}
    (hu : ∀ i j, DifferentiableAt ℝ (fun t => u (Function.update x j t) i) (x j))
    (hv : ∀ i j, DifferentiableAt ℝ (fun t => v (Function.update x j t) i) (x j)) :
    divVec3 (fun y i => u y i + v y i) x = divVec3 u x + divVec3 v x := by
  unfold divVec3
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => partial3_add (hu i i) (hv i i)

lemma divVec3_smul {c : ℝ} {u : Vec3 → Vec3} {x : Vec3}
    (hu : ∀ i j, DifferentiableAt ℝ (fun t => u (Function.update x j t) i) (x j)) :
    divVec3 (fun y i => c * u y i) x = c * divVec3 u x := by
  unfold divVec3
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => partial3_const_mul (hu i i)

lemma bulkPhi_smul {Ω : Set Vec3} {B : Vec3 → ℝ} {n c : ℝ} {u : Vec3 → Vec3}
    (hΩ : MeasurableSet Ω) (hc : 0 ≤ c)
    (hu : ∀ x ∈ Ω, ∀ i j, DifferentiableAt ℝ (fun t => u (Function.update x j t) i) (x j)) :
    bulkPhi Ω B n (fun y i => c * u y i) = c ^ (glenP n) * bulkPhi Ω B n u := by
  unfold bulkPhi
  rw [← integral_const_mul]
  refine setIntegral_congr_fun hΩ fun x hx => ?_
  rw [strainRate3_smul (hu x hx), epsEff_smul, abs_of_nonneg hc,
    Real.mul_rpow hc (epsEff_nonneg _)]
  ring

lemma bulkDiss_eq_glenP_mul_bulkPhi (Ω : Set Vec3) (B : Vec3 → ℝ) {n : ℝ} (hn : 1 ≤ n)
    (u : Vec3 → Vec3) :
    bulkDiss Ω B n u = glenP n * bulkPhi Ω B n u := by
  unfold bulkDiss bulkPhi
  rw [← integral_const_mul]
  have hp : glenP n ≠ 0 := ne_of_gt (glenP_pos hn)
  congr 1; ext x; field_simp

lemma basalPsi_smul (P : GlenStokesProblem) {c : ℝ} (hc : 0 ≤ c) (u : Vec3 → Vec3) :
    basalPsi P.μb P.C P.m P.ut (fun y i => c * u y i) =
      c ^ (P.m + 1) * basalPsi P.μb P.C P.m P.ut u := by
  unfold basalPsi
  rw [← integral_const_mul]
  congr 1; ext x
  have hut : P.ut (fun y i => c * u y i) x = fun i => c * P.ut u x i := by
    ext i
    have hzero : P.ut (fun _ _ => (0 : ℝ)) x i = 0 := by
      have hz2 := P.hut_linear 1 (fun _ _ => 0) (fun _ _ => 0) x i
      simp only [one_mul, add_zero] at hz2
      linarith
    have hlin := P.hut_linear c u (fun _ _ => 0) x i
    simp only [add_zero, hzero] at hlin
    exact hlin
  rw [hut, norm3_smul, abs_of_nonneg hc, Real.mul_rpow hc (norm3_nonneg _)]
  ring

/-- Proposition 1: Extension independence of `B(σ, τ_b; uD_hat)` (Eq. (8)).
If `uhat₁ - uhat₂ ∈ V₀` and `(σ, τ_b) ∈ Σ_adm`, then `B(σ, τ_b; uhat₁) = B(σ, τ_b; uhat₂)`. -/
theorem prop1_Bfunc_ext_indep (P : GlenStokesProblem)
    {σ : Vec3 → Mat3} {τb uhat₁ uhat₂ : Vec3 → Vec3}
    (hadm : P.IsStaticallyAdmissible σ τb)
    (hdiff_mem : (fun x i => uhat₁ x i - uhat₂ x i) ∈ P.V₀)
    (hu2_diff : ∀ x ∈ P.Ω, ∀ i j, DifferentiableAt ℝ (fun t => uhat₂ (Function.update x j t) i) (x j))
    (hint_s2 : IntegrableOn (fun x => matInner (σ x) (strainRate3 uhat₂ x)) P.Ω volume)
    (hint_t2 : Integrable (fun x => dot3 (τb x) (P.ut uhat₂ x)) P.μb) :
    P.Bfunc σ τb uhat₁ = P.Bfunc σ τb uhat₂ := by
  set v : Vec3 → Vec3 := fun x i => uhat₁ x i - uhat₂ x i
  have hv_mem : v ∈ P.V₀ := hdiff_mem
  obtain ⟨_, _, hvw⟩ := hadm
  obtain ⟨hint_sv, hint_tv, hv_eq⟩ := hvw v hv_mem
  have hu1_eq : uhat₁ = fun x i => (1 : ℝ) * v x i + uhat₂ x i := by
    ext x i; simp [v]
  have hL : P.L uhat₁ = P.L v + P.L uhat₂ := by
    have := P.hL_linear 1 v uhat₂
    rw [one_mul, ← hu1_eq] at this
    exact this
  have hs : ∫ x in P.Ω, matInner (σ x) (strainRate3 uhat₁ x) =
      (∫ x in P.Ω, matInner (σ x) (strainRate3 v x)) +
      ∫ x in P.Ω, matInner (σ x) (strainRate3 uhat₂ x) := by
    rw [← integral_add hint_sv hint_s2]
    refine setIntegral_congr_fun P.hΩ_meas fun x hx => ?_
    have hsr : strainRate3 uhat₁ x = strainRate3 v x + strainRate3 uhat₂ x := by
      have := strainRate3_add (P.hV₀_diff v hv_mem x hx) (hu2_diff x hx)
      have heq : (fun y i => v y i + uhat₂ y i) = uhat₁ := by ext y i; simp [v]
      rw [heq] at this; exact this
    rw [hsr, matInner_add_right]
  have ht : ∫ x, dot3 (τb x) (P.ut uhat₁ x) ∂P.μb =
      (∫ x, dot3 (τb x) (P.ut v x) ∂P.μb) +
      ∫ x, dot3 (τb x) (P.ut uhat₂ x) ∂P.μb := by
    rw [← integral_add hint_tv hint_t2]
    congr 1; ext x
    have hut : ∀ i, P.ut uhat₁ x i = P.ut v x i + P.ut uhat₂ x i := by
      intro i
      have := P.hut_linear 1 v uhat₂ x i
      rw [one_mul, ← hu1_eq] at this
      exact this
    unfold dot3; rw [hut 0, hut 1, hut 2]; ring
  unfold GlenStokesProblem.Bfunc
  rw [hs, hL, ht]
  linarith

/-- Proposition 1: Global weak convex duality `Jdual(σ, τ_b) ≤ J(u)` for every `u ∈ V` and
every `(σ, τ_b) ∈ Σ_adm` (proved directly from pointwise Glen & basal Young–Fenchel). -/
theorem prop1_weak_duality (P : GlenStokesProblem)
    {u : Vec3 → Vec3} {σ : Vec3 → Mat3} {τb : Vec3 → Vec3}
    (hu : u ∈ P.V) (hadm : P.IsStaticallyAdmissible σ τb)
    (hint_phi : IntegrableOn (fun x => (2 * P.B x / glenP P.n) * (epsEff (strainRate3 u x)) ^ (glenP P.n)) P.Ω volume)
    (hint_phiS : IntegrableOn (fun x => (2 * P.A x / glenPConj P.n) * (tauEff (dev (σ x))) ^ (glenPConj P.n)) P.Ω volume)
    (hint_sD : IntegrableOn (fun x => matInner (σ x) (strainRate3 P.uD_hat x)) P.Ω volume)
    (hint_psi : Integrable (fun x => (P.C x / (P.m + 1)) * (norm3 (P.ut u x)) ^ (P.m + 1)) P.μb)
    (hint_psiS : Integrable (fun x => (P.m / (P.m + 1)) * (P.C x) ^ (-(1 / P.m)) * (norm3 (τb x)) ^ (1 + 1 / P.m)) P.μb)
    (hint_tD : Integrable (fun x => dot3 (τb x) (P.ut P.uD_hat x)) P.μb) :
    P.Jdual σ τb ≤ P.J u := by
  set v : Vec3 → Vec3 := fun x i => u x i - P.uD_hat x i
  have hv_mem : v ∈ P.V₀ := hu
  have hC0 := hadm.2.1
  have hvw := hadm.2.2
  obtain ⟨hint_sv, hint_tv, hv_eq⟩ := hvw v hv_mem
  have hu_eq : u = fun x i => (1 : ℝ) * v x i + P.uD_hat x i := by
    ext x i; simp [v]
  have hB_eq : P.Bfunc σ τb P.uD_hat =
      (∫ x in P.Ω, matInner (σ x) (strainRate3 u x)) - P.L u -
      ∫ x, dot3 (τb x) (P.ut u x) ∂P.μb :=
    (prop1_Bfunc_ext_indep P hadm hu P.huD_diff hint_sD hint_tD).symm
  have hint_su : IntegrableOn (fun x => matInner (σ x) (strainRate3 u x)) P.Ω volume := by
    have hsum := hint_sv.add hint_sD
    refine hsum.congr_fun (fun x hx => ?_) P.hΩ_meas
    have hsr : strainRate3 u x = strainRate3 v x + strainRate3 P.uD_hat x := by
      have := strainRate3_add (P.hV₀_diff v hv_mem x hx) (P.huD_diff x hx)
      have heq : (fun y i => v y i + P.uD_hat y i) = u := by ext y i; simp [v]
      rw [heq] at this; exact this
    simp [hsr, matInner_add_right]
  have hint_tu : Integrable (fun x => dot3 (τb x) (P.ut u x)) P.μb := by
    have hsum := hint_tv.add hint_tD
    refine hsum.congr (Filter.Eventually.of_forall fun x => ?_)
    have hut : ∀ i, P.ut u x i = P.ut v x i + P.ut P.uD_hat x i := by
      intro i
      have := P.hut_linear 1 v P.uD_hat x i
      rw [one_mul, ← hu_eq] at this; exact this
    simp only [Pi.add_apply, dot3, hut 0, hut 1, hut 2]; ring
  have hbulk : ∫ x in P.Ω, matInner (σ x) (strainRate3 u x) ≤
      bulkPhi P.Ω P.B P.n u + bulkPhiStar P.Ω P.A P.n σ := by
    unfold bulkPhi bulkPhiStar
    rw [← integral_add hint_phi hint_phiS]
    refine setIntegral_mono_on hint_su (hint_phi.add hint_phiS) P.hΩ_meas fun x hx => ?_
    have hdiv_u : divVec3 u x = 0 := by
      have h1 := divVec3_add (P.hV₀_diff v hv_mem x hx) (P.huD_diff x hx)
      have heq : (fun y i => v y i + P.uD_hat y i) = u := by ext y i; simp [v]
      rw [heq, P.hV₀_div v hv_mem x hx, P.huD_div x hx, add_zero] at h1
      exact h1
    have htr : (strainRate3 u x).trace = 0 := by rw [strainRate3_trace_eq_divVec3, hdiv_u]
    rw [← matInner_dev_eq (σ x) (strainRate3 u x) htr]
    have hy := pointwise_glen_young_fenchel P.hn (P.hB_pos x hx) (P.hA_eq x hx)
      (dev (σ x)) (strainRate3 u x)
    exact le_trans hy.1 hy.2
  have hbasal_neg : -(∫ x, dot3 (τb x) (P.ut u x) ∂P.μb) ≤
      basalPsi P.μb P.C P.m P.ut u + basalPsiStar P.μb P.C P.m τb := by
    have hneg : -(∫ x, dot3 (τb x) (P.ut u x) ∂P.μb) =
        ∫ x, dot3 (fun i => -τb x i) (P.ut u x) ∂P.μb := by
      rw [← integral_neg]
      congr 1; ext x; unfold dot3; ring
    have hint_neg : Integrable (fun x => dot3 (fun i => -τb x i) (P.ut u x)) P.μb := by
      refine hint_tu.neg.congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [Pi.neg_apply, dot3]; ring
    rw [hneg]
    unfold basalPsi basalPsiStar
    rw [← integral_add hint_psi hint_psiS]
    refine integral_mono hint_neg (hint_psi.add hint_psiS) fun x => ?_
    have h1 := pointwise_basal_young P.hm_pos (P.hC_nonneg x) (fun i => -τb x i) (P.ut u x)
      (fun hc => by ext i; simp [hC0 x hc])
    have hnorm : norm3 (fun i => -τb x i) = norm3 (τb x) := by
      have : (fun i => -τb x i) = fun i => (-1 : ℝ) * τb x i := by ext i; ring
      rw [this, norm3_smul]; norm_num
    rw [hnorm] at h1
    exact h1
  unfold GlenStokesProblem.Jdual GlenStokesProblem.J
  rw [hB_eq]
  linarith

/-- Helper: elementary 1D calculus lemma for `p`-homogeneous minimization on `[0, ∞)`.
If `a ≥ 0`, `p > 1`, and `t^p * a - t * b ≥ a - b` for all `t ≥ 0`, then `p * a = b`. -/
lemma homogeneous_euler_stationarity {p a b : ℝ} (_hp : 1 < p)
    (hmin : ∀ t : ℝ, 0 ≤ t → a - b ≤ t ^ p * a - t * b) :
    p * a = b := by
  have hf_deriv : HasDerivAt (fun t : ℝ => t ^ p * a - t * b) (p * a - b) 1 := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ p) (p * (1 : ℝ) ^ (p - 1)) 1 :=
      Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
    rw [Real.one_rpow, mul_one] at h1
    have h2 : HasDerivAt (fun t : ℝ => t ^ p * a) (p * a) 1 := by
      simpa using h1.mul_const a
    have h3 : HasDerivAt (fun t : ℝ => t * b) b 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const b
    exact h2.sub h3
  have hloc : IsLocalMin (fun t : ℝ => t ^ p * a - t * b) 1 := by
    refine Filter.eventually_of_mem (Ioi_mem_nhds zero_lt_one) fun t ht => ?_
    have h1 := hmin t (le_of_lt ht)
    simpa [Real.one_rpow] using h1
  have hzero : p * a - b = 0 := hloc.hasDerivAt_eq_zero hf_deriv
  linarith

/-- Proposition 1 Claim 2 (Homogeneous gravitational/traction power enclosure, Eqs. (10)–(11)):
When `uD_hat = 0` and either `Ψ_b ≡ 0` (`C ≡ 0`) or `m = 1/n`, the minimizer `u* ∈ V₀` satisfies
`P* = L(u*) = p (Φ(u*) + Ψ_b(u*))`, `J(u*) = -P* / (n + 1)`, and for every `u ∈ V₀` and
`(σ, τ_b) ∈ Σ_adm`:
`(n+1)(L(u) - Φ(u) - Ψ_b(u)) ≤ P* ≤ (n+1)(Φ*(dev σ) + Ψ_b*(τ_b))`,
and when `Φ(u) + Ψ_b(u) > 0` and `L(u) ≥ 0`, `L(u)^(n+1) / (p (Φ(u) + Ψ_b(u)))^n ≤ P*`. -/
theorem prop1_claim2_power_enclosure (P : GlenStokesProblem)
    (huD0 : P.uD_hat = fun _ _ => 0)
    (hHom : (∀ x, P.C x = 0) ∨ P.m = 1 / P.n)
    {uStar : Vec3 → Vec3} (huStar_mem : uStar ∈ P.V₀)
    (huStar_min : ∀ u ∈ P.V₀, P.J uStar ≤ P.J u) :
    let Pstar := P.L uStar
    (Pstar = glenP P.n * (bulkPhi P.Ω P.B P.n uStar + basalPsi P.μb P.C P.m P.ut uStar)) ∧
    (P.J uStar = -(Pstar / (P.n + 1))) ∧
    (∀ u ∈ P.V₀, (P.n + 1) * (P.L u - bulkPhi P.Ω P.B P.n u - basalPsi P.μb P.C P.m P.ut u) ≤ Pstar) ∧
    (∀ u ∈ P.V₀, 0 < bulkPhi P.Ω P.B P.n u + basalPsi P.μb P.C P.m P.ut u → 0 ≤ P.L u →
      (P.L u) ^ (P.n + 1) / (glenP P.n * (bulkPhi P.Ω P.B P.n u + basalPsi P.μb P.C P.m P.ut u)) ^ P.n ≤ Pstar) ∧
    (∀ (σ : Vec3 → Mat3) (τb : Vec3 → Vec3), P.IsStaticallyAdmissible σ τb →
      IntegrableOn (fun x => (2 * P.B x / glenP P.n) * (epsEff (strainRate3 uStar x)) ^ (glenP P.n)) P.Ω volume →
      IntegrableOn (fun x => (2 * P.A x / glenPConj P.n) * (tauEff (dev (σ x))) ^ (glenPConj P.n)) P.Ω volume →
      Integrable (fun x => (P.C x / (P.m + 1)) * (norm3 (P.ut uStar x)) ^ (P.m + 1)) P.μb →
      Integrable (fun x => (P.m / (P.m + 1)) * (P.C x) ^ (-(1 / P.m)) * (norm3 (τb x)) ^ (1 + 1 / P.m)) P.μb →
      Pstar ≤ (P.n + 1) * (bulkPhiStar P.Ω P.A P.n σ + basalPsiStar P.μb P.C P.m τb)) := by
  have hn1 : (0 : ℝ) < P.n + 1 := by linarith [P.hn]
  have hp_gt : 1 < glenP P.n := glenP_gt_one P.hn
  have hPsi_scale : ∀ (t : ℝ) (u : Vec3 → Vec3), 0 ≤ t →
      basalPsi P.μb P.C P.m P.ut (fun y i => t * u y i) =
        t ^ (glenP P.n) * basalPsi P.μb P.C P.m P.ut u := by
    intro t u ht
    rcases hHom with hC0 | hm_eq
    · have hz1 : basalPsi P.μb P.C P.m P.ut (fun y i => t * u y i) = 0 := by
        unfold basalPsi; simp [hC0]
      have hz2 : basalPsi P.μb P.C P.m P.ut u = 0 := by
        unfold basalPsi; simp [hC0]
      rw [hz1, hz2, mul_zero]
    · rw [basalPsi_smul P ht u, hm_eq]
      unfold glenP; rw [add_comm]
  have hL_scale : ∀ (t : ℝ) (u : Vec3 → Vec3),
      P.L (fun y i => t * u y i) = t * P.L u := by
    intro t u
    have h0 : P.L (fun _ _ => 0) = 0 := by
      have h1 := P.hL_linear 1 (fun _ _ => 0) (fun _ _ => 0)
      simp only [one_mul, add_zero] at h1; linarith
    have h1 := P.hL_linear t u (fun _ _ => 0)
    simp only [add_zero, h0] at h1; exact h1
  have hJ_scale : ∀ (t : ℝ) (u : Vec3 → Vec3), u ∈ P.V₀ → 0 ≤ t →
      P.J (fun y i => t * u y i) =
        t ^ (glenP P.n) * (bulkPhi P.Ω P.B P.n u + basalPsi P.μb P.C P.m P.ut u) - t * P.L u := by
    intro t u hu ht
    unfold GlenStokesProblem.J
    rw [bulkPhi_smul P.hΩ_meas ht (P.hV₀_diff u hu), hPsi_scale t u ht, hL_scale t u]
    ring
  have heuler : glenP P.n * (bulkPhi P.Ω P.B P.n uStar + basalPsi P.μb P.C P.m P.ut uStar) =
      P.L uStar := by
    refine homogeneous_euler_stationarity hp_gt fun t ht => ?_
    have htu := P.hV₀_smul t uStar huStar_mem
    have hle := huStar_min _ htu
    rw [hJ_scale t uStar huStar_mem ht] at hle
    exact hle
  have hJstar : P.J uStar = -(P.L uStar / (P.n + 1)) := by
    unfold GlenStokesProblem.J
    have h1 : bulkPhi P.Ω P.B P.n uStar + basalPsi P.μb P.C P.m P.ut uStar =
        P.L uStar / glenP P.n := by
      have hp0 : glenP P.n ≠ 0 := ne_of_gt (glenP_pos P.hn)
      field_simp; linarith
    rw [h1]
    have hn0 : P.n ≠ 0 := by linarith [P.hn]
    have hn1_ne : P.n + 1 ≠ 0 := ne_of_gt hn1
    unfold glenP
    field_simp
    ring
  refine ⟨heuler.symm, hJstar, ?_, ?_, ?_⟩
  · intro u hu
    have hle := huStar_min u hu
    rw [hJstar] at hle
    unfold GlenStokesProblem.J at hle
    have : -(P.L uStar) ≤ (P.n + 1) * (bulkPhi P.Ω P.B P.n u + basalPsi P.μb P.C P.m P.ut u - P.L u) := by
      have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hn1)
      have hne : P.n + 1 ≠ 0 := ne_of_gt hn1
      field_simp at hmul
      linarith
    linarith
  · intro u hu hpos hLnn
    set E := bulkPhi P.Ω P.B P.n u + basalPsi P.μb P.C P.m P.ut u
    by_cases hL0 : P.L u = 0
    · rw [hL0, Real.zero_rpow (ne_of_gt hn1), zero_div]
      have hmin0 : P.J uStar ≤ P.J (fun _ _ => 0) := huStar_min _ P.hV₀_zero
      have hJ0 : P.J (fun _ _ => 0) = 0 := by
        have := hJ_scale 0 u hu (le_refl 0)
        simp only [zero_mul, Real.zero_rpow (ne_of_gt (glenP_pos P.hn)), sub_zero] at this
        exact this
      rw [hJstar, hJ0] at hmin0
      have hmul := mul_le_mul_of_nonneg_left hmin0 (le_of_lt hn1)
      have hne : P.n + 1 ≠ 0 := ne_of_gt hn1
      field_simp at hmul; linarith
    · have hLpos : 0 < P.L u := lt_of_le_of_ne hLnn (Ne.symm hL0)
      have hp0 : 0 < glenP P.n := glenP_pos P.hn
      have hn0 : 0 < P.n := by linarith [P.hn]
      set lam := (P.L u / (glenP P.n * E)) ^ P.n
      have hlam_pos : 0 < lam := Real.rpow_pos_of_pos (div_pos hLpos (mul_pos hp0 hpos)) _
      have hmin := huStar_min _ (P.hV₀_smul lam u hu)
      rw [hJstar, hJ_scale lam u hu (le_of_lt hlam_pos)] at hmin
      have hlam_p : lam ^ (glenP P.n) = lam * (P.L u / (glenP P.n * E)) := by
        unfold lam
        rw [← Real.rpow_mul (le_of_lt (div_pos hLpos (mul_pos hp0 hpos)))]
        have hexp : P.n * glenP P.n = P.n + 1 := by
          unfold glenP; have : P.n ≠ 0 := ne_of_gt hn0; field_simp
        rw [hexp, Real.rpow_add_one (ne_of_gt (div_pos hLpos (mul_pos hp0 hpos)))]
      have hval : lam ^ (glenP P.n) * E - lam * P.L u = -(lam * P.L u / (P.n + 1)) := by
        rw [hlam_p]
        have hEne : E ≠ 0 := ne_of_gt hpos
        have hpne : glenP P.n ≠ 0 := ne_of_gt hp0
        have hn0_ne : P.n ≠ 0 := ne_of_gt hn0
        have hn1_ne : P.n + 1 ≠ 0 := ne_of_gt hn1
        unfold glenP at *
        field_simp
        ring
      rw [hval] at hmin
      have hle2 : lam * P.L u ≤ P.L uStar := by
        have hmul := mul_le_mul_of_nonneg_left hmin (le_of_lt hn1)
        have hne : P.n + 1 ≠ 0 := ne_of_gt hn1
        field_simp at hmul; linarith
      have hlam_eq : lam * P.L u = (P.L u) ^ (P.n + 1) / (glenP P.n * E) ^ P.n := by
        unfold lam
        rw [Real.div_rpow (le_of_lt hLpos) (le_of_lt (mul_pos hp0 hpos))]
        rw [div_mul_eq_mul_div, ← Real.rpow_add_one (ne_of_gt hLpos)]
      rw [← hlam_eq]; exact hle2
  · intro σ τb hadm hint_phi hint_phiS hint_psi hint_psiS
    have hu_V : uStar ∈ P.V := by
      show (fun x i => uStar x i - P.uD_hat x i) ∈ P.V₀
      have : (fun x i => uStar x i - P.uD_hat x i) = uStar := by ext x i; simp [huD0]
      rw [this]; exact huStar_mem
    have hsr0 : ∀ x, strainRate3 P.uD_hat x = 0 := by
      intro x; ext i j
      simp [huD0, strainRate3, symGrad, jac3, partial3]
    have hut0 : ∀ x, P.ut P.uD_hat x = fun _ => 0 := by
      intro x; ext i
      have hz := P.hut_linear 1 (fun _ _ => 0) (fun _ _ => 0) x i
      simp only [one_mul, add_zero] at hz
      rw [huD0]; linarith
    have hint_sD : IntegrableOn (fun x => matInner (σ x) (strainRate3 P.uD_hat x)) P.Ω volume := by
      have : (fun x => matInner (σ x) (strainRate3 P.uD_hat x)) = fun _ => 0 := by
        ext x; simp [hsr0 x, matInner]
      rw [this]; exact integrableOn_zero
    have hint_tD : Integrable (fun x => dot3 (τb x) (P.ut P.uD_hat x)) P.μb := by
      have : (fun x => dot3 (τb x) (P.ut P.uD_hat x)) = fun _ => 0 := by
        ext x; simp [hut0 x, dot3]
      rw [this]; exact integrable_zero _ _ _
    have hwd := prop1_weak_duality P hu_V hadm hint_phi hint_phiS hint_sD hint_psi hint_psiS hint_tD
    have hB0 : P.Bfunc σ τb P.uD_hat = 0 := by
      unfold GlenStokesProblem.Bfunc
      have h1 : (fun x => matInner (σ x) (strainRate3 P.uD_hat x)) = fun _ => 0 := by
        ext x; simp [hsr0 x, matInner]
      have h2 : (fun x => dot3 (τb x) (P.ut P.uD_hat x)) = fun _ => 0 := by
        ext x; simp [hut0 x, dot3]
      have h3 : P.L P.uD_hat = 0 := by
        rw [huD0]
        have := P.hL_linear 1 (fun _ _ => 0) (fun _ _ => 0)
        simp only [one_mul, add_zero] at this; linarith
      simp [h1, h2, h3]
    unfold GlenStokesProblem.Jdual at hwd
    rw [hB0, hJstar] at hwd
    have hmul := mul_le_mul_of_nonneg_left hwd (le_of_lt hn1)
    have hne : P.n + 1 ≠ 0 := ne_of_gt hn1
    field_simp at hmul; linarith

/-- Proposition 1 Claim 3 (Linear resistance / inhomogeneous essential-data enclosure, Eqs. (12)–(14)):
For pure resistance (`L = 0`, `C = 0`, `V_U = U u₁ + V₀`, `U ≥ 0`), minimizer `u* ∈ V_U`,
`F* = D(u*)/U` (for `U > 0`, `0` for `U = 0`):
1. `F* U ≤ D(u)` for every `u ∈ V_U` (Eq. (12));
2. `U^(n+1) ≤ (F* U)^n ∫_Ω 2 A τₑ(dev σ₁)^(n+1)` for every homogeneous-virtual-work unit-normalized
   stress `σ₁` (Eq. (13));
3. Ratio bounds `(U / ∫_Ω 2 A τₑ(dev σ₁)^(n+1))^(1/n) ≤ F* ≤ (1/U) D(u)` when `U > 0` and the
   dual integral is positive (Eq. (14)). -/
theorem prop1_claim3_resistance_enclosure
    {Ω : Set Vec3} (hΩ : MeasurableSet Ω) {n U : ℝ} (hn : 1 ≤ n) (hU : 0 ≤ U)
    {B A : Vec3 → ℝ} (hB_pos : ∀ x ∈ Ω, 0 < B x) (hA_eq : ∀ x ∈ Ω, A x = (B x) ^ (-n))
    {V₀ : Set (Vec3 → Vec3)}
    (hV₀_div : ∀ v ∈ V₀, ∀ x ∈ Ω, divVec3 v x = 0)
    (hV₀_diff : ∀ v ∈ V₀, ∀ x ∈ Ω, ∀ i j,
      DifferentiableAt ℝ (fun t => v (Function.update x j t) i) (x j))
    {u₁ uStar : Vec3 → Vec3}
    (hu₁_div : ∀ x ∈ Ω, divVec3 u₁ x = 0)
    (hu₁_diff : ∀ x ∈ Ω, ∀ i j,
      DifferentiableAt ℝ (fun t => u₁ (Function.update x j t) i) (x j))
    (huStar_mem : (fun x i => uStar x i - U * u₁ x i) ∈ V₀)
    (huStar_min : ∀ u, (fun x i => u x i - U * u₁ x i) ∈ V₀ →
      bulkPhi Ω B n uStar ≤ bulkPhi Ω B n u)
    (hDstar_nn : 0 ≤ bulkDiss Ω B n uStar) :
    let Fstar := if U = 0 then 0 else bulkDiss Ω B n uStar / U
    (∀ u, (fun x i => u x i - U * u₁ x i) ∈ V₀ → Fstar * U ≤ bulkDiss Ω B n u) ∧
    (∀ σ₁ : Vec3 → Mat3,
      (∀ v ∈ V₀, IntegrableOn (fun x => matInner (σ₁ x) (strainRate3 v x)) Ω volume ∧
        (∫ x in Ω, matInner (σ₁ x) (strainRate3 v x)) = 0) →
      IntegrableOn (fun x => matInner (σ₁ x) (strainRate3 u₁ x)) Ω volume →
      (∫ x in Ω, matInner (σ₁ x) (strainRate3 u₁ x)) = 1 →
      IntegrableOn (fun x => 2 * A x * (tauEff (dev (σ₁ x))) ^ (n + 1)) Ω volume →
      IntegrableOn (fun x => 2 * B x * (epsEff (strainRate3 uStar x)) ^ (glenP n)) Ω volume →
      U ^ (n + 1) ≤ (Fstar * U) ^ n * (∫ x in Ω, 2 * A x * (tauEff (dev (σ₁ x))) ^ (n + 1))) ∧
    (0 < U → ∀ u, (fun x i => u x i - U * u₁ x i) ∈ V₀ →
      ∀ σ₁ : Vec3 → Mat3,
        (∀ v ∈ V₀, IntegrableOn (fun x => matInner (σ₁ x) (strainRate3 v x)) Ω volume ∧
          (∫ x in Ω, matInner (σ₁ x) (strainRate3 v x)) = 0) →
        IntegrableOn (fun x => matInner (σ₁ x) (strainRate3 u₁ x)) Ω volume →
        (∫ x in Ω, matInner (σ₁ x) (strainRate3 u₁ x)) = 1 →
        IntegrableOn (fun x => 2 * A x * (tauEff (dev (σ₁ x))) ^ (n + 1)) Ω volume →
        IntegrableOn (fun x => 2 * B x * (epsEff (strainRate3 uStar x)) ^ (glenP n)) Ω volume →
        0 < (∫ x in Ω, 2 * A x * (tauEff (dev (σ₁ x))) ^ (n + 1)) →
        (U / (∫ x in Ω, 2 * A x * (tauEff (dev (σ₁ x))) ^ (n + 1))) ^ (1 / n) ≤ Fstar ∧
        Fstar ≤ (1 / U) * bulkDiss Ω B n u) := by
  have hp_pos : 0 < glenP n := glenP_pos hn
  have hFU : (if U = 0 then (0 : ℝ) else bulkDiss Ω B n uStar / U) * U =
      if U = 0 then 0 else bulkDiss Ω B n uStar := by
    by_cases h0 : U = 0
    · simp [h0]
    · simp [h0, div_mul_cancel₀ _ h0]
  have h1 : ∀ u, (fun x i => u x i - U * u₁ x i) ∈ V₀ →
      (if U = 0 then (0 : ℝ) else bulkDiss Ω B n uStar / U) * U ≤ bulkDiss Ω B n u := by
    intro u hu
    rw [hFU]
    by_cases h0 : U = 0
    · simp only [h0, ↓reduceIte]
      unfold bulkDiss
      refine setIntegral_nonneg hΩ fun x hx => ?_
      have hB := le_of_lt (hB_pos x hx)
      have hE := Real.rpow_nonneg (epsEff_nonneg (strainRate3 u x)) (glenP n)
      positivity
    · simp only [h0, ↓reduceIte]
      rw [bulkDiss_eq_glenP_mul_bulkPhi Ω B hn uStar, bulkDiss_eq_glenP_mul_bulkPhi Ω B hn u]
      exact mul_le_mul_of_nonneg_left (huStar_min u hu) (le_of_lt hp_pos)
  have h2 : ∀ σ₁ : Vec3 → Mat3,
      (∀ v ∈ V₀, IntegrableOn (fun x => matInner (σ₁ x) (strainRate3 v x)) Ω volume ∧
        (∫ x in Ω, matInner (σ₁ x) (strainRate3 v x)) = 0) →
      IntegrableOn (fun x => matInner (σ₁ x) (strainRate3 u₁ x)) Ω volume →
      (∫ x in Ω, matInner (σ₁ x) (strainRate3 u₁ x)) = 1 →
      IntegrableOn (fun x => 2 * A x * (tauEff (dev (σ₁ x))) ^ (n + 1)) Ω volume →
      IntegrableOn (fun x => 2 * B x * (epsEff (strainRate3 uStar x)) ^ (glenP n)) Ω volume →
      U ^ (n + 1) ≤ ((if U = 0 then (0 : ℝ) else bulkDiss Ω B n uStar / U) * U) ^ n *
        (∫ x in Ω, 2 * A x * (tauEff (dev (σ₁ x))) ^ (n + 1)) := by
    intro σ₁ hvw hint_u1 hnorm hint_dual hint_primal
    rw [hFU]
    by_cases hU0 : U = 0
    · subst hU0
      have hn1_ne : (n + 1 : ℝ) ≠ 0 := by linarith
      simp only [↓reduceIte, Real.zero_rpow hn1_ne]
      have hnn : 0 ≤ (0 : ℝ) ^ n * (∫ x in Ω, 2 * A x * (tauEff (dev (σ₁ x))) ^ (n + 1)) := by
        have hI : 0 ≤ ∫ x in Ω, 2 * A x * (tauEff (dev (σ₁ x))) ^ (n + 1) := by
          refine setIntegral_nonneg hΩ fun x hx => ?_
          have hA : 0 < A x := by rw [hA_eq x hx]; exact Real.rpow_pos_of_pos (hB_pos x hx) _
          have hT := Real.rpow_nonneg (tauEff_nonneg (dev (σ₁ x))) (n + 1)
          positivity
        have h0n : (0 : ℝ) ≤ (0 : ℝ) ^ n := Real.rpow_nonneg (le_refl 0) _
        exact mul_nonneg h0n hI
      exact hnn
    · simp only [hU0, ↓reduceIte]
      have hUpos : 0 < U := lt_of_le_of_ne hU (Ne.symm hU0)
      set v : Vec3 → Vec3 := fun x i => uStar x i - U * u₁ x i
      obtain ⟨hint_sv, hv0⟩ := hvw v huStar_mem
      have hUu1_diff : ∀ x ∈ Ω, ∀ i j,
          DifferentiableAt ℝ (fun t => U * u₁ (Function.update x j t) i) (x j) :=
        fun x hx i j => (hu₁_diff x hx i j).const_mul U
      have hint_suStar : IntegrableOn (fun x => matInner (σ₁ x) (strainRate3 uStar x)) Ω volume := by
        have hsm : IntegrableOn (fun x => U * matInner (σ₁ x) (strainRate3 u₁ x)) Ω volume :=
          hint_u1.const_mul U
        refine (hint_sv.add hsm).congr_fun (fun x hx => ?_) hΩ
        have hsr : strainRate3 uStar x = strainRate3 v x + U • strainRate3 u₁ x := by
          have h1 := strainRate3_add (v := fun y i => U * u₁ y i) (hV₀_diff v huStar_mem x hx) (hUu1_diff x hx)
          have h2 := strainRate3_smul (c := U) (hu₁_diff x hx)
          have heq : (fun y i => v y i + U * u₁ y i) = uStar := by ext y i; simp [v]
          rw [heq, h2] at h1; exact h1
        simp [hsr, matInner_add_right, matInner_smul_right]
      have hU_eq : U = ∫ x in Ω, matInner (σ₁ x) (strainRate3 uStar x) := by
        have hsm : IntegrableOn (fun x => U * matInner (σ₁ x) (strainRate3 u₁ x)) Ω volume :=
          hint_u1.const_mul U
        have hadd := integral_add hint_sv hsm
        have hcongr : (∫ x in Ω, matInner (σ₁ x) (strainRate3 uStar x)) =
            ∫ x in Ω, (matInner (σ₁ x) (strainRate3 v x) + U * matInner (σ₁ x) (strainRate3 u₁ x)) := by
          refine setIntegral_congr_fun hΩ fun x hx => ?_
          have hsr : strainRate3 uStar x = strainRate3 v x + U • strainRate3 u₁ x := by
            have h1 := strainRate3_add (v := fun y i => U * u₁ y i) (hV₀_diff v huStar_mem x hx) (hUu1_diff x hx)
            have h2 := strainRate3_smul (c := U) (hu₁_diff x hx)
            have heq : (fun y i => v y i + U * u₁ y i) = uStar := by ext y i; simp [v]
            rw [heq, h2] at h1; exact h1
          rw [hsr, matInner_add_right, matInner_smul_right]
        rw [hcongr, hadd, hv0, zero_add, integral_const_mul, hnorm, mul_one]
      set I_dual := ∫ x in Ω, 2 * A x * (tauEff (dev (σ₁ x))) ^ (n + 1)
      set D_star := bulkDiss Ω B n uStar
      have hI_nn : 0 ≤ I_dual := by
        refine setIntegral_nonneg hΩ fun x hx => ?_
        have hA : 0 < A x := by rw [hA_eq x hx]; exact Real.rpow_pos_of_pos (hB_pos x hx) _
        have hT := Real.rpow_nonneg (tauEff_nonneg (dev (σ₁ x))) (n + 1)
        positivity
      have hscale_bound : ∀ t : ℝ, 0 < t →
          t * U ≤ D_star / glenP n + t ^ (n + 1) * I_dual / (n + 1) := by
        intro t ht
        have htU : t * U = ∫ x in Ω, matInner (t • σ₁ x) (strainRate3 uStar x) := by
          rw [hU_eq, ← integral_const_mul]
          refine setIntegral_congr_fun hΩ fun x _ => ?_
          rw [matInner_smul_left]
        rw [htU]
        have hD_eq : D_star / glenP n = bulkPhi Ω B n uStar := by
          dsimp only [D_star]
          rw [bulkDiss_eq_glenP_mul_bulkPhi Ω B hn uStar, mul_div_cancel_left₀ _ (ne_of_gt hp_pos)]
        have hI_eq : t ^ (n + 1) * I_dual / (n + 1) =
            ∫ x in Ω, (2 * A x / glenPConj n) * (tauEff (dev (t • σ₁ x))) ^ (glenPConj n) := by
          dsimp only [I_dual]; unfold glenPConj
          rw [← integral_const_mul, ← integral_div]
          refine setIntegral_congr_fun hΩ fun x _ => ?_
          have hdev : dev (t • σ₁ x) = t • dev (σ₁ x) := by
            unfold dev; ext i j
            simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]; ring
          rw [hdev, tauEff_smul, abs_of_pos ht, Real.mul_rpow (le_of_lt ht) (tauEff_nonneg _)]
          ring
        rw [hD_eq, hI_eq]
        have hint1 : IntegrableOn (fun x => matInner (t • σ₁ x) (strainRate3 uStar x)) Ω volume := by
          have : (fun x => matInner (t • σ₁ x) (strainRate3 uStar x)) =
              fun x => t * matInner (σ₁ x) (strainRate3 uStar x) := by
            ext x; exact matInner_smul_left t _ _
          rw [this]; exact hint_suStar.const_mul t
        have hint2 : IntegrableOn (fun x => (2 * B x / glenP n) * (epsEff (strainRate3 uStar x)) ^ (glenP n)) Ω volume := by
          have : (fun x => (2 * B x / glenP n) * (epsEff (strainRate3 uStar x)) ^ (glenP n)) =
              fun x => (1 / glenP n) * (2 * B x * (epsEff (strainRate3 uStar x)) ^ (glenP n)) := by
            ext x; ring
          rw [this]; exact hint_primal.const_mul _
        have hint3 : IntegrableOn (fun x => (2 * A x / glenPConj n) * (tauEff (dev (t • σ₁ x))) ^ (glenPConj n)) Ω volume := by
          have : (fun x => (2 * A x / glenPConj n) * (tauEff (dev (t • σ₁ x))) ^ (glenPConj n)) =
              fun x => (t ^ (n + 1) / (n + 1)) * (2 * A x * (tauEff (dev (σ₁ x))) ^ (n + 1)) := by
            ext x
            have hdev : dev (t • σ₁ x) = t • dev (σ₁ x) := by
              unfold dev; ext i j
              simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]; ring
            rw [hdev, tauEff_smul, abs_of_pos ht, Real.mul_rpow (le_of_lt ht) (tauEff_nonneg _)]
            unfold glenPConj; ring
          rw [this]; exact hint_dual.const_mul _
        unfold bulkPhi
        rw [← integral_add hint2 hint3]
        refine setIntegral_mono_on hint1 (hint2.add hint3) hΩ fun x hx => ?_
        have hdiv_u : divVec3 uStar x = 0 := by
          have h1 := divVec3_add (v := fun y i => U * u₁ y i) (hV₀_diff v huStar_mem x hx) (hUu1_diff x hx)
          have heq : (fun y i => v y i + U * u₁ y i) = uStar := by ext y i; simp [v]
          have hdiv_sm : divVec3 (fun y i => U * u₁ y i) x = 0 := by
            rw [divVec3_smul (hu₁_diff x hx), hu₁_div x hx, mul_zero]
          rw [heq, hV₀_div v huStar_mem x hx, hdiv_sm, add_zero] at h1
          exact h1
        have htr : (strainRate3 uStar x).trace = 0 := by rw [strainRate3_trace_eq_divVec3, hdiv_u]
        rw [← matInner_dev_eq (t • σ₁ x) (strainRate3 uStar x) htr]
        have hy := pointwise_glen_young_fenchel hn (hB_pos x hx) (hA_eq x hx)
          (dev (t • σ₁ x)) (strainRate3 uStar x)
        exact le_trans hy.1 hy.2
      by_cases hI0 : I_dual = 0
      · exfalso
        have h1 := hscale_bound ((D_star / glenP n + 1) / U) (div_pos (by positivity) hUpos)
        rw [hI0, mul_zero, zero_div, add_zero, div_mul_cancel₀ _ (ne_of_gt hUpos)] at h1
        linarith
      · have hIpos : 0 < I_dual := lt_of_le_of_ne hI_nn (Ne.symm hI0)
        set t0 := (U / I_dual) ^ (1 / n)
        have ht0 : 0 < t0 := Real.rpow_pos_of_pos (div_pos hUpos hIpos) _
        have hbd := hscale_bound t0 ht0
        have ht0_pow : t0 ^ (n + 1) = t0 * (U / I_dual) := by
          unfold t0
          rw [← Real.rpow_mul (le_of_lt (div_pos hUpos hIpos))]
          have hexp : 1 / n * (n + 1) = 1 / n + 1 := by
            have hn0 : n ≠ 0 := by linarith
            field_simp; ring
          rw [hexp, Real.rpow_add_one (ne_of_gt (div_pos hUpos hIpos))]
        rw [ht0_pow] at hbd
        have hsimp : t0 * (U / I_dual) * I_dual / (n + 1) = t0 * U / (n + 1) := by
          have hIne : I_dual ≠ 0 := ne_of_gt hIpos
          field_simp
        rw [hsimp] at hbd
        have hD_ge : t0 * U ≤ D_star := by
          have hsub : t0 * U * (1 - 1 / (n + 1)) = t0 * U - t0 * U / (n + 1) := by ring
          have h1 : t0 * U * (1 - 1 / (n + 1)) ≤ D_star / glenP n := by linarith
          have h2 : 1 - 1 / (n + 1) = 1 / glenP n := by
            unfold glenP
            have hn0 : n ≠ 0 := by linarith
            have hn1 : n + 1 ≠ 0 := by linarith
            field_simp; ring
          rw [h2] at h1
          have h3 := mul_le_mul_of_nonneg_left h1 (le_of_lt hp_pos)
          have hpne : glenP n ≠ 0 := ne_of_gt hp_pos
          field_simp at h3; linarith
        have hrpow := Real.rpow_le_rpow (mul_nonneg (le_of_lt ht0) (le_of_lt hUpos)) hD_ge (by linarith : (0 : ℝ) ≤ n)
        have hlhs : (t0 * U) ^ n = U ^ (n + 1) / I_dual := by
          rw [Real.mul_rpow (le_of_lt ht0) (le_of_lt hUpos)]
          unfold t0
          rw [← Real.rpow_mul (le_of_lt (div_pos hUpos hIpos)),
            one_div_mul_cancel (by linarith : n ≠ 0), Real.rpow_one,
            div_mul_eq_mul_div, mul_comm U (U ^ n), ← Real.rpow_add_one (ne_of_gt hUpos)]
        rw [hlhs] at hrpow
        exact (div_le_iff₀ hIpos).mp hrpow
  refine ⟨h1, h2, ?_⟩
  intro hUpos u hu σ₁ hvw hint_u1 hnorm hint_dual hint_primal hIpos
  have hU0 : U ≠ 0 := ne_of_gt hUpos
  set Fstar := if U = 0 then (0 : ℝ) else bulkDiss Ω B n uStar / U
  have hF_nn : 0 ≤ Fstar := by
    unfold Fstar; simp only [hU0, ↓reduceIte]; exact div_nonneg hDstar_nn (le_of_lt hUpos)
  refine ⟨?_, ?_⟩
  · have h2' := h2 σ₁ hvw hint_u1 hnorm hint_dual hint_primal
    have hpow : U / (∫ x in Ω, 2 * A x * (tauEff (dev (σ₁ x))) ^ (n + 1)) ≤ Fstar ^ n := by
      rw [div_le_iff₀ hIpos]
      have hmul : (Fstar * U) ^ n = Fstar ^ n * U ^ n :=
        Real.mul_rpow hF_nn (le_of_lt hUpos)
      rw [hmul, Real.rpow_add_one hU0] at h2'
      have hUn : 0 < U ^ n := Real.rpow_pos_of_pos hUpos n
      nlinarith
    have hle := Real.rpow_le_rpow (le_of_lt (div_pos hUpos hIpos)) hpow (by positivity : (0 : ℝ) ≤ 1 / n)
    rw [← Real.rpow_mul hF_nn, mul_one_div_cancel (by linarith : n ≠ 0), Real.rpow_one] at hle
    exact hle
  · have h1' := h1 u hu
    calc Fstar = (Fstar * U) / U := (mul_div_cancel_right₀ Fstar hU0).symm
      _ ≤ bulkDiss Ω B n u / U := div_le_div_of_nonneg_right h1' (le_of_lt hUpos)
      _ = (1 / U) * bulkDiss Ω B n u := by ring

end GlenStokesIceLaw
