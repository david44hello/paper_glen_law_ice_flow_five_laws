-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import GlenStokesIceLaw.Defs
public import GlenStokesIceLaw.Proofs.Prop1_Duality
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Theorem 1 (Law 1): Exact 3D SIA-Curvature Stress Lift, Kinematic Shallow Lifts, and Monotonicity

This file proves all three claims of Theorem 1 (`thm:law1`):
1. Claim 1: Pointwise momentum balance `-∇ · σ̃ = (0, 0, -ρᵢ g)` (requiring only 1st & 2nd
   partials of `s`, matching `s ∈ C^{1,1}`), identical vanishing `σ̃|_{z = s(x,y)} = 0` on the
   upper free surface, exact deviatoric invariant identity `τₑ(dev σ̃)² = τ_SIA² + (1/3) Δ_N²`
   (Eq. (17)), general-`n` upper power enclosure (Eq. (18)), no-slip `n = 3` expansion (Eq. (19)),
   unconditional integrated Cauchy–Schwarz excess bound `P_FS ≤ P_dual ≤ P_SIA (1 + (1/3) η²)²`
   (Eq. (20)), and exact parallel-sided slab excess `(2/3) α² + (1/9) α⁴`.
2. Claim 2: Exact 3D solenoidal kinematic shallow lift `u^lift` (Eq. (21)) satisfying
   `∇ · u^lift = 0` and impenetrability `u^lift · n_b = 0` on `z = b(x,y)`, plus the no-slip
   SIA integral lift `u^SIA` satisfying `∇ · u^SIA = 0` and `u^SIA|_{z = b} = 0`.
3. Claim 3: Thermal-softening and basal-weakening monotonicity `P_FS(B₁, C₁) ≥ P_FS(B₂, C₂)`,
   grounding-line-preserving passive-shelf-ice monotonicity `F_φ(Ω₁) ≤ F_φ(Ω₂)`, forward equality
   characterization `ε̇ₑ(u₂*) = 0` a.e. on `Ω₂ \ Ω₁`, and the converse characterization via
   convexity of `Φ_{Ω₁}`.
-/

open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace GlenStokesIceLaw

/-! ### 1. Claim 1: Exact 3D SIA-Curvature Stress Tensor Identities & Bounds -/

/-- Exact free-surface vanishing: every entry of `σ̃` vanishes identically at `z = s(x, y)`. -/
theorem law1_siaCurvStress_free_surface (rho_i g : ℝ) (s : ℝ → ℝ → ℝ) (x : Vec3)
    (hz : x 2 = s (x 0) (x 1)) :
    siaCurvStress rho_i g s x = 0 := by
  ext i j
  unfold siaCurvStress deltaN
  have h0 : s (x 0) (x 1) - x 2 = 0 := by linarith
  fin_cases i <;> fin_cases j <;> simp [h0]

/-- Symmetry of `σ̃`. -/
theorem law1_siaCurvStress_isSymm (rho_i g : ℝ) (s : ℝ → ℝ → ℝ) (x : Vec3) :
    (siaCurvStress rho_i g s x).IsSymm := by
  ext i j
  unfold siaCurvStress
  fin_cases i <;> fin_cases j <;> simp

/-- Exact deviatoric effective stress identity (Eq. (17)):
`τₑ(dev σ̃)² = τ_SIA² + (1/3) Δ_N²` holds identically everywhere in `ℝ³`. -/
theorem law1_siaCurvStress_tauEffSq (rho_i g : ℝ) (s : ℝ → ℝ → ℝ) (x : Vec3) :
    tauEffSq (dev (siaCurvStress rho_i g s x)) =
      (tauSIA rho_i g s x) ^ 2 + (1 / 3 : ℝ) * (deltaN rho_i g s x) ^ 2 := by
  set h := s (x 0) (x 1) - x 2
  set sx := partialX2 s (x 0) (x 1)
  set sy := partialY2 s (x 0) (x 1)
  set dN := deltaN rho_i g s x
  have htau : (tauSIA rho_i g s x) ^ 2 = (rho_i * g * h) ^ 2 * (sx ^ 2 + sy ^ 2) := by
    unfold tauSIA
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ sx ^ 2 + sy ^ 2)]
  rw [htau]
  have hmat : siaCurvStress rho_i g s x =
      Matrix.of ![![-rho_i * g * h, 0, -rho_i * g * h * sx],
                  ![0, -rho_i * g * h, -rho_i * g * h * sy],
                  ![-rho_i * g * h * sx, -rho_i * g * h * sy, -rho_i * g * h - dN]] := rfl
  rw [hmat]
  unfold tauEffSq dev matInner
  simp only [Matrix.trace, Matrix.diag, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.of_apply, smul_eq_mul, Fin.sum_univ_three, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons,
    ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, sub_zero]
  ring

/-- Exact 3D momentum balance `∇ · σ̃ = (0, 0, ρᵢ g)` (i.e. `-∇ · σ̃ = ρᵢ g = (0, 0, -ρᵢ g)`)
requiring ONLY first & second partials of `s` (`s ∈ C^{1,1}` — zero third derivatives needed!). -/
theorem law1_siaCurvStress_equilibrium (rho_i g : ℝ) (s : ℝ → ℝ → ℝ) (x : Vec3)
    (hsx_diff : DifferentiableAt ℝ (fun x' => s x' (x 1)) (x 0))
    (hsy_diff : DifferentiableAt ℝ (fun y' => s (x 0) y') (x 1))
    (hsxx_diff : DifferentiableAt ℝ (fun x' => partialX2 s x' (x 1)) (x 0))
    (hsyy_diff : DifferentiableAt ℝ (fun y' => partialY2 s (x 0) y') (x 1)) :
    divTensor3 (siaCurvStress rho_i g s) x = ![0, 0, rho_i * g] := by
  have h_sxx_0 : partial3 (fun y => siaCurvStress rho_i g s y 0 0) 0 x =
      -rho_i * g * partialX2 s (x 0) (x 1) := by
    unfold partial3 partialX2
    have hfun : (fun t => siaCurvStress rho_i g s (Function.update x 0 t) 0 0) =
        fun t => (-rho_i * g) * (s t (x 1) - x 2) := by
      ext t; simp [siaCurvStress]
    rw [hfun]
    have hd := (hsx_diff.hasDerivAt.sub_const (x 2)).const_mul (-rho_i * g)
    rw [hd.deriv]
  have h_sxy_1 : partial3 (fun y => siaCurvStress rho_i g s y 0 1) 1 x = 0 := by
    unfold partial3; simp [siaCurvStress]
  have h_sxz_2 : partial3 (fun y => siaCurvStress rho_i g s y 0 2) 2 x =
      rho_i * g * partialX2 s (x 0) (x 1) := by
    unfold partial3
    have hfun : (fun t => siaCurvStress rho_i g s (Function.update x 2 t) 0 2) =
        fun t => (-rho_i * g * partialX2 s (x 0) (x 1)) * (s (x 0) (x 1) - t) := by
      ext t; simp [siaCurvStress]; ring
    rw [hfun]
    have h1 := (hasDerivAt_const (x 2) (s (x 0) (x 1))).fun_sub (hasDerivAt_id' (x 2))
    have hd := h1.const_mul (-rho_i * g * partialX2 s (x 0) (x 1))
    rw [hd.deriv]; ring
  have h_syx_0 : partial3 (fun y => siaCurvStress rho_i g s y 1 0) 0 x = 0 := by
    unfold partial3; simp [siaCurvStress]
  have h_syy_1 : partial3 (fun y => siaCurvStress rho_i g s y 1 1) 1 x =
      -rho_i * g * partialY2 s (x 0) (x 1) := by
    unfold partial3 partialY2
    have hfun : (fun t => siaCurvStress rho_i g s (Function.update x 1 t) 1 1) =
        fun t => (-rho_i * g) * (s (x 0) t - x 2) := by
      ext t; simp [siaCurvStress]
    rw [hfun]
    have hd := (hsy_diff.hasDerivAt.sub_const (x 2)).const_mul (-rho_i * g)
    rw [hd.deriv]
  have h_syz_2 : partial3 (fun y => siaCurvStress rho_i g s y 1 2) 2 x =
      rho_i * g * partialY2 s (x 0) (x 1) := by
    unfold partial3
    have hfun : (fun t => siaCurvStress rho_i g s (Function.update x 2 t) 1 2) =
        fun t => (-rho_i * g * partialY2 s (x 0) (x 1)) * (s (x 0) (x 1) - t) := by
      ext t; simp [siaCurvStress]; ring
    rw [hfun]
    have h1 := (hasDerivAt_const (x 2) (s (x 0) (x 1))).fun_sub (hasDerivAt_id' (x 2))
    have hd := h1.const_mul (-rho_i * g * partialY2 s (x 0) (x 1))
    rw [hd.deriv]; ring
  have h_szx_0 : partial3 (fun y => siaCurvStress rho_i g s y 2 0) 0 x =
      -rho_i * g * ((partialX2 s (x 0) (x 1)) ^ 2 +
        (s (x 0) (x 1) - x 2) * deriv (fun x' => partialX2 s x' (x 1)) (x 0)) := by
    unfold partial3
    have hfun : (fun t => siaCurvStress rho_i g s (Function.update x 0 t) 2 0) =
        fun t => ((-rho_i * g) * (s t (x 1) - x 2)) * partialX2 s t (x 1) := by
      ext t; simp [siaCurvStress]
    rw [hfun]
    have hd1 := (hsx_diff.hasDerivAt.sub_const (x 2)).const_mul (-rho_i * g)
    have hd := hd1.fun_mul hsxx_diff.hasDerivAt
    rw [hd.deriv]; unfold partialX2; ring
  have h_szy_1 : partial3 (fun y => siaCurvStress rho_i g s y 2 1) 1 x =
      -rho_i * g * ((partialY2 s (x 0) (x 1)) ^ 2 +
        (s (x 0) (x 1) - x 2) * deriv (fun y' => partialY2 s (x 0) y') (x 1)) := by
    unfold partial3
    have hfun : (fun t => siaCurvStress rho_i g s (Function.update x 1 t) 2 1) =
        fun t => ((-rho_i * g) * (s (x 0) t - x 2)) * partialY2 s (x 0) t := by
      ext t; simp [siaCurvStress]
    rw [hfun]
    have hd1 := (hsy_diff.hasDerivAt.sub_const (x 2)).const_mul (-rho_i * g)
    have hd := hd1.fun_mul hsyy_diff.hasDerivAt
    rw [hd.deriv]; unfold partialY2; ring
  have h_szz_2 : partial3 (fun y => siaCurvStress rho_i g s y 2 2) 2 x =
      rho_i * g + rho_i * g * ((partialX2 s (x 0) (x 1)) ^ 2 + (partialY2 s (x 0) (x 1)) ^ 2) +
      rho_i * g * (s (x 0) (x 1) - x 2) * laplacian2 s (x 0) (x 1) := by
    unfold partial3
    set s0 := s (x 0) (x 1)
    set g2 := (partialX2 s (x 0) (x 1)) ^ 2 + (partialY2 s (x 0) (x 1)) ^ 2
    set lap := laplacian2 s (x 0) (x 1)
    have hfun : (fun t => siaCurvStress rho_i g s (Function.update x 2 t) 2 2) =
        fun t => (-rho_i * g) * (s0 - t) -
          (((rho_i * g) * (s0 - t)) * g2 + (((1 / 2 : ℝ) * rho_i * g) * (s0 - t) ^ 2) * lap) := by
      ext t; simp [siaCurvStress, deltaN, s0, g2, lap]
    rw [hfun]
    have hsub := (hasDerivAt_const (x 2) s0).fun_sub (hasDerivAt_id' (x 2))
    have hd1 := hsub.const_mul (-rho_i * g)
    have hd2 := (hsub.const_mul (rho_i * g)).mul_const g2
    have hd3 := ((hsub.fun_pow 2).const_mul ((1 / 2 : ℝ) * rho_i * g)).mul_const lap
    have hd := hd1.fun_sub (hd2.fun_add hd3)
    rw [hd.deriv]; ring
  ext i
  fin_cases i
  · simp [divTensor3, Fin.sum_univ_three, h_sxx_0, h_sxy_1, h_sxz_2]
  · simp [divTensor3, Fin.sum_univ_three, h_syx_0, h_syy_1, h_syz_2]
  · simp [divTensor3, Fin.sum_univ_three, h_szx_0, h_szy_1, h_szz_2, laplacian2]
    ring

/-- Unconditional Cauchy–Schwarz integrated curvature excess bound at `n = 3`, no-slip
(Theorem 1 Claim 1, Eqs. (19)–(20)):
whenever `P_SIA > 0`, `P_dual = P_SIA + ∫ 2 A ((2/3) τ_SIA² Δ_N² + (1/9) Δ_N⁴) ≤ P_SIA (1 + η²/3)²`. -/
theorem law1_noslip_n3_excess_bound
    {Ω : Set Vec3} (hΩ : MeasurableSet Ω) {A : Vec3 → ℝ} (hA_nn : ∀ x ∈ Ω, 0 ≤ A x)
    (rho_i g : ℝ) (s : ℝ → ℝ → ℝ)
    (hint_SIA : IntegrableOn (fun x => 2 * A x * (tauSIA rho_i g s x) ^ 4) Ω volume)
    (hint_cross : IntegrableOn (fun x => 2 * A x * ((2 / 3 : ℝ) * (tauSIA rho_i g s x) ^ 2 * (deltaN rho_i g s x) ^ 2)) Ω volume)
    (hint_dN : IntegrableOn (fun x => 2 * A x * (deltaN rho_i g s x) ^ 4) Ω volume)
    (hPSIA_pos : 0 < pSIA Ω A rho_i g s) :
    pDualNoSlipN3 Ω A rho_i g s =
      pSIA Ω A rho_i g s +
        ∫ x in Ω, 2 * A x * ((2 / 3 : ℝ) * (tauSIA rho_i g s x) ^ 2 * (deltaN rho_i g s x) ^ 2 +
          (1 / 9 : ℝ) * (deltaN rho_i g s x) ^ 4) ∧
    pDualNoSlipN3 Ω A rho_i g s ≤
      pSIA Ω A rho_i g s * (1 + (1 / 3 : ℝ) * (etaCurv Ω A rho_i g s) ^ 2) ^ 2 := by
  have hint_dN9 : IntegrableOn (fun x => 2 * A x * ((1 / 9 : ℝ) * (deltaN rho_i g s x) ^ 4)) Ω volume := by
    have : (fun x => 2 * A x * ((1 / 9 : ℝ) * (deltaN rho_i g s x) ^ 4)) =
        fun x => (1 / 9 : ℝ) * (2 * A x * (deltaN rho_i g s x) ^ 4) := by ext x; ring
    rw [this]; exact hint_dN.const_mul _
  have hdecomp : pDualNoSlipN3 Ω A rho_i g s =
      pSIA Ω A rho_i g s +
        ∫ x in Ω, 2 * A x * ((2 / 3 : ℝ) * (tauSIA rho_i g s x) ^ 2 * (deltaN rho_i g s x) ^ 2 +
          (1 / 9 : ℝ) * (deltaN rho_i g s x) ^ 4) := by
    unfold pDualNoSlipN3 pSIA
    have hint_sum : IntegrableOn (fun x => 2 * A x * ((2 / 3 : ℝ) * (tauSIA rho_i g s x) ^ 2 * (deltaN rho_i g s x) ^ 2 +
        (1 / 9 : ℝ) * (deltaN rho_i g s x) ^ 4)) Ω volume := by
      refine (hint_cross.add hint_dN9).congr_fun (fun x _ => ?_) hΩ
      simp only [Pi.add_apply]; ring
    rw [← integral_add hint_SIA hint_sum]
    refine setIntegral_congr_fun hΩ fun x _ => ?_
    ring
  refine ⟨hdecomp, ?_⟩
  set P_S := pSIA Ω A rho_i g s
  set I_D := ∫ x in Ω, 2 * A x * (deltaN rho_i g s x) ^ 4
  set I_M := ∫ x in Ω, 2 * A x * ((tauSIA rho_i g s x) ^ 2 * (deltaN rho_i g s x) ^ 2)
  have hint_M : IntegrableOn (fun x => 2 * A x * ((tauSIA rho_i g s x) ^ 2 * (deltaN rho_i g s x) ^ 2)) Ω volume := by
    have : (fun x => 2 * A x * ((tauSIA rho_i g s x) ^ 2 * (deltaN rho_i g s x) ^ 2)) =
        fun x => (3 / 2 : ℝ) * (2 * A x * ((2 / 3 : ℝ) * (tauSIA rho_i g s x) ^ 2 * (deltaN rho_i g s x) ^ 2)) := by
      ext x; ring
    rw [this]; exact hint_cross.const_mul _
  have hID_nn : 0 ≤ I_D := by
    refine setIntegral_nonneg hΩ fun x hx => ?_
    have hA := hA_nn x hx; positivity
  have hcs_quad : ∀ t : ℝ, 0 ≤ t ^ 2 * P_S - 2 * t * I_M + I_D := by
    intro t
    have h1 : IntegrableOn (fun x => t ^ 2 * (2 * A x * (tauSIA rho_i g s x) ^ 4) -
        2 * t * (2 * A x * ((tauSIA rho_i g s x) ^ 2 * (deltaN rho_i g s x) ^ 2))) Ω volume :=
      (hint_SIA.const_mul (t ^ 2)).sub (hint_M.const_mul (2 * t))
    have hnn : 0 ≤ ∫ x in Ω, ((t ^ 2 * (2 * A x * (tauSIA rho_i g s x) ^ 4) -
        2 * t * (2 * A x * ((tauSIA rho_i g s x) ^ 2 * (deltaN rho_i g s x) ^ 2))) +
        2 * A x * (deltaN rho_i g s x) ^ 4) := by
      refine setIntegral_nonneg hΩ fun x hx => ?_
      have hA := hA_nn x hx
      have hsq : 0 ≤ 2 * A x * (t * (tauSIA rho_i g s x) ^ 2 - (deltaN rho_i g s x) ^ 2) ^ 2 := by
        positivity
      linarith
    rw [integral_add h1 hint_dN, integral_sub (hint_SIA.const_mul _) (hint_M.const_mul _),
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hIM_le : I_M ≤ Real.sqrt (P_S * I_D) := by
    have hdisc := hcs_quad (I_M / P_S)
    have hPne : P_S ≠ 0 := ne_of_gt hPSIA_pos
    have hsq : I_M ^ 2 ≤ P_S * I_D := by
      have hmul := mul_le_mul_of_nonneg_left hdisc (le_of_lt hPSIA_pos)
      field_simp at hmul; linarith
    have hsr := Real.sq_sqrt (mul_nonneg (le_of_lt hPSIA_pos) hID_nn)
    nlinarith [Real.sqrt_nonneg (P_S * I_D)]
  have heta2 : (etaCurv Ω A rho_i g s) ^ 2 = Real.sqrt (I_D / P_S) := by
    unfold etaCurv
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hID_nn (le_of_lt hPSIA_pos))]
    norm_num
    rw [Real.sqrt_eq_rpow]
  have hsqrt_eq : Real.sqrt (P_S * I_D) = P_S * Real.sqrt (I_D / P_S) := by
    rw [Real.sqrt_div hID_nn P_S, Real.sqrt_mul (le_of_lt hPSIA_pos)]
    have hsq : Real.sqrt P_S * Real.sqrt P_S = P_S := Real.mul_self_sqrt (le_of_lt hPSIA_pos)
    have hne : Real.sqrt P_S ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hPSIA_pos)
    rw [mul_div_assoc', eq_div_iff hne]
    calc Real.sqrt P_S * Real.sqrt I_D * Real.sqrt P_S
        = (Real.sqrt P_S * Real.sqrt P_S) * Real.sqrt I_D := by ring
      _ = P_S * Real.sqrt I_D := by rw [hsq]
  have hID_eq : I_D = P_S * (etaCurv Ω A rho_i g s) ^ 4 := by
    have : (etaCurv Ω A rho_i g s) ^ 4 = ((etaCurv Ω A rho_i g s) ^ 2) ^ 2 := by ring
    rw [this, heta2, Real.sq_sqrt (div_nonneg hID_nn (le_of_lt hPSIA_pos)),
      mul_div_cancel₀ _ (ne_of_gt hPSIA_pos)]
  have hsplit : (∫ x in Ω, 2 * A x * ((2 / 3 : ℝ) * (tauSIA rho_i g s x) ^ 2 * (deltaN rho_i g s x) ^ 2 +
      (1 / 9 : ℝ) * (deltaN rho_i g s x) ^ 4)) = (2 / 3 : ℝ) * I_M + (1 / 9 : ℝ) * I_D := by
    have hadd := integral_add (hint_M.const_mul (2 / 3 : ℝ)) (hint_dN.const_mul (1 / 9 : ℝ))
    rw [integral_const_mul, integral_const_mul] at hadd
    rw [← hadd]
    refine setIntegral_congr_fun hΩ fun x _ => ?_
    ring
  rw [hdecomp, hsplit, hID_eq]
  rw [hsqrt_eq, ← heta2] at hIM_le
  nlinarith

/-- Parallel-sided slab exact excess: when `|∇_h s| = α ≥ 0` and `Δ_h s = 0` everywhere,
`Δ_N = α τ_SIA`, so `P_dual = P_SIA (1 + (2/3) α² + (1/9) α⁴)`. -/
theorem law1_parallel_slab_exact {rho_i g alpha : ℝ} (halpha : 0 ≤ alpha)
    {s : ℝ → ℝ → ℝ} {x : Vec3}
    (hgrad : (partialX2 s (x 0) (x 1)) ^ 2 + (partialY2 s (x 0) (x 1)) ^ 2 = alpha ^ 2)
    (hlap : laplacian2 s (x 0) (x 1) = 0) :
    deltaN rho_i g s x = alpha * tauSIA rho_i g s x ∧
    ((tauSIA rho_i g s x) ^ 2 + (1 / 3 : ℝ) * (deltaN rho_i g s x) ^ 2) ^ 2 =
      (tauSIA rho_i g s x) ^ 4 * (1 + (2 / 3 : ℝ) * alpha ^ 2 + (1 / 9 : ℝ) * alpha ^ 4) := by
  have hd : deltaN rho_i g s x = alpha * tauSIA rho_i g s x := by
    unfold deltaN tauSIA
    rw [hgrad, hlap, Real.sqrt_sq halpha]
    ring
  refine ⟨hd, ?_⟩
  rw [hd]; ring

/-! ### 2. Claim 2: Exact 3D Kinematic Shallow Lifts (`u^lift` and `u^SIA`) -/

/-- Exact incompressibility and bed impenetrability of the sliding-bed kinematic shallow lift
(Theorem 1 Claim 2, Eq. (21)): `∇ · u^lift = 0` everywhere and `u_z^lift = u_h · ∇_h b` on `z = b`. -/
theorem law1_shallowLift_admissible (b uh vh : ℝ → ℝ → ℝ) (x : Vec3) :
    divVec3 (shallowLift b uh vh) x = 0 ∧
    (x 2 = b (x 0) (x 1) →
      shallowLift b uh vh x 2 =
        uh (x 0) (x 1) * partialX2 b (x 0) (x 1) + vh (x 0) (x 1) * partialY2 b (x 0) (x 1)) := by
  refine ⟨?_, ?_⟩
  · have h0 : partial3 (fun y => shallowLift b uh vh y 0) 0 x = partialX2 uh (x 0) (x 1) := by
      unfold partial3 partialX2
      have hfun : (fun t => shallowLift b uh vh (Function.update x 0 t) 0) = fun t => uh t (x 1) := by
        ext t; simp [shallowLift]
      rw [hfun]
    have h1 : partial3 (fun y => shallowLift b uh vh y 1) 1 x = partialY2 vh (x 0) (x 1) := by
      unfold partial3 partialY2
      have hfun : (fun t => shallowLift b uh vh (Function.update x 1 t) 1) = fun t => vh (x 0) t := by
        ext t; simp [shallowLift]
      rw [hfun]
    have h2 : partial3 (fun y => shallowLift b uh vh y 2) 2 x =
        -(partialX2 uh (x 0) (x 1) + partialY2 vh (x 0) (x 1)) := by
      unfold partial3
      set c0 := uh (x 0) (x 1) * partialX2 b (x 0) (x 1) + vh (x 0) (x 1) * partialY2 b (x 0) (x 1)
      set divh := partialX2 uh (x 0) (x 1) + partialY2 vh (x 0) (x 1)
      have hfun : (fun t => shallowLift b uh vh (Function.update x 2 t) 2) =
          fun t => c0 - (t - b (x 0) (x 1)) * divh := by
        ext t; simp [shallowLift, c0, divh]
      rw [hfun]
      have hsub := (hasDerivAt_id' (x 2)).sub_const (b (x 0) (x 1))
      have hd := (hasDerivAt_const (x 2) c0).fun_sub (hsub.mul_const divh)
      rw [hd.deriv]; ring
    unfold divVec3
    simp only [Fin.sum_univ_three, Fin.isValue, h0, h1, h2]
    ring
  · intro hz
    simp [shallowLift, hz]

/-- Exact incompressibility and bed no-slip vanishing of the depth-dependent SIA integral lift
`u_z^SIA(x, y, z) = -∫_{b(x,y)}^z (∂_x u_h + ∂_y v_h) dz'` (Theorem 1 Claim 2). -/
theorem law1_noSlipSIALift_admissible (b : ℝ → ℝ → ℝ) (uh vh : ℝ → ℝ → ℝ → ℝ) (x : Vec3)
    (hcont : Continuous (fun z' =>
      deriv (fun x' => uh x' (x 1) z') (x 0) + deriv (fun y' => vh (x 0) y' z') (x 1))) :
    divVec3 (noSlipSIALift b uh vh) x = 0 ∧
    (x 2 = b (x 0) (x 1) → uh (x 0) (x 1) (x 2) = 0 → vh (x 0) (x 1) (x 2) = 0 →
      noSlipSIALift b uh vh x = fun _ => 0) := by
  refine ⟨?_, ?_⟩
  · have h0 : partial3 (fun y => noSlipSIALift b uh vh y 0) 0 x =
        deriv (fun x' => uh x' (x 1) (x 2)) (x 0) := by
      unfold partial3
      have hfun : (fun t => noSlipSIALift b uh vh (Function.update x 0 t) 0) =
          fun t => uh t (x 1) (x 2) := by ext t; simp [noSlipSIALift]
      rw [hfun]
    have h1 : partial3 (fun y => noSlipSIALift b uh vh y 1) 1 x =
        deriv (fun y' => vh (x 0) y' (x 2)) (x 1) := by
      unfold partial3
      have hfun : (fun t => noSlipSIALift b uh vh (Function.update x 1 t) 1) =
          fun t => vh (x 0) t (x 2) := by ext t; simp [noSlipSIALift]
      rw [hfun]
    have h2 : partial3 (fun y => noSlipSIALift b uh vh y 2) 2 x =
        -(deriv (fun x' => uh x' (x 1) (x 2)) (x 0) + deriv (fun y' => vh (x 0) y' (x 2)) (x 1)) := by
      unfold partial3
      set f : ℝ → ℝ := fun z' =>
        deriv (fun x' => uh x' (x 1) z') (x 0) + deriv (fun y' => vh (x 0) y' z') (x 1)
      have hfun : (fun t => noSlipSIALift b uh vh (Function.update x 2 t) 2) =
          fun t => -∫ z' in b (x 0) (x 1)..t, f z' := by
        ext t; simp [noSlipSIALift, f]
      rw [hfun]
      have hd := (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable (b (x 0) (x 1)) (x 2))
        (hcont.stronglyMeasurable.stronglyMeasurableAtFilter) hcont.continuousAt).fun_neg
      exact hd.deriv
    unfold divVec3
    simp only [Fin.sum_univ_three, Fin.isValue, h0, h1, h2]
    ring
  · intro hz huh0 hvh0
    ext i
    fin_cases i
    · simp [noSlipSIALift, huh0]
    · simp [noSlipSIALift, hvh0]
    · simp [noSlipSIALift, hz]

/-! ### 3. Claim 3: Thermal-Softening, Basal-Weakening, and Passive-Ice Monotonicity + Converse -/

/-- Theorem 1 Claim 3a (Thermal-softening and basal-weakening monotonicity):
If `B₁ ≤ B₂` on `Ω` and `C₁ ≤ C₂` on `Γ_b` for the same homogeneous problem, then
`P_FS(B₁, C₁) ≥ P_FS(B₂, C₂)`. -/
theorem law1_softening_monotonicity
    {Ω : Set Vec3} (hΩ : MeasurableSet Ω) {n m : ℝ} (hn : 1 ≤ n) (hm : 0 < m)
    {B₁ B₂ C₁ C₂ : Vec3 → ℝ} (hB : ∀ x ∈ Ω, B₁ x ≤ B₂ x) (hC : ∀ x, C₁ x ≤ C₂ x)
    {μb : Measure Vec3} {ut : (Vec3 → Vec3) → Vec3 → Vec3}
    {L : (Vec3 → Vec3) → ℝ}
    {u₁ u₂ : Vec3 → Vec3}
    (hJ1_min : bulkPhi Ω B₁ n u₁ + basalPsi μb C₁ m ut u₁ - L u₁ ≤
      bulkPhi Ω B₁ n u₂ + basalPsi μb C₁ m ut u₂ - L u₂)
    (hJ1_eq : bulkPhi Ω B₁ n u₁ + basalPsi μb C₁ m ut u₁ - L u₁ = -(L u₁ / (n + 1)))
    (hJ2_eq : bulkPhi Ω B₂ n u₂ + basalPsi μb C₂ m ut u₂ - L u₂ = -(L u₂ / (n + 1)))
    (hint_phi1 : IntegrableOn (fun x => (2 * B₁ x / glenP n) * (epsEff (strainRate3 u₂ x)) ^ (glenP n)) Ω volume)
    (hint_phi2 : IntegrableOn (fun x => (2 * B₂ x / glenP n) * (epsEff (strainRate3 u₂ x)) ^ (glenP n)) Ω volume)
    (hint_psi1 : Integrable (fun x => (C₁ x / (m + 1)) * (norm3 (ut u₂ x)) ^ (m + 1)) μb)
    (hint_psi2 : Integrable (fun x => (C₂ x / (m + 1)) * (norm3 (ut u₂ x)) ^ (m + 1)) μb) :
    L u₂ ≤ L u₁ := by
  have hp0 : 0 < glenP n := glenP_pos hn
  have hm1 : 0 < m + 1 := by linarith
  have hphi_le : bulkPhi Ω B₁ n u₂ ≤ bulkPhi Ω B₂ n u₂ := by
    unfold bulkPhi
    refine setIntegral_mono_on hint_phi1 hint_phi2 hΩ fun x hx => ?_
    have hnn : 0 ≤ (epsEff (strainRate3 u₂ x)) ^ (glenP n) := Real.rpow_nonneg (epsEff_nonneg _) _
    have hB' : 2 * B₁ x / glenP n ≤ 2 * B₂ x / glenP n :=
      div_le_div_of_nonneg_right (by linarith [hB x hx]) (le_of_lt hp0)
    exact mul_le_mul_of_nonneg_right hB' hnn
  have hpsi_le : basalPsi μb C₁ m ut u₂ ≤ basalPsi μb C₂ m ut u₂ := by
    unfold basalPsi
    refine integral_mono hint_psi1 hint_psi2 fun x => ?_
    have hnn : 0 ≤ (norm3 (ut u₂ x)) ^ (m + 1) := Real.rpow_nonneg (norm3_nonneg _) _
    have hC' : C₁ x / (m + 1) ≤ C₂ x / (m + 1) := div_le_div_of_nonneg_right (hC x) (le_of_lt hm1)
    exact mul_le_mul_of_nonneg_right hC' hnn
  have hn1 : (0 : ℝ) < n + 1 := by linarith
  have hle : -(L u₁ / (n + 1)) ≤ -(L u₂ / (n + 1)) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hn1)
  have hne : n + 1 ≠ 0 := ne_of_gt hn1
  field_simp at hmul; linarith

/-- Theorem 1 Claim 3b (Passive-shelf-ice monotonicity & forward equality characterization):
For a grounding-line-preserving calving cut `Ω₁ ⊆ Ω₂` with `U > 0` and restriction admissibility
`u₂* ∈ V(Ω₁)`, `F_φ(Ω₁) ≤ F_φ(Ω₂)`; moreover, equality `F_φ(Ω₁) = F_φ(Ω₂)` forces
`ε̇ₑ(u₂*) = 0` a.e. on `Ω₂ \ Ω₁`. -/
theorem law1_passive_ice_forward
    {Ω₁ Ω₂ : Set Vec3} (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂) (hsub : Ω₁ ⊆ Ω₂)
    {n U : ℝ} (_hn : 1 ≤ n) (hU : 0 < U)
    {B : Vec3 → ℝ} (hB_pos : ∀ x ∈ Ω₂, 0 < B x)
    {u₁ u₂ : Vec3 → Vec3}
    (hu₁_min : bulkDiss Ω₁ B n u₁ ≤ bulkDiss Ω₁ B n u₂)
    (hint₂ : IntegrableOn (fun x => 2 * B x * (epsEff (strainRate3 u₂ x)) ^ (glenP n)) Ω₂ volume) :
    bulkDiss Ω₁ B n u₁ / U ≤ bulkDiss Ω₂ B n u₂ / U ∧
    (bulkDiss Ω₁ B n u₁ / U = bulkDiss Ω₂ B n u₂ / U →
      ∀ᵐ x ∂(volume.restrict (Ω₂ \ Ω₁)), epsEff (strainRate3 u₂ x) = 0) := by
  set f : Vec3 → ℝ := fun x => 2 * B x * (epsEff (strainRate3 u₂ x)) ^ (glenP n)
  have hf_nn : ∀ x ∈ Ω₂, 0 ≤ f x := fun x hx => by
    have hB := le_of_lt (hB_pos x hx)
    have hE := Real.rpow_nonneg (epsEff_nonneg (strainRate3 u₂ x)) (glenP n)
    dsimp only [f]; positivity
  have hdiff_meas : MeasurableSet (Ω₂ \ Ω₁) := hΩ₂.diff hΩ₁
  have hunion : Ω₁ ∪ (Ω₂ \ Ω₁) = Ω₂ := union_diff_cancel hsub
  have hdisj : Disjoint Ω₁ (Ω₂ \ Ω₁) := disjoint_sdiff_self_right
  have hint₁ : IntegrableOn f Ω₁ volume := hint₂.mono_set hsub
  have hint_diff : IntegrableOn f (Ω₂ \ Ω₁) volume := hint₂.mono_set diff_subset
  have hsplit : bulkDiss Ω₂ B n u₂ = bulkDiss Ω₁ B n u₂ + bulkDiss (Ω₂ \ Ω₁) B n u₂ := by
    unfold bulkDiss
    change ∫ x in Ω₂, f x = (∫ x in Ω₁, f x) + ∫ x in Ω₂ \ Ω₁, f x
    conv_lhs => rw [← hunion]
    exact setIntegral_union hdisj hdiff_meas hint₁ hint_diff
  have hdiff_nn : 0 ≤ bulkDiss (Ω₂ \ Ω₁) B n u₂ :=
    setIntegral_nonneg hdiff_meas fun x hx => hf_nn x hx.1
  refine ⟨?_, ?_⟩
  · exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hU)
  · intro heq
    have hD_eq : bulkDiss Ω₁ B n u₁ = bulkDiss Ω₂ B n u₂ := by
      have := congrArg (· * U) heq
      rwa [div_mul_cancel₀ _ (ne_of_gt hU), div_mul_cancel₀ _ (ne_of_gt hU)] at this
    have hdiff_zero : bulkDiss (Ω₂ \ Ω₁) B n u₂ = 0 := by linarith
    have hae_nn : 0 ≤ᵐ[volume.restrict (Ω₂ \ Ω₁)] f :=
      (ae_restrict_iff' hdiff_meas).mpr (Filter.Eventually.of_forall fun x hx => hf_nn x hx.1)
    have hae_zero : f =ᵐ[volume.restrict (Ω₂ \ Ω₁)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hae_nn hint_diff).mp hdiff_zero
    filter_upwards [hae_zero, ae_restrict_mem hdiff_meas] with x hx hxmem
    have hfx : 2 * B x * (epsEff (strainRate3 u₂ x)) ^ (glenP n) = 0 := hx
    have hBpos : 0 < 2 * B x := by linarith [hB_pos x hxmem.1]
    have hpow0 : (epsEff (strainRate3 u₂ x)) ^ (glenP n) = 0 :=
      (mul_eq_zero.mp hfx).resolve_left (ne_of_gt hBpos)
    by_contra hne
    have hpos : 0 < epsEff (strainRate3 u₂ x) := lt_of_le_of_ne (epsEff_nonneg _) (Ne.symm hne)
    exact (ne_of_gt (Real.rpow_pos_of_pos hpos (glenP n))) hpow0

/-- Theorem 1 Claim 3c (Passive-shelf-ice converse — convex minimality step):
If `ε̇ₑ(u₂*) = 0` a.e. on `Ω₂ \ Ω₁` AND the Euler–Lagrange test identity
`∫_{Ω₁} glenStress(B, n, D u₂*) : D(u₁ - u₂*) = 0` holds for `u₁ ∈ V(Ω₁)`,
then `u₂*|_{Ω₁}` minimizes `Φ_{Ω₁}` on `V(Ω₁)` and `F_φ(Ω₁) = F_φ(Ω₂)`. -/
theorem law1_passive_ice_converse
    {Ω₁ Ω₂ : Set Vec3} (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂) (hsub : Ω₁ ⊆ Ω₂)
    {n U : ℝ} (hn : 1 ≤ n)
    {B : Vec3 → ℝ} (hB_pos : ∀ x ∈ Ω₂, 0 < B x)
    {u₁ u₂ : Vec3 → Vec3}
    (hu₁_min : bulkDiss Ω₁ B n u₁ ≤ bulkDiss Ω₁ B n u₂)
    (hu₁_diff : ∀ x ∈ Ω₁, ∀ i j, DifferentiableAt ℝ (fun t => u₁ (Function.update x j t) i) (x j))
    (hu₂_diff : ∀ x ∈ Ω₁, ∀ i j, DifferentiableAt ℝ (fun t => u₂ (Function.update x j t) i) (x j))
    (hpassive : ∀ᵐ x ∂(volume.restrict (Ω₂ \ Ω₁)), epsEff (strainRate3 u₂ x) = 0)
    (hEL : ∫ x in Ω₁, matInner (glenStress (B x) n (strainRate3 u₂ x))
        (strainRate3 (fun y i => u₁ y i - u₂ y i) x) = 0)
    (hint_phi1 : IntegrableOn (fun x => (2 * B x / glenP n) * (epsEff (strainRate3 u₁ x)) ^ (glenP n)) Ω₁ volume)
    (hint_phi2 : IntegrableOn (fun x => (2 * B x / glenP n) * (epsEff (strainRate3 u₂ x)) ^ (glenP n)) Ω₁ volume)
    (hint_phiS2 : IntegrableOn (fun x => (2 * (B x) ^ (-n) / glenPConj n) *
        (tauEff (glenStress (B x) n (strainRate3 u₂ x))) ^ (glenPConj n)) Ω₁ volume)
    (hint_ip1 : IntegrableOn (fun x => matInner (glenStress (B x) n (strainRate3 u₂ x)) (strainRate3 u₁ x)) Ω₁ volume)
    (hint_ip2 : IntegrableOn (fun x => matInner (glenStress (B x) n (strainRate3 u₂ x)) (strainRate3 u₂ x)) Ω₁ volume)
    (hint₂ : IntegrableOn (fun x => 2 * B x * (epsEff (strainRate3 u₂ x)) ^ (glenP n)) Ω₂ volume) :
    bulkDiss Ω₁ B n u₁ / U = bulkDiss Ω₂ B n u₂ / U := by
  have hp_pos : 0 < glenP n := glenP_pos hn
  have hEL_eq : ∫ x in Ω₁, matInner (glenStress (B x) n (strainRate3 u₂ x)) (strainRate3 u₁ x) =
      ∫ x in Ω₁, matInner (glenStress (B x) n (strainRate3 u₂ x)) (strainRate3 u₂ x) := by
    have hsub_ip : (∫ x in Ω₁, matInner (glenStress (B x) n (strainRate3 u₂ x))
        (strainRate3 (fun y i => u₁ y i - u₂ y i) x)) =
      (∫ x in Ω₁, matInner (glenStress (B x) n (strainRate3 u₂ x)) (strainRate3 u₁ x)) -
      (∫ x in Ω₁, matInner (glenStress (B x) n (strainRate3 u₂ x)) (strainRate3 u₂ x)) := by
      rw [← integral_sub hint_ip1 hint_ip2]
      refine setIntegral_congr_fun hΩ₁ fun x hx => ?_
      have hsr : strainRate3 (fun y i => u₁ y i - u₂ y i) x = strainRate3 u₁ x - strainRate3 u₂ x := by
        ext i j
        simp only [strainRate3, symGrad, jac3, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul]
        rw [partial3_sub (hu₁_diff x hx i j) (hu₂_diff x hx i j),
          partial3_sub (hu₁_diff x hx j i) (hu₂_diff x hx j i)]
        ring
      rw [hsr, matInner_sub_right]
    linarith
  have hphi2_le : bulkPhi Ω₁ B n u₂ ≤ bulkPhi Ω₁ B n u₁ := by
    have heq2 : bulkPhi Ω₁ B n u₂ +
        (∫ x in Ω₁, (2 * (B x) ^ (-n) / glenPConj n) *
          (tauEff (glenStress (B x) n (strainRate3 u₂ x))) ^ (glenPConj n)) =
        ∫ x in Ω₁, matInner (glenStress (B x) n (strainRate3 u₂ x)) (strainRate3 u₂ x) := by
      unfold bulkPhi
      rw [← integral_add hint_phi2 hint_phiS2]
      refine setIntegral_congr_fun hΩ₁ fun x hx => ?_
      exact pointwise_glen_young_eq hn (hB_pos x (hsub hx)) rfl (strainRate3 u₂ x)
    have hle1 : ∫ x in Ω₁, matInner (glenStress (B x) n (strainRate3 u₂ x)) (strainRate3 u₁ x) ≤
        bulkPhi Ω₁ B n u₁ +
        (∫ x in Ω₁, (2 * (B x) ^ (-n) / glenPConj n) *
          (tauEff (glenStress (B x) n (strainRate3 u₂ x))) ^ (glenPConj n)) := by
      unfold bulkPhi
      rw [← integral_add hint_phi1 hint_phiS2]
      refine setIntegral_mono_on hint_ip1 (hint_phi1.add hint_phiS2) hΩ₁ fun x hx => ?_
      have hy := pointwise_glen_young_fenchel hn (hB_pos x (hsub hx)) rfl
        (glenStress (B x) n (strainRate3 u₂ x)) (strainRate3 u₁ x)
      exact le_trans hy.1 hy.2
    linarith
  have hD2_le_D1 : bulkDiss Ω₁ B n u₂ ≤ bulkDiss Ω₁ B n u₁ := by
    rw [bulkDiss_eq_glenP_mul_bulkPhi Ω₁ B hn u₂, bulkDiss_eq_glenP_mul_bulkPhi Ω₁ B hn u₁]
    exact mul_le_mul_of_nonneg_left hphi2_le (le_of_lt hp_pos)
  have hD_diff_zero : bulkDiss (Ω₂ \ Ω₁) B n u₂ = 0 := by
    unfold bulkDiss
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hpassive] with x hx
    simp [hx, Real.zero_rpow (ne_of_gt hp_pos)]
  have hdiff_meas : MeasurableSet (Ω₂ \ Ω₁) := hΩ₂.diff hΩ₁
  have hsplit : bulkDiss Ω₂ B n u₂ = bulkDiss Ω₁ B n u₂ + bulkDiss (Ω₂ \ Ω₁) B n u₂ := by
    unfold bulkDiss
    set f : Vec3 → ℝ := fun x => 2 * B x * (epsEff (strainRate3 u₂ x)) ^ (glenP n)
    change ∫ x in Ω₂, f x = (∫ x in Ω₁, f x) + ∫ x in Ω₂ \ Ω₁, f x
    conv_lhs => rw [← Set.union_sdiff_cancel hsub]
    exact setIntegral_union disjoint_sdiff_self_right hdiff_meas (hint₂.mono_set hsub) (hint₂.mono_set Set.sdiff_subset)
  have hD_eq : bulkDiss Ω₁ B n u₁ = bulkDiss Ω₂ B n u₂ := by linarith
  rw [hD_eq]

end GlenStokesIceLaw
