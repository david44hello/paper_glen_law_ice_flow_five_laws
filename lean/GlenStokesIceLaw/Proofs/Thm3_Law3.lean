-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import GlenStokesIceLaw.Defs
public import GlenStokesIceLaw.Proofs.Prop1_Duality
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-!
# Theorem 3 (Law 3): 3D Confined Marine Ice-Shelf Buttressing & L^n-Harmonic Margin Collapse

This file proves all three claims of Theorem 3 (`thm:law3`):
1. Claim 1: Exact 3D global ocean-excess buttressing balance, exact Weertman vertical integral
   `(1/2) ρᵢ g' H₀²`, and horizontal momentum balance for `σ_ex = σ + p_w(z) I`.
2. Claim 2: Exact 3D `Lⁿ`-harmonic lateral shear-margin damage collapse ceiling (Eq. (32)),
   two-zone margin damage collapse formula (Eq. (33)) relative to `F_butt^{1D,unif}(0)`,
   and certified `n = 3, η_m = 5%` ceilings (`D = 0.70 ⇒ ≤ 47.81%`, `D = 0.85 ⇒ ≤ 24.53%`).
3. Claim 3: Exact 3D divergence-free cubic-Hermite dual embayment stress tensor (`∇ · σ₁ = 0`,
   exact free-boundary tractions, `τₑ² = (1/3)(σ_xx² - σ_xx σ_yy + σ_yy²) + σ_xy²`),
   exact polynomial integration yielding `K₃(λ)` (Eq. (34)), and constrained-end linear variant
   `K_{3,lin}(λ) = 1/45 + (1/54) λ² + (1/80) λ⁴` with short-embayment limit `→ 1`.
-/

open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace GlenStokesIceLaw

/-! ### 1. Claim 1: Hydrostatic Weertman Force & Ocean-Excess Balance -/

/-- Exact vertical hydrostatic integral at the grounding line:
for `0 < ρᵢ ≤ ρ_w`, `g > 0`, `H₀ ≥ 0`, `s = (1 - ρᵢ/ρ_w) H₀`, `b = -(ρᵢ/ρ_w) H₀`,
`∫_b^s (ρᵢ g (s - z) - p_w(z)) dz = (1/2) ρᵢ (1 - ρᵢ/ρ_w) g H₀²`. -/
theorem law3_weertman_vertical_integral {rho_i rho_w g H0 : ℝ}
    (hri : 0 < rho_i) (hrw : 0 < rho_w) (hfloat : rho_i ≤ rho_w) (hH : 0 ≤ H0) :
    let s := (1 - rho_i / rho_w) * H0
    let b := -(rho_i / rho_w) * H0
    let g' := (1 - rho_i / rho_w) * g
    (∫ z in b..s, (rho_i * g * (s - z) - pWater rho_w g z)) =
      (1 / 2 : ℝ) * rho_i * g' * H0 ^ 2 := by
  intro s b g'
  have hrw_ne : rho_w ≠ 0 := ne_of_gt hrw
  have hs_nn : 0 ≤ s := mul_nonneg (by rw [sub_nonneg, div_le_one hrw]; exact hfloat) hH
  have hb_np : b ≤ 0 := by
    unfold b
    have : 0 ≤ (rho_i / rho_w) * H0 := mul_nonneg (div_nonneg (le_of_lt hri) (le_of_lt hrw)) hH
    linarith
  have h1 : (∫ z in b..s, rho_i * g * (s - z)) = (1 / 2 : ℝ) * rho_i * g * H0 ^ 2 := by
    have hderiv : ∀ z ∈ uIcc b s,
        HasDerivAt (fun z => -(1 / 2 : ℝ) * rho_i * g * (s - z) ^ 2)
          (rho_i * g * (s - z)) z := by
      intro z _
      have hd1 := (hasDerivAt_const z s).fun_sub (hasDerivAt_id' z)
      have hd2 := (hd1.fun_pow 2).const_mul (-(1 / 2 : ℝ) * rho_i * g)
      convert hd2 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    have hsb : s - b = H0 := by unfold s b; ring
    rw [sub_self, hsb]; ring
  have hint_pw : ∀ a c : ℝ, IntervalIntegrable (fun z => pWater rho_w g z) volume a c := fun a c => by
    unfold pWater
    exact ((continuous_const.mul ((continuous_neg.max continuous_const)))).intervalIntegrable a c
  have h2 : (∫ z in b..s, pWater rho_w g z) = (1 / 2 : ℝ) * rho_w * g * b ^ 2 := by
    rw [(intervalIntegral.integral_add_adjacent_intervals (hint_pw b 0) (hint_pw 0 s)).symm]
    have hpos : (∫ z in (0 : ℝ)..s, pWater rho_w g z) = 0 := by
      have hcongr : (∫ z in (0 : ℝ)..s, pWater rho_w g z) = ∫ _ in (0 : ℝ)..s, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun z hz => ?_
        rw [Set.uIcc_of_le hs_nn] at hz
        unfold pWater
        have : max (-z) 0 = 0 := max_eq_right (by linarith [hz.1])
        rw [this, mul_zero]
      rw [hcongr, intervalIntegral.integral_zero]
    have hneg : (∫ z in b..0, pWater rho_w g z) = (1 / 2 : ℝ) * rho_w * g * b ^ 2 := by
      have hcongr : (∫ z in b..0, pWater rho_w g z) = ∫ z in b..0, -(rho_w * g * z) := by
        refine intervalIntegral.integral_congr fun z hz => ?_
        rw [Set.uIcc_of_le hb_np] at hz
        unfold pWater
        have : max (-z) 0 = -z := max_eq_left (by linarith [hz.2])
        rw [this]; ring
      rw [hcongr]
      have hderiv : ∀ z ∈ uIcc b 0,
          HasDerivAt (fun z => -(1 / 2 : ℝ) * rho_w * g * z ^ 2) (-(rho_w * g * z)) z := by
        intro z _
        have hd := ((hasDerivAt_id' z).fun_pow 2).const_mul (-(1 / 2 : ℝ) * rho_w * g)
        convert hd using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous _).intervalIntegrable _ _)]
      ring
    rw [hpos, hneg, add_zero]
  have hint1 : IntervalIntegrable (fun z => rho_i * g * (s - z)) volume b s :=
    (by fun_prop : Continuous _).intervalIntegrable b s
  rw [intervalIntegral.integral_sub hint1 (hint_pw b s), h1, h2]
  unfold b g'
  field_simp

/-- Exact ocean-excess horizontal momentum balance identity (Theorem 3 Claim 1, Eqs. (30)–(31)):
Since `p_w(z)` depends only on `z`, `∂_x(σ_xx + p_w) + ∂_y σ_xy + ∂_z σ_xz = (∇ · σ)_x`. -/
theorem law3_ocean_excess_balance
    (σ : Vec3 → Mat3) (rho_w g : ℝ) (x : Vec3)
    (hdiff : DifferentiableAt ℝ (fun t => σ (Function.update x 0 t) 0 0) (x 0)) :
    divTensor3 (sigmaEx σ rho_w g) x 0 = divTensor3 σ x 0 := by
  unfold divTensor3
  simp only [Fin.sum_univ_three, Fin.isValue]
  have h0 : partial3 (fun y => sigmaEx σ rho_w g y 0 0) 0 x = partial3 (fun y => σ y 0 0) 0 x := by
    unfold partial3
    have hfun : (fun t => sigmaEx σ rho_w g (Function.update x 0 t) 0 0) =
        fun t => σ (Function.update x 0 t) 0 0 + pWater rho_w g (x 2) := by
      ext t; simp [sigmaEx]
    rw [hfun]
    exact (hdiff.hasDerivAt.add_const (pWater rho_w g (x 2))).deriv
  have h1 : partial3 (fun y => sigmaEx σ rho_w g y 0 1) 1 x = partial3 (fun y => σ y 0 1) 1 x := by
    unfold partial3
    have hfun : (fun t => sigmaEx σ rho_w g (Function.update x 1 t) 0 1) =
        fun t => σ (Function.update x 1 t) 0 1 := by ext t; simp [sigmaEx]
    rw [hfun]
  have h2 : partial3 (fun y => sigmaEx σ rho_w g y 0 2) 2 x = partial3 (fun y => σ y 0 2) 2 x := by
    unfold partial3
    have hfun : (fun t => sigmaEx σ rho_w g (Function.update x 2 t) 0 2) =
        fun t => σ (Function.update x 2 t) 0 2 := by ext t; simp [sigmaEx]
    rw [hfun]
  rw [h0, h1, h2]

/-! ### 2. Claim 2: Exact `Lⁿ`-Harmonic Shear-Margin Ceiling & Certified `47.81%`, `24.53%` Bounds -/

/-- Algebraic core of Theorem 3 Claim 2 (Eq. (32)):
given `J = ∫_0^{W/2} y^(n+1) B̃(y)^(-n) dy > 0`, `C_EL = Q_GL / (2 H₀ J)`, `Q_GL = U_GL W H₀`,
the 1D shear dissipation divided by `U_GL` equals `2 B̄_eff ((n + 2) U_GL / W)^(1/n)`. -/
theorem law3_harmonic_ceiling_algebra {n W H0 U_GL J : ℝ}
    (hn : 1 ≤ n) (hW : 0 < W) (hH0 : 0 < H0) (hU : 0 < U_GL) (hJ : 0 < J) :
    let Q := U_GL * W * H0
    let C_EL := Q / (2 * H0 * J)
    let D_1d := 2 * ((1 / 2 : ℝ) ^ (1 / n)) * C_EL ^ (1 + 1 / n) * J
    let B_eff := (((n + 2) / (W / 2) ^ (n + 2)) * J) ^ (-(1 / n))
    D_1d / U_GL = 2 * B_eff * ((n + 2) * U_GL / W) ^ (1 / n) := by
  intro Q C_EL D_1d B_eff
  have hn0 : n ≠ 0 := by linarith
  have hn2 : (0 : ℝ) < n + 2 := by linarith
  have hW2 : (0 : ℝ) < W / 2 := by linarith
  have hQ : 0 < Q := by unfold Q; positivity
  have hC : 0 < C_EL := by unfold C_EL; positivity
  have hCEL_simp : C_EL = U_GL * W / (2 * J) := by
    unfold C_EL Q; field_simp
  have hCpow : C_EL ^ (1 + 1 / n) = C_EL * C_EL ^ (1 / n) := by
    rw [add_comm, Real.rpow_add_one (ne_of_gt hC), mul_comm]
  have hD_simp : D_1d / U_GL = W * (U_GL * W / (4 * J)) ^ (1 / n) := by
    unfold D_1d
    rw [hCpow, hCEL_simp]
    have hmul : (1 / 2 : ℝ) ^ (1 / n) * (U_GL * W / (2 * J)) ^ (1 / n) =
        (U_GL * W / (4 * J)) ^ (1 / n) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      congr 1; ring
    calc 2 * (1 / 2 : ℝ) ^ (1 / n) * (U_GL * W / (2 * J) * (U_GL * W / (2 * J)) ^ (1 / n)) * J / U_GL
        = W * ((1 / 2 : ℝ) ^ (1 / n) * (U_GL * W / (2 * J)) ^ (1 / n)) := by
          field_simp
      _ = W * (U_GL * W / (4 * J)) ^ (1 / n) := by rw [hmul]
  have hRHS_simp : 2 * B_eff * ((n + 2) * U_GL / W) ^ (1 / n) = W * (U_GL * W / (4 * J)) ^ (1 / n) := by
    unfold B_eff
    have hpos1 : 0 < (n + 2) / (W / 2) ^ (n + 2) * J :=
      mul_pos (div_pos hn2 (Real.rpow_pos_of_pos hW2 _)) hJ
    rw [Real.rpow_neg (le_of_lt hpos1), ← Real.inv_rpow (le_of_lt hpos1)]
    have hW2_pow : ((n + 2) / (W / 2) ^ (n + 2) * J)⁻¹ =
        (W / 2) ^ n * ((W / 2) ^ 2 / ((n + 2) * J)) := by
      have hsplit : (W / 2) ^ (n + 2) = (W / 2) ^ n * (W / 2) ^ (2 : ℝ) := by
        rw [← Real.rpow_add hW2]
      rw [hsplit, Real.rpow_two]
      have h1 : (W / 2) ^ n ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hW2 _)
      have h2 : (n + 2 : ℝ) ≠ 0 := ne_of_gt hn2
      have h3 : J ≠ 0 := ne_of_gt hJ
      field_simp
    rw [hW2_pow, Real.mul_rpow (le_of_lt (Real.rpow_pos_of_pos hW2 _)) (by positivity),
      ← Real.rpow_mul (le_of_lt hW2), mul_one_div_cancel hn0, Real.rpow_one]
    have hcomb : ((W / 2) ^ 2 / ((n + 2) * J)) ^ (1 / n) * ((n + 2) * U_GL / W) ^ (1 / n) =
        (U_GL * W / (4 * J)) ^ (1 / n) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      have h2 : (n + 2 : ℝ) ≠ 0 := ne_of_gt hn2
      have hWne : W ≠ 0 := ne_of_gt hW
      have hJne : J ≠ 0 := ne_of_gt hJ
      field_simp; ring
    calc 2 * (W / 2 * ((W / 2) ^ 2 / ((n + 2) * J)) ^ (1 / n)) * ((n + 2) * U_GL / W) ^ (1 / n)
        = W * (((W / 2) ^ 2 / ((n + 2) * J)) ^ (1 / n) * ((n + 2) * U_GL / W) ^ (1 / n)) := by ring
      _ = W * (U_GL * W / (4 * J)) ^ (1 / n) := by rw [hcomb]
  rw [hD_simp, hRHS_simp]

/-- Exact two-zone margin damage integral `J(D)` yielding Eq. (33). -/
theorem law3_two_zone_damage_ratio {n B0 L H0 W eta_m D : ℝ}
    (hn : 1 ≤ n) (hB0 : 0 < B0) (hL : 0 < L) (hH0 : 0 < H0) (hW : 0 < W)
    (heta0 : 0 < eta_m) (heta1 : eta_m < 1) (_hD0 : 0 ≤ D) (hD1 : D < 1) :
    let y0 := (1 - eta_m) * (W / 2)
    let Btilde : ℝ → ℝ := fun y => if y ≤ y0 then B0 * L * H0 else (1 - D) * B0 * L * H0
    effectiveHarmonicB n W Btilde / (B0 * L * H0) = marginDamageCap n eta_m D := by
  intro y0 Btilde
  have hn0 : (0 : ℝ) < n := by linarith
  have hn2 : (0 : ℝ) < n + 2 := by linarith
  have hW2 : (0 : ℝ) < W / 2 := by linarith
  have hy0_nn : 0 ≤ y0 := mul_nonneg (by linarith) (le_of_lt hW2)
  have hy0_le : y0 ≤ W / 2 := by unfold y0; nlinarith
  have hBLH : 0 < B0 * L * H0 := by positivity
  have h1mD : 0 < 1 - D := by linarith
  have hpow_int : ∀ a c : ℝ, 0 ≤ a → a ≤ c →
      (∫ y in a..c, y ^ (n + 1)) = (c ^ (n + 2) - a ^ (n + 2)) / (n + 2) := by
    intro a c ha hac
    have h1 := integral_rpow (a := a) (b := c) (r := n + 1) (Or.inl (by linarith : (-1 : ℝ) < n + 1))
    convert h1 using 2 <;> ring
  have hint1 : IntervalIntegrable (fun y => y ^ (n + 1) / (B0 * L * H0) ^ n) volume 0 y0 :=
    ((continuousOn_id.rpow_const fun y _ => Or.inr (by linarith : (0 : ℝ) ≤ n + 1)).div_const _).intervalIntegrable
  have hint2 : IntervalIntegrable (fun y => y ^ (n + 1) / ((1 - D) * B0 * L * H0) ^ n) volume y0 (W / 2) :=
    ((continuousOn_id.rpow_const fun y _ => Or.inr (by linarith : (0 : ℝ) ≤ n + 1)).div_const _).intervalIntegrable
  have hJ_split : (∫ y in (0 : ℝ)..(W / 2), y ^ (n + 1) / (Btilde y) ^ n) =
      (∫ y in (0 : ℝ)..y0, y ^ (n + 1) / (B0 * L * H0) ^ n) +
      (∫ y in y0..(W / 2), y ^ (n + 1) / ((1 - D) * B0 * L * H0) ^ n) := by
    have hA : IntervalIntegrable (fun y => y ^ (n + 1) / (Btilde y) ^ n) volume 0 y0 := by
      refine hint1.congr_ae ?_
      refine ae_restrict_of_forall_mem measurableSet_uIoc fun y hy => ?_
      rw [Set.uIoc_of_le hy0_nn] at hy
      simp [Btilde, hy.2]
    have hB : IntervalIntegrable (fun y => y ^ (n + 1) / (Btilde y) ^ n) volume y0 (W / 2) := by
      refine hint2.congr_ae ?_
      refine ae_restrict_of_forall_mem measurableSet_uIoc fun y hy => ?_
      rw [Set.uIoc_of_le hy0_le] at hy
      have hgt : ¬(y ≤ y0) := not_le.mpr hy.1
      simp [Btilde, hgt]
    rw [← intervalIntegral.integral_add_adjacent_intervals hA hB]
    congr 1
    · refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with y hy
      rw [Set.uIoc_of_le hy0_nn] at hy
      simp [Btilde, hy.2]
    · refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with y hy
      rw [Set.uIoc_of_le hy0_le] at hy
      have hgt : ¬(y ≤ y0) := not_le.mpr hy.1
      simp [Btilde, hgt]
  rw [effectiveHarmonicB, hJ_split]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_div,
    hpow_int 0 y0 (le_refl 0) hy0_nn, hpow_int y0 (W / 2) hy0_nn hy0_le]
  rw [Real.zero_rpow (ne_of_gt hn2), sub_zero]
  have hy0_pow : y0 ^ (n + 2) = (1 - eta_m) ^ (n + 2) * (W / 2) ^ (n + 2) := by
    unfold y0; exact Real.mul_rpow (by linarith) (le_of_lt hW2)
  have h1mD_pow : ((1 - D) * B0 * L * H0) ^ n = (1 - D) ^ n * (B0 * L * H0) ^ n := by
    have : (1 - D) * B0 * L * H0 = (1 - D) * (B0 * L * H0) := by ring
    rw [this, Real.mul_rpow (le_of_lt h1mD) (le_of_lt hBLH)]
  rw [hy0_pow, h1mD_pow]
  set X : ℝ := (1 - eta_m) ^ (n + 2) + (1 - (1 - eta_m) ^ (n + 2)) / (1 - D) ^ n
  have hinside : (n + 2) / (W / 2) ^ (n + 2) *
      ((1 - eta_m) ^ (n + 2) * (W / 2) ^ (n + 2) / (n + 2) / (B0 * L * H0) ^ n +
       ((W / 2) ^ (n + 2) - (1 - eta_m) ^ (n + 2) * (W / 2) ^ (n + 2)) / (n + 2) /
         ((1 - D) ^ n * (B0 * L * H0) ^ n)) =
      X * ((B0 * L * H0) ^ n)⁻¹ := by
    have hW2p : (W / 2) ^ (n + 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hW2 _)
    have hBLHp : (B0 * L * H0) ^ n ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hBLH _)
    have hDp : (1 - D) ^ n ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos h1mD _)
    have hn2_ne : n + 2 ≠ 0 := ne_of_gt hn2
    unfold X
    field_simp
  rw [hinside]
  have hXpos : 0 < X := by
    unfold X
    have h1 : 0 < (1 - eta_m) ^ (n + 2) := Real.rpow_pos_of_pos (by linarith) _
    have h2 : (1 - eta_m) ^ (n + 2) < 1 := Real.rpow_lt_one (by linarith) (by linarith) hn2
    have h3 : 0 < (1 - D) ^ n := Real.rpow_pos_of_pos h1mD _
    have h4 : 0 < (1 - (1 - eta_m) ^ (n + 2)) / (1 - D) ^ n := div_pos (by linarith) h3
    linarith
  rw [Real.mul_rpow (le_of_lt hXpos) (inv_nonneg.mpr (le_of_lt (Real.rpow_pos_of_pos hBLH _)))]
  rw [Real.inv_rpow (le_of_lt (Real.rpow_pos_of_pos hBLH _)),
    ← Real.rpow_mul (le_of_lt hBLH)]
  have hexp : n * -(1 / n) = -1 := by
    have : n ≠ 0 := ne_of_gt hn0; field_simp
  rw [hexp, Real.rpow_neg_one, inv_inv, mul_div_cancel_right₀ _ (ne_of_gt hBLH)]
  rfl

/-- Certified outward bound for Theorem 3 Claim 2 at `n = 3, η_m = 5%, D = 70%`:
`marginDamageCap 3 0.05 0.70 ≤ 47.81 / 100`. -/
theorem law3_damage_cap_70 :
    marginDamageCap 3 (5 / 100 : ℝ) (70 / 100 : ℝ) ≤ (4781 : ℝ) / 10000 := by
  unfold marginDamageCap
  set X : ℝ := (1 - 5 / 100 : ℝ) ^ (3 + 2 : ℝ) +
    (1 - (1 - 5 / 100 : ℝ) ^ (3 + 2 : ℝ)) / (1 - 70 / 100 : ℝ) ^ (3 : ℝ)
  have hXval : X = (19 / 20 : ℝ) ^ (5 : ℕ) + (1 - (19 / 20 : ℝ) ^ (5 : ℕ)) / (3 / 10 : ℝ) ^ (3 : ℕ) := by
    unfold X
    have h1 : (1 - 5 / 100 : ℝ) = 19 / 20 := by norm_num
    have h2 : (1 - 70 / 100 : ℝ) = 3 / 10 := by norm_num
    have h3 : (3 + 2 : ℝ) = (5 : ℕ) := by norm_num
    have h4 : (3 : ℝ) = (3 : ℕ) := by norm_num
    rw [h1, h2, h3, h4, Real.rpow_natCast, Real.rpow_natCast]
  have hXpos : 0 < X := by rw [hXval]; norm_num
  have hcube : (10000 / 4781 : ℝ) ^ (3 : ℝ) ≤ X := by
    rw [hXval, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  have hinv : X ^ (-(1 / 3 : ℝ)) = (X ^ ((1 : ℝ) / 3))⁻¹ :=
    Real.rpow_neg (le_of_lt hXpos) _
  rw [hinv]
  have hge : (10000 / 4781 : ℝ) ≤ X ^ ((1 : ℝ) / 3) := by
    have h1 := Real.rpow_le_rpow (by positivity) hcube (by positivity : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_mul (by positivity), show (3 : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at h1
    exact h1
  have hpos2 : (0 : ℝ) < 10000 / 4781 := by norm_num
  have := inv_anti₀ hpos2 hge
  simpa using this

/-- Certified outward bound for Theorem 3 Claim 2 at `n = 3, η_m = 5%, D = 85%`:
`marginDamageCap 3 0.05 0.85 ≤ 24.53 / 100`. -/
theorem law3_damage_cap_85 :
    marginDamageCap 3 (5 / 100 : ℝ) (85 / 100 : ℝ) ≤ (2453 : ℝ) / 10000 := by
  unfold marginDamageCap
  set X : ℝ := (1 - 5 / 100 : ℝ) ^ (3 + 2 : ℝ) +
    (1 - (1 - 5 / 100 : ℝ) ^ (3 + 2 : ℝ)) / (1 - 85 / 100 : ℝ) ^ (3 : ℝ)
  have hXval : X = (19 / 20 : ℝ) ^ (5 : ℕ) + (1 - (19 / 20 : ℝ) ^ (5 : ℕ)) / (3 / 20 : ℝ) ^ (3 : ℕ) := by
    unfold X
    have h1 : (1 - 5 / 100 : ℝ) = 19 / 20 := by norm_num
    have h2 : (1 - 85 / 100 : ℝ) = 3 / 20 := by norm_num
    have h3 : (3 + 2 : ℝ) = (5 : ℕ) := by norm_num
    have h4 : (3 : ℝ) = (3 : ℕ) := by norm_num
    rw [h1, h2, h3, h4, Real.rpow_natCast, Real.rpow_natCast]
  have hXpos : 0 < X := by rw [hXval]; norm_num
  have hcube : (10000 / 2453 : ℝ) ^ (3 : ℝ) ≤ X := by
    rw [hXval, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  have hinv : X ^ (-(1 / 3 : ℝ)) = (X ^ ((1 : ℝ) / 3))⁻¹ :=
    Real.rpow_neg (le_of_lt hXpos) _
  rw [hinv]
  have hge : (10000 / 2453 : ℝ) ≤ X ^ ((1 : ℝ) / 3) := by
    have h1 := Real.rpow_le_rpow (by positivity) hcube (by positivity : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_mul (by positivity), show (3 : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at h1
    exact h1
  have hpos2 : (0 : ℝ) < 10000 / 2453 := by norm_num
  have := inv_anti₀ hpos2 hge
  simpa using this

/-! ### 3. Claim 3: Exact Cubic-Hermite Dual Embayment Stress Tensor & `K₃(λ)` -/

/-- Exact 3D divergence-free equilibrium & free-boundary tractions of `embaymentHermiteStress`
(Theorem 3 Claim 3): `∇ · σ₁ = 0`, `σ_xx(0) = -σ̄`, `σ_xx(L) = 0`, `σ_xy(0) = σ_xy(L) = 0`,
and `σ_xz = σ_yz = σ_zz = 0`. -/
theorem law3_embaymentHermiteStress_admissible {sigBar L W : ℝ} (hL : L ≠ 0) (x : Vec3) :
    divTensor3 (embaymentHermiteStress sigBar L W) x = ![0, 0, 0] ∧
    (embaymentHermiteStress sigBar L W x).IsSymm ∧
    (x 0 = 0 → embaymentHermiteStress sigBar L W x 0 0 = -sigBar ∧
      embaymentHermiteStress sigBar L W x 0 1 = 0) ∧
    (x 0 = L → embaymentHermiteStress sigBar L W x 0 0 = 0 ∧
      embaymentHermiteStress sigBar L W x 0 1 = 0) := by
  have hdiv : divTensor3 (embaymentHermiteStress sigBar L W) x = ![0, 0, 0] := by
    have h00 : partial3 (fun y => embaymentHermiteStress sigBar L W y 0 0) 0 x =
        -(sigBar / L) * (-6 * (x 0 / L) + 6 * (x 0 / L) ^ 2) := by
      unfold partial3
      have hfun : (fun t => embaymentHermiteStress sigBar L W (Function.update x 0 t) 0 0) =
          fun t => -sigBar * (1 - 3 * (t / L) ^ 2 + 2 * (t / L) ^ 3) := by
        ext t; simp [embaymentHermiteStress]
      rw [hfun]
      have ht := (hasDerivAt_id' (x 0)).div_const L
      have h2 := (ht.fun_pow 2).const_mul (3 : ℝ)
      have h3 := (ht.fun_pow 3).const_mul (2 : ℝ)
      have hsum := ((hasDerivAt_const (x 0) (1 : ℝ)).fun_sub h2).fun_add h3
      have hd := hsum.const_mul (-sigBar)
      rw [hd.deriv]; norm_num; field_simp; ring
    have h01 : partial3 (fun y => embaymentHermiteStress sigBar L W y 0 1) 1 x =
        (sigBar / L) * (-6 * (x 0 / L) + 6 * (x 0 / L) ^ 2) := by
      unfold partial3
      have hfun : (fun t => embaymentHermiteStress sigBar L W (Function.update x 1 t) 0 1) =
          fun t => ((sigBar / L) * (-6 * (x 0 / L) + 6 * (x 0 / L) ^ 2)) * t := by
        ext t; simp [embaymentHermiteStress]
      rw [hfun]
      have hd := (hasDerivAt_id' (x 1)).const_mul ((sigBar / L) * (-6 * (x 0 / L) + 6 * (x 0 / L) ^ 2))
      simpa using hd.deriv
    have h02 : partial3 (fun y => embaymentHermiteStress sigBar L W y 0 2) 2 x = 0 := by
      unfold partial3; simp [embaymentHermiteStress]
    have h10 : partial3 (fun y => embaymentHermiteStress sigBar L W y 1 0) 0 x =
        (sigBar / L ^ 2) * (-6 + 12 * (x 0 / L)) * x 1 := by
      unfold partial3
      have hfun : (fun t => embaymentHermiteStress sigBar L W (Function.update x 0 t) 1 0) =
          fun t => (sigBar / L) * (-6 * (t / L) + 6 * (t / L) ^ 2) * x 1 := by
        ext t; simp [embaymentHermiteStress]
      rw [hfun]
      have ht := (hasDerivAt_id' (x 0)).div_const L
      have hd1 := (ht.const_mul (-6 : ℝ)).fun_add ((ht.fun_pow 2).const_mul (6 : ℝ))
      have hd2 := (hd1.const_mul (sigBar / L)).mul_const (x 1)
      rw [hd2.deriv]; simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; field_simp; ring
    have h11 : partial3 (fun y => embaymentHermiteStress sigBar L W y 1 1) 1 x =
        -(sigBar / L ^ 2) * (-6 + 12 * (x 0 / L)) * x 1 := by
      unfold partial3
      have hfun : (fun t => embaymentHermiteStress sigBar L W (Function.update x 1 t) 1 1) =
          fun t => -(sigBar / (2 * L ^ 2)) * (-6 + 12 * (x 0 / L)) * (t ^ 2 - W ^ 2 / 12) := by
        ext t; simp [embaymentHermiteStress]
      rw [hfun]
      have hd := (((hasDerivAt_id' (x 1)).fun_pow 2).sub_const (W ^ 2 / 12)).const_mul
        (-(sigBar / (2 * L ^ 2)) * (-6 + 12 * (x 0 / L)))
      rw [hd.deriv]; ring
    have h12 : partial3 (fun y => embaymentHermiteStress sigBar L W y 1 2) 2 x = 0 := by
      unfold partial3; simp [embaymentHermiteStress]
    have h2j : ∀ j : Fin 3, partial3 (fun y => embaymentHermiteStress sigBar L W y 2 j) j x = 0 := by
      intro j; fin_cases j <;> (unfold partial3; simp [embaymentHermiteStress])
    ext i
    fin_cases i
    · simp [divTensor3, Fin.sum_univ_three, h00, h01, h02]
    · simp [divTensor3, Fin.sum_univ_three, h10, h11, h12]
    · simp [divTensor3, Fin.sum_univ_three, h2j 0, h2j 1, h2j 2]
  refine ⟨hdiv, ?_, ?_, ?_⟩
  · ext i j; unfold embaymentHermiteStress; fin_cases i <;> fin_cases j <;> simp
  · intro hx0; simp [embaymentHermiteStress, hx0]
  · intro hxL; simp [embaymentHermiteStress, hxL, div_self hL]; norm_num

/-- Exact 3D deviatoric effective stress squared of a plane-stress tensor `(σ_xx, σ_yy, σ_xy)`:
`τₑ(dev σ)² = (1/3)(σ_xx² - σ_xx σ_yy + σ_yy²) + σ_xy²`. -/
theorem plane_stress_tauEffSq (sxx sxy syy : ℝ) :
    tauEffSq (dev (Matrix.of ![![sxx, sxy, 0], ![sxy, syy, 0], ![0, 0, 0]])) =
      (1 / 3 : ℝ) * (sxx ^ 2 - sxx * syy + syy ^ 2) + sxy ^ 2 := by
  unfold tauEffSq dev matInner
  simp only [Matrix.trace, Matrix.diag, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.of_apply, smul_eq_mul, Fin.sum_univ_three, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons,
    ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, sub_zero]
  ring

/-- Exact 2D polynomial integration yielding the degree-8 dual embayment polynomial `K₃(λ)`
(Theorem 3 Claim 3, Eq. (34)):
`∫_{u=0}^1 ∫_{v=-1/2}^{1/2} τₑ(σ₁(u, v))⁴ dv du = K₃(λ)`. -/
theorem law3_embaymentK3_integral (lam : ℝ) :
    (∫ u in (0 : ℝ)..1, ∫ v in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
      let g := 1 - 3 * u ^ 2 + 2 * u ^ 3
      let gp := -6 * u + 6 * u ^ 2
      let gpp := -6 + 12 * u
      let sxx := -g
      let sxy := gp * lam * v
      let syy := -(1 / 2 : ℝ) * gpp * lam ^ 2 * (v ^ 2 - 1 / 12)
      ((1 / 3 : ℝ) * (sxx ^ 2 - sxx * syy + syy ^ 2) + sxy ^ 2) ^ 2) =
    embaymentK3 lam := by
  have hint_v : ∀ u : ℝ,
      (∫ v in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
        let g := 1 - 3 * u ^ 2 + 2 * u ^ 3
        let gp := -6 * u + 6 * u ^ 2
        let gpp := -6 + 12 * u
        let sxx := -g
        let sxy := gp * lam * v
        let syy := -(1 / 2 : ℝ) * gpp * lam ^ 2 * (v ^ 2 - 1 / 12)
        ((1 / 3 : ℝ) * (sxx ^ 2 - sxx * syy + syy ^ 2) + sxy ^ 2) ^ 2) =
      lam ^ 8 * u ^ 4 / 105 - 2 * lam ^ 8 * u ^ 3 / 105 + lam ^ 8 * u ^ 2 / 70 -
      lam ^ 8 * u / 210 + lam ^ 8 / 1680 + 38 * lam ^ 6 * u ^ 6 / 63 -
      38 * lam ^ 6 * u ^ 5 / 21 + 59 * lam ^ 6 * u ^ 4 / 30 - 97 * lam ^ 6 * u ^ 3 / 105 +
      6 * lam ^ 6 * u ^ 2 / 35 - lam ^ 6 * u / 105 + lam ^ 6 / 630 +
      223 * lam ^ 4 * u ^ 8 / 15 - 892 * lam ^ 4 * u ^ 7 / 15 + 1342 * lam ^ 4 * u ^ 6 / 15 -
      908 * lam ^ 4 * u ^ 5 / 15 + 989 * lam ^ 4 * u ^ 4 / 60 - 17 * lam ^ 4 * u ^ 3 / 15 +
      11 * lam ^ 4 * u ^ 2 / 30 - lam ^ 4 * u / 15 + lam ^ 4 / 60 +
      8 * lam ^ 2 * u ^ 10 - 40 * lam ^ 2 * u ^ 9 + 74 * lam ^ 2 * u ^ 8 -
      52 * lam ^ 2 * u ^ 7 - 10 * lam ^ 2 * u ^ 6 + 32 * lam ^ 2 * u ^ 5 -
      10 * lam ^ 2 * u ^ 4 - 4 * lam ^ 2 * u ^ 3 + 2 * lam ^ 2 * u ^ 2 +
      16 * u ^ 12 / 9 - 32 * u ^ 11 / 3 + 24 * u ^ 10 - 184 * u ^ 9 / 9 -
      7 * u ^ 8 + 24 * u ^ 7 - 28 * u ^ 6 / 3 - 8 * u ^ 5 + 6 * u ^ 4 +
      8 * u ^ 3 / 9 - 4 * u ^ 2 / 3 + 1 / 9 := by
    intro u
    set c0 : ℝ := (4 * lam ^ 4 * u ^ 2 - 4 * lam ^ 4 * u + lam ^ 4 + 16 * lam ^ 2 * u ^ 4 -
      32 * lam ^ 2 * u ^ 3 + 12 * lam ^ 2 * u ^ 2 + 8 * lam ^ 2 * u - 4 * lam ^ 2 +
      64 * u ^ 6 - 192 * u ^ 5 + 144 * u ^ 4 + 64 * u ^ 3 - 96 * u ^ 2 + 16) ^ 2 / 2304
    set c2 : ℝ := lam ^ 2 * (-4 * lam ^ 2 * u ^ 2 + 4 * lam ^ 2 * u - lam ^ 2 +
      64 * u ^ 4 - 128 * u ^ 3 + 66 * u ^ 2 - 4 * u + 2) *
      (4 * lam ^ 4 * u ^ 2 - 4 * lam ^ 4 * u + lam ^ 4 + 16 * lam ^ 2 * u ^ 4 -
      32 * lam ^ 2 * u ^ 3 + 12 * lam ^ 2 * u ^ 2 + 8 * lam ^ 2 * u - 4 * lam ^ 2 +
      64 * u ^ 6 - 192 * u ^ 5 + 144 * u ^ 4 + 64 * u ^ 3 - 96 * u ^ 2 + 16) / 48
    set c4 : ℝ := 3 * lam ^ 4 * (16 * lam ^ 4 * u ^ 4 - 32 * lam ^ 4 * u ^ 3 +
      24 * lam ^ 4 * u ^ 2 - 8 * lam ^ 4 * u + lam ^ 4 - 320 * lam ^ 2 * u ^ 6 +
      960 * lam ^ 2 * u ^ 5 - 1056 * lam ^ 2 * u ^ 4 + 528 * lam ^ 2 * u ^ 3 -
      132 * lam ^ 2 * u ^ 2 + 24 * lam ^ 2 * u - 4 * lam ^ 2 + 2816 * u ^ 8 -
      11264 * u ^ 7 + 17024 * u ^ 6 - 11776 * u ^ 5 + 3592 * u ^ 4 - 544 * u ^ 3 +
      176 * u ^ 2 - 32 * u + 8) / 8
    set c6 : ℝ := 3 * lam ^ 6 * (2 * u - 1) ^ 2 * (-4 * lam ^ 2 * u ^ 2 +
      4 * lam ^ 2 * u - lam ^ 2 + 64 * u ^ 4 - 128 * u ^ 3 + 66 * u ^ 2 - 4 * u + 2)
    set c8 : ℝ := 9 * lam ^ 8 * (2 * u - 1) ^ 4
    have hderiv : ∀ v ∈ uIcc (-(1 / 2 : ℝ)) (1 / 2 : ℝ),
        HasDerivAt (fun v : ℝ =>
          c0 * v + (c2 / 3) * v ^ 3 + (c4 / 5) * v ^ 5 + (c6 / 7) * v ^ 7 + (c8 / 9) * v ^ 9)
          (let g := 1 - 3 * u ^ 2 + 2 * u ^ 3
           let gp := -6 * u + 6 * u ^ 2
           let gpp := -6 + 12 * u
           let sxx := -g
           let sxy := gp * lam * v
           let syy := -(1 / 2 : ℝ) * gpp * lam ^ 2 * (v ^ 2 - 1 / 12)
           ((1 / 3 : ℝ) * (sxx ^ 2 - sxx * syy + syy ^ 2) + sxy ^ 2) ^ 2) v := by
      intro v _
      have h1 := (hasDerivAt_id' v).const_mul c0
      have h3 := ((hasDerivAt_id' v).fun_pow 3).const_mul (c2 / 3)
      have h5 := ((hasDerivAt_id' v).fun_pow 5).const_mul (c4 / 5)
      have h7 := ((hasDerivAt_id' v).fun_pow 7).const_mul (c6 / 7)
      have h9 := ((hasDerivAt_id' v).fun_pow 9).const_mul (c8 / 9)
      convert (((h1.fun_add h3).fun_add h5).fun_add h7).fun_add h9 using 1
      dsimp only [c0, c2, c4, c6, c8]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    dsimp only [c0, c2, c4, c6, c8]
    ring
  simp_rw [hint_v]
  have houter : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ =>
        16 * u ^ 13 / 117 - 8 * u ^ 12 / 9 + u ^ 11 * (8 * lam ^ 2 / 11 + 24 / 11) +
        u ^ 10 * (-4 * lam ^ 2 - 92 / 45) + u ^ 9 * (223 * lam ^ 4 / 135 + 74 * lam ^ 2 / 9 - 7 / 9) +
        u ^ 8 * (-223 * lam ^ 4 / 30 - 13 * lam ^ 2 / 2 + 3) +
        u ^ 7 * (38 * lam ^ 6 / 441 + 1342 * lam ^ 4 / 105 - 10 * lam ^ 2 / 7 - 4 / 3) +
        u ^ 6 * (-19 * lam ^ 6 / 63 - 454 * lam ^ 4 / 45 + 16 * lam ^ 2 / 3 - 4 / 3) +
        u ^ 5 * (lam ^ 8 / 525 + 59 * lam ^ 6 / 150 + 989 * lam ^ 4 / 300 - 2 * lam ^ 2 + 6 / 5) +
        u ^ 4 * (-lam ^ 8 / 210 - 97 * lam ^ 6 / 420 - 17 * lam ^ 4 / 60 - lam ^ 2 + 2 / 9) +
        u ^ 3 * (lam ^ 8 / 210 + 2 * lam ^ 6 / 35 + 11 * lam ^ 4 / 90 + 2 * lam ^ 2 / 3 - 4 / 9) +
        u ^ 2 * (-lam ^ 8 / 420 - lam ^ 6 / 210 - lam ^ 4 / 30) +
        u * (lam ^ 8 / 1680 + lam ^ 6 / 630 + lam ^ 4 / 60 + 1 / 9))
        (lam ^ 8 * u ^ 4 / 105 - 2 * lam ^ 8 * u ^ 3 / 105 + lam ^ 8 * u ^ 2 / 70 -
         lam ^ 8 * u / 210 + lam ^ 8 / 1680 + 38 * lam ^ 6 * u ^ 6 / 63 -
         38 * lam ^ 6 * u ^ 5 / 21 + 59 * lam ^ 6 * u ^ 4 / 30 - 97 * lam ^ 6 * u ^ 3 / 105 +
         6 * lam ^ 6 * u ^ 2 / 35 - lam ^ 6 * u / 105 + lam ^ 6 / 630 +
         223 * lam ^ 4 * u ^ 8 / 15 - 892 * lam ^ 4 * u ^ 7 / 15 + 1342 * lam ^ 4 * u ^ 6 / 15 -
         908 * lam ^ 4 * u ^ 5 / 15 + 989 * lam ^ 4 * u ^ 4 / 60 - 17 * lam ^ 4 * u ^ 3 / 15 +
         11 * lam ^ 4 * u ^ 2 / 30 - lam ^ 4 * u / 15 + lam ^ 4 / 60 +
         8 * lam ^ 2 * u ^ 10 - 40 * lam ^ 2 * u ^ 9 + 74 * lam ^ 2 * u ^ 8 -
         52 * lam ^ 2 * u ^ 7 - 10 * lam ^ 2 * u ^ 6 + 32 * lam ^ 2 * u ^ 5 -
         10 * lam ^ 2 * u ^ 4 - 4 * lam ^ 2 * u ^ 3 + 2 * lam ^ 2 * u ^ 2 +
         16 * u ^ 12 / 9 - 32 * u ^ 11 / 3 + 24 * u ^ 10 - 184 * u ^ 9 / 9 -
         7 * u ^ 8 + 24 * u ^ 7 - 28 * u ^ 6 / 3 - 8 * u ^ 5 + 6 * u ^ 4 +
         8 * u ^ 3 / 9 - 4 * u ^ 2 / 3 + 1 / 9) u := by
    intro u _
    have h13 := (((hasDerivAt_id' u).fun_pow 13).const_mul (16 : ℝ)).div_const (117 : ℝ)
    have h12 := (((hasDerivAt_id' u).fun_pow 12).const_mul (8 : ℝ)).div_const (9 : ℝ)
    have h11 := ((hasDerivAt_id' u).fun_pow 11).mul_const (8 * lam ^ 2 / 11 + 24 / 11)
    have h10 := ((hasDerivAt_id' u).fun_pow 10).mul_const (-4 * lam ^ 2 - 92 / 45)
    have h9 := ((hasDerivAt_id' u).fun_pow 9).mul_const (223 * lam ^ 4 / 135 + 74 * lam ^ 2 / 9 - 7 / 9)
    have h8 := ((hasDerivAt_id' u).fun_pow 8).mul_const (-223 * lam ^ 4 / 30 - 13 * lam ^ 2 / 2 + 3)
    have h7 := ((hasDerivAt_id' u).fun_pow 7).mul_const (38 * lam ^ 6 / 441 + 1342 * lam ^ 4 / 105 - 10 * lam ^ 2 / 7 - 4 / 3)
    have h6 := ((hasDerivAt_id' u).fun_pow 6).mul_const (-19 * lam ^ 6 / 63 - 454 * lam ^ 4 / 45 + 16 * lam ^ 2 / 3 - 4 / 3)
    have h5 := ((hasDerivAt_id' u).fun_pow 5).mul_const (lam ^ 8 / 525 + 59 * lam ^ 6 / 150 + 989 * lam ^ 4 / 300 - 2 * lam ^ 2 + 6 / 5)
    have h4 := ((hasDerivAt_id' u).fun_pow 4).mul_const (-lam ^ 8 / 210 - 97 * lam ^ 6 / 420 - 17 * lam ^ 4 / 60 - lam ^ 2 + 2 / 9)
    have h3 := ((hasDerivAt_id' u).fun_pow 3).mul_const (lam ^ 8 / 210 + 2 * lam ^ 6 / 35 + 11 * lam ^ 4 / 90 + 2 * lam ^ 2 / 3 - 4 / 9)
    have h2 := ((hasDerivAt_id' u).fun_pow 2).mul_const (-lam ^ 8 / 420 - lam ^ 6 / 210 - lam ^ 4 / 30)
    have h1 := (hasDerivAt_id' u).mul_const (lam ^ 8 / 1680 + lam ^ 6 / 630 + lam ^ 4 / 60 + 1 / 9)
    convert (((((((((((h13.fun_sub h12).fun_add h11).fun_add h10).fun_add h9).fun_add h8).fun_add h7).fun_add h6).fun_add h5).fun_add h4).fun_add h3).fun_add h2).fun_add h1 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt houter ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  unfold embaymentK3
  ring

/-- Exact 2D polynomial integration yielding the linear constrained-end polynomial
`K_{3,lin}(λ) = 1/45 + (1/54) λ² + (1/80) λ⁴`. -/
theorem law3_embaymentK3Lin_integral (lam : ℝ) :
    (∫ u in (0 : ℝ)..1, ∫ v in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
      ((1 / 3 : ℝ) * (1 - u) ^ 2 + (lam * v) ^ 2) ^ 2) =
    embaymentK3Lin lam := by
  have hinner : ∀ u : ℝ,
      (∫ v in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
        ((1 / 3 : ℝ) * (1 - u) ^ 2 + (lam * v) ^ 2) ^ 2) =
      (1 / 9 : ℝ) * (1 - u) ^ 4 + (1 / 18 : ℝ) * lam ^ 2 * (1 - u) ^ 2 + (1 / 80 : ℝ) * lam ^ 4 := by
    intro u
    have hderiv : ∀ v ∈ uIcc (-(1 / 2 : ℝ)) (1 / 2 : ℝ),
        HasDerivAt (fun v : ℝ =>
          (1 / 9 : ℝ) * (1 - u) ^ 4 * v +
          (2 / 9 : ℝ) * (1 - u) ^ 2 * lam ^ 2 * v ^ 3 +
          (1 / 5 : ℝ) * lam ^ 4 * v ^ 5)
          (((1 / 3 : ℝ) * (1 - u) ^ 2 + (lam * v) ^ 2) ^ 2) v := by
      intro v _
      have h1 := (hasDerivAt_id' v).const_mul ((1 / 9 : ℝ) * (1 - u) ^ 4)
      have h2 := ((hasDerivAt_id' v).fun_pow 3).const_mul ((2 / 9 : ℝ) * (1 - u) ^ 2 * lam ^ 2)
      have h3 := ((hasDerivAt_id' v).fun_pow 5).const_mul ((1 / 5 : ℝ) * lam ^ 4)
      convert (h1.fun_add h2).fun_add h3 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    ring
  simp_rw [hinner]
  have houter : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ =>
        -(1 / 45 : ℝ) * (1 - u) ^ 5 -
        (1 / 54 : ℝ) * lam ^ 2 * (1 - u) ^ 3 +
        (1 / 80 : ℝ) * lam ^ 4 * u)
        ((1 / 9 : ℝ) * (1 - u) ^ 4 + (1 / 18 : ℝ) * lam ^ 2 * (1 - u) ^ 2 + (1 / 80 : ℝ) * lam ^ 4) u := by
    intro u _
    have hsub := (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)
    have h1 := (hsub.fun_pow 5).const_mul (-(1 / 45 : ℝ))
    have h2 := (hsub.fun_pow 3).const_mul ((1 / 54 : ℝ) * lam ^ 2)
    have h3 := (hasDerivAt_id' u).const_mul ((1 / 80 : ℝ) * lam ^ 4)
    convert (h1.fun_sub h2).fun_add h3 using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt houter ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  unfold embaymentK3Lin
  ring

/-- Short-embayment limit of the linear dual-to-1D-ceiling ratio at `n = 3`:
for every `λ > 0`, the ratio is strictly `< 1` and approaches `1` as `λ → ∞`. -/
theorem law3_linear_ratio_lt_one_and_limit :
    (∀ lam : ℝ, 0 < lam →
      ((lam ^ 4 / 80) / embaymentK3Lin lam) ^ ((1 : ℝ) / 3) < 1) ∧
    Tendsto (fun lam : ℝ => ((lam ^ 4 / 80) / embaymentK3Lin lam) ^ ((1 : ℝ) / 3))
      atTop (𝓝 1) := by
  refine ⟨?_, ?_⟩
  · intro lam hlam
    have hKpos : 0 < embaymentK3Lin lam := by unfold embaymentK3Lin; positivity
    have hlt : (lam ^ 4 / 80) / embaymentK3Lin lam < 1 := by
      rw [div_lt_one hKpos]
      unfold embaymentK3Lin
      have h1 : (0 : ℝ) < 1 / 45 := by norm_num
      have h2 : 0 ≤ (1 / 54 : ℝ) * lam ^ 2 := by positivity
      linarith
    exact Real.rpow_lt_one (by positivity) hlt (by norm_num)
  · have hlim : Tendsto (fun lam : ℝ => (lam ^ 4 / 80) / embaymentK3Lin lam) atTop (𝓝 1) := by
      have heq : ∀ᶠ lam : ℝ in atTop,
          (lam ^ 4 / 80) / embaymentK3Lin lam =
            (1 / 80 : ℝ) / ((1 / 45 : ℝ) * (lam ^ 4)⁻¹ + (1 / 54 : ℝ) * (lam ^ 2)⁻¹ + 1 / 80) := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with lam hlam
        unfold embaymentK3Lin
        have hne : lam ≠ 0 := ne_of_gt hlam
        field_simp
      rw [Filter.tendsto_congr' heq]
      have ht4 : Tendsto (fun lam : ℝ => (lam ^ 4)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 4 ≠ 0))
      have ht2 : Tendsto (fun lam : ℝ => (lam ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      have hden : Tendsto (fun lam : ℝ =>
          (1 / 45 : ℝ) * (lam ^ 4)⁻¹ + (1 / 54 : ℝ) * (lam ^ 2)⁻¹ + 1 / 80)
          atTop (𝓝 (1 / 80)) := by
        simpa using ((ht4.const_mul (1 / 45 : ℝ)).add (ht2.const_mul (1 / 54 : ℝ))).add_const (1 / 80 : ℝ)
      have hres := (tendsto_const_nhds (x := (1 / 80 : ℝ))).div hden (by norm_num : (1 / 80 : ℝ) ≠ 0)
      rw [div_self (by norm_num : (1 / 80 : ℝ) ≠ 0)] at hres
      exact hres
    have hrpow : ContinuousAt (fun x : ℝ => x ^ ((1 : ℝ) / 3)) 1 :=
      Real.continuousAt_rpow_const 1 _ (Or.inl one_ne_zero)
    have hcomp := hrpow.tendsto.comp hlim
    simpa [Function.comp_def, Real.one_rpow] using hcomp

end GlenStokesIceLaw
