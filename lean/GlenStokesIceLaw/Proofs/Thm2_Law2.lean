-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import GlenStokesIceLaw.Defs
public import GlenStokesIceLaw.Proofs.Prop1_Duality
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.MeanInequalitiesPow

@[expose] public section

/-!
# Theorem 2 (Law 2): 3D Non-Newtonian p-Capacity, Basal Rumples, and M-Pinning Fragmentation

This file proves the analytical, integral, scaling, and fragmentation results of Theorem 2 (`thm:law2`):
1. Claim 1 (Piercing ice rise, `n > 1` + `n = 1` Stokes-paradox recovery):
   - Exact angular integrals `I_2 = π`, `I_4 = 3π/4`, `J_3 = 2/3`, `J_5 = 8/15`.
   - Exact 3D Flamant equilibrium, radial integral
     `∫_{r_in}^{R_out} ρ^(-n) dρ = r_in^(1-n) (1 - (r_in/R_out)^(n-1)) / (n-1)`,
     giving `c_-^{3D}(3) = (12π³)^(1/3) > 7.1924` and `c_-^{2D}(3) = (64π³/3)^(1/3) > 8.7130`.
   - Exact `n = 1` logarithmic streamfunction upper bound (Eq. (26)):
     exact integrals `I₁ = 6/5`, `I₂ = 12`, and `2π B H U (6/(5 L_R) + 3/L_R³) → 0`.
2. Claim 2 (Submerged 3D basal rumple `r^((2n-1)/n)` & `O(r/H)` suppression):
   - Exact `C_{3,-}(3) = (100π³/9)^(1/3) > 7.0102` and `C_{3,-}(1) = π`.
   - Sphere-drag reflection factor `6π · 4^(-1/3) ∈ (11.8744, 11.8746)` giving
     `X(1/3) ≤ 18.230 / (6π · 4^(-1/3)) < 1.5353`.
   - Exact `O(r/H)` suppression ratio `F_rumple / F_rise ≤ (C_{3,+}(n) / c_-^{3D}(n)) (r_out / H) (r_out/r_in)^((n-1)/n)`.
3. Claim 3 (`M`-pinning fragmentation `M^((n+1)/(2n))` ceiling, Eq. (29)):
   - Exact discrete Hölder bound `∑_{j=1}^M r_j^((n-1)/n) ≤ (A_tot/π)^((n-1)/(2n)) M^((n+1)/(2n))`.
   - Certified `n = 3, λ = 3` relative ceilings `27.436 / c_-^{3D}(3) < 3.815` and
     `27.436 / c_-^{2D}(3) < 3.149`.
-/

open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace GlenStokesIceLaw

/-! ### 1. Exact Angular Integrals `I_2`, `I_4`, `J_3`, `J_5` -/

theorem angularI_two : angularI 2 = Real.pi := by
  unfold angularI
  have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos θ| ^ (2 : ℝ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ) ^ 2 := by
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [Real.rpow_two, sq_abs]
  rw [hcongr]
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun θ : ℝ => θ / 2 + Real.sin (2 * θ) / 4) ((Real.cos θ) ^ 2) θ := by
    intro θ _
    have h1 := (hasDerivAt_id' θ).div_const (2 : ℝ)
    have hm := (hasDerivAt_id' θ).const_mul (2 : ℝ)
    have hs : HasDerivAt (fun θ : ℝ => Real.sin (2 * θ)) (Real.cos (2 * θ) * 2) θ := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sin (2 * θ)).comp θ hm
    have h2 := hs.div_const (4 : ℝ)
    convert h1.fun_add h2 using 1
    have hc := Real.cos_two_mul θ
    linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  have hs4 : Real.sin (2 * (2 * Real.pi)) = 0 := by
    have : 2 * (2 * Real.pi) = (4 : ℤ) * Real.pi := by push_cast; ring
    rw [this, Real.sin_int_mul_pi]
  rw [hs4]; simp

theorem angularI_four : angularI 4 = (3 / 4 : ℝ) * Real.pi := by
  unfold angularI
  have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos θ| ^ (4 : ℝ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ) ^ 4 := by
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
    have hev : |Real.cos θ| ^ (4 : ℕ) = ((|Real.cos θ| ^ 2) ^ 2) := by ring
    rw [hev, sq_abs]; ring
  rw [hcongr]
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun θ : ℝ => (3 / 8 : ℝ) * θ + (1 / 4 : ℝ) * Real.sin (2 * θ) +
          (1 / 32 : ℝ) * Real.sin (4 * θ)) ((Real.cos θ) ^ 4) θ := by
    intro θ _
    have h1 := (hasDerivAt_id' θ).const_mul (3 / 8 : ℝ)
    have hs2 : HasDerivAt (fun θ : ℝ => Real.sin (2 * θ)) (Real.cos (2 * θ) * 2) θ := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sin (2 * θ)).comp θ ((hasDerivAt_id' θ).const_mul (2 : ℝ))
    have h2 := hs2.const_mul (1 / 4 : ℝ)
    have hs4 : HasDerivAt (fun θ : ℝ => Real.sin (4 * θ)) (Real.cos (4 * θ) * 4) θ := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sin (4 * θ)).comp θ ((hasDerivAt_id' θ).const_mul (4 : ℝ))
    have h3 := hs4.const_mul (1 / 32 : ℝ)
    convert (h1.fun_add h2).fun_add h3 using 1
    have hc2 := Real.cos_two_mul θ
    have hc4 : Real.cos (4 * θ) = 2 * (Real.cos (2 * θ)) ^ 2 - 1 := by
      rw [show 4 * θ = 2 * (2 * θ) by ring, Real.cos_two_mul]
    rw [hc4, hc2]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  have hs4 : Real.sin (2 * (2 * Real.pi)) = 0 := by
    have : 2 * (2 * Real.pi) = (4 : ℤ) * Real.pi := by push_cast; ring
    rw [this, Real.sin_int_mul_pi]
  have hs8 : Real.sin (4 * (2 * Real.pi)) = 0 := by
    have : 4 * (2 * Real.pi) = (8 : ℤ) * Real.pi := by push_cast; ring
    rw [this, Real.sin_int_mul_pi]
  rw [hs4, hs8]; simp; ring

theorem angularJ_three : angularJ 3 = 2 / 3 := by
  unfold angularJ
  have hcongr : (∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ) ^ (3 : ℝ)) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ) ^ (3 : ℕ) := by
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  rw [hcongr]
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun θ : ℝ => -Real.cos θ + (1 / 3 : ℝ) * (Real.cos θ) ^ 3)
        ((Real.sin θ) ^ 3) θ := by
    intro θ _
    have h1 := (Real.hasDerivAt_cos θ).fun_neg
    have h2 := ((Real.hasDerivAt_cos θ).fun_pow 3).const_mul (1 / 3 : ℝ)
    convert h1.fun_add h2 using 1
    have hp := Real.sin_sq_add_cos_sq θ
    linear_combination (Real.sin θ) * hp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  simp [Real.cos_pi_div_two]; norm_num

theorem angularJ_five : angularJ 5 = 8 / 15 := by
  unfold angularJ
  have hcongr : (∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ) ^ (5 : ℝ)) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ) ^ (5 : ℕ) := by
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [show (5 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast]
  rw [hcongr]
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun θ : ℝ => -Real.cos θ + (2 / 3 : ℝ) * (Real.cos θ) ^ 3 -
          (1 / 5 : ℝ) * (Real.cos θ) ^ 5) ((Real.sin θ) ^ 5) θ := by
    intro θ _
    have h1 := (Real.hasDerivAt_cos θ).fun_neg
    have h2 := ((Real.hasDerivAt_cos θ).fun_pow 3).const_mul (2 / 3 : ℝ)
    have h3 := ((Real.hasDerivAt_cos θ).fun_pow 5).const_mul (1 / 5 : ℝ)
    convert (h1.fun_add h2).fun_sub h3 using 1
    have hp := Real.sin_sq_add_cos_sq θ
    linear_combination (Real.sin θ * (1 + (Real.sin θ) ^ 2 - (Real.cos θ) ^ 2)) * hp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  simp [Real.cos_pi_div_two]; norm_num

/-! ### 2. Exact Dual Lower Constants (`c_-^{3D}(3)`, `c_-^{2D}(3)`, `C_{3,-}(3)`, `C_{3,-}(1)`) -/

/-- Exact evaluation and outward certification of `c_-^{3D}(3) = (12 π³)^(1/3) > 7.1924` (Eq. (24)). -/
theorem law2_cMinus3D_n3 :
    cMinus3D 3 = (12 * Real.pi ^ 3) ^ ((1 : ℝ) / 3) ∧
    (71924 : ℝ) / 10000 < cMinus3D 3 := by
  have heq : cMinus3D 3 = (12 * Real.pi ^ 3) ^ ((1 : ℝ) / 3) := by
    unfold cMinus3D
    have h4 : (3 + 1 : ℝ) = 4 := by norm_num
    rw [h4, angularI_four]
    congr 1
    have hpow : (Real.sqrt 3 * Real.pi) ^ (4 : ℝ) = 9 * Real.pi ^ 4 := by
      rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast, mul_pow]
      have hsq : (Real.sqrt 3) ^ (4 : ℕ) = ((Real.sqrt 3) ^ 2) ^ 2 := by ring
      rw [hsq, Real.sq_sqrt (by norm_num)]; ring
    rw [hpow]
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp; ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hpi : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi3 : (3.141592 : ℝ) ^ 3 < Real.pi ^ 3 := by
    have hsq : (3.141592 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
    nlinarith
  have hcube : ((71924 : ℝ) / 10000) ^ (3 : ℝ) < 12 * Real.pi ^ 3 := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    nlinarith
  have hlt := Real.rpow_lt_rpow (by positivity) hcube (by norm_num : (0 : ℝ) < 1 / 3)
  rw [← Real.rpow_mul (by positivity)] at hlt
  norm_num at hlt
  linarith

/-- Exact evaluation and outward certification of `c_-^{2D}(3) = (64 π³ / 3)^(1/3) > 8.7130`. -/
theorem law2_cMinus2D_n3 :
    cMinus2D 3 = ((64 : ℝ) / 3 * Real.pi ^ 3) ^ ((1 : ℝ) / 3) ∧
    (87130 : ℝ) / 10000 < cMinus2D 3 := by
  have heq : cMinus2D 3 = ((64 : ℝ) / 3 * Real.pi ^ 3) ^ ((1 : ℝ) / 3) := by
    unfold cMinus2D
    have h4 : (3 + 1 : ℝ) = 4 := by norm_num
    rw [h4, angularI_four]
    congr 1
    rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp; ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hpi : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi3 : (3.141592 : ℝ) ^ 3 < Real.pi ^ 3 := by
    have hsq : (3.141592 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
    nlinarith
  have hcube : ((87130 : ℝ) / 10000) ^ (3 : ℝ) < (64 : ℝ) / 3 * Real.pi ^ 3 := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    nlinarith
  have hlt := Real.rpow_lt_rpow (by positivity) hcube (by norm_num : (0 : ℝ) < 1 / 3)
  rw [← Real.rpow_mul (by positivity)] at hlt
  norm_num at hlt
  linarith

/-- Exact evaluation and outward certification of `C_{3,-}(3) = (100 π³ / 9)^(1/3) > 7.0102`
and `C_{3,-}(1) = π` (Eq. (28)). -/
theorem law2_C3Minus_n3_and_n1 :
    C3Minus 3 = ((100 : ℝ) / 9 * Real.pi ^ 3) ^ ((1 : ℝ) / 3) ∧
    (70102 : ℝ) / 10000 < C3Minus 3 ∧
    C3Minus 1 = Real.pi := by
  have heq3 : C3Minus 3 = ((100 : ℝ) / 9 * Real.pi ^ 3) ^ ((1 : ℝ) / 3) := by
    unfold C3Minus
    have h4 : (3 + 1 : ℝ) = 4 := by norm_num
    have h5 : (3 + 2 : ℝ) = 5 := by norm_num
    rw [h4, h5, angularI_four, angularJ_five]
    congr 1
    rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast, div_pow]
    have hsq : (Real.sqrt 3) ^ (4 : ℕ) = ((Real.sqrt 3) ^ 2) ^ 2 := by ring
    rw [hsq, Real.sq_sqrt (by norm_num)]
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp; ring
  have hgt : (70102 : ℝ) / 10000 < C3Minus 3 := by
    rw [heq3]
    have hpi : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
    have hpi3 : (3.141592 : ℝ) ^ 3 < Real.pi ^ 3 := by
      have hsq : (3.141592 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
      nlinarith
    have hcube : ((70102 : ℝ) / 10000) ^ (3 : ℝ) < (100 : ℝ) / 9 * Real.pi ^ 3 := by
      rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      nlinarith
    have hlt := Real.rpow_lt_rpow (by positivity) hcube (by norm_num : (0 : ℝ) < 1 / 3)
    rw [← Real.rpow_mul (by positivity)] at hlt
    norm_num at hlt
    linarith
  have heq1 : C3Minus 1 = Real.pi := by
    unfold C3Minus
    have h2 : (1 + 1 : ℝ) = 2 := by norm_num
    have h3 : (1 + 2 : ℝ) = 3 := by norm_num
    rw [h2, h3, angularI_two, angularJ_three]
    rw [div_one, Real.rpow_one, Real.rpow_two, div_pow, Real.sq_sqrt (by norm_num)]
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp; ring
  exact ⟨heq3, hgt, heq1⟩

/-! ### 3. Exact Flamant & Boussinesq–Cerruti Radial Integrals and `n = 1` Stokes Paradox -/

/-- Exact Flamant radial integral (`n > 1`, `0 < r_in < R_out`):
`∫_{r_in}^{R_out} ρ^(-n) dρ = r_in^(1-n) (1 - (r_in/R_out)^(n-1)) / (n - 1)`. -/
theorem law2_flamant_radial_integral {n r_in R_out : ℝ}
    (hn : 1 < n) (hr : 0 < r_in) (hR : r_in < R_out) :
    (∫ ρ in r_in..R_out, ρ ^ (-n)) =
      r_in ^ (1 - n) * (1 - (r_in / R_out) ^ (n - 1)) / (n - 1) := by
  have hR0 : 0 < R_out := lt_trans hr hR
  have hderiv : ∀ ρ ∈ uIcc r_in R_out,
      HasDerivAt (fun ρ : ℝ => ρ ^ (1 - n) / (1 - n)) (ρ ^ (-n)) ρ := by
    intro ρ hρ
    rw [Set.uIcc_of_le (le_of_lt hR)] at hρ
    have hρ0 : 0 < ρ := lt_of_lt_of_le hr hρ.1
    have hd := (Real.hasDerivAt_rpow_const (x := ρ) (p := 1 - n) (Or.inl (ne_of_gt hρ0))).div_const (1 - n)
    convert hd using 1
    have hne : 1 - n ≠ 0 := by linarith
    have hexp : 1 - n - 1 = -n := by ring
    rw [hexp]; field_simp
  have hcont : ContinuousOn (fun ρ : ℝ => ρ ^ (-n)) (uIcc r_in R_out) := by
    rw [Set.uIcc_of_le (le_of_lt hR)]
    intro ρ hρ
    have hρ0 : 0 < ρ := lt_of_lt_of_le hr hρ.1
    exact (Real.continuousAt_rpow_const ρ (-n) (Or.inl (ne_of_gt hρ0))).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  rw [Real.div_rpow (le_of_lt hr) (le_of_lt hR0)]
  have h1 : r_in ^ (1 - n) * (r_in ^ (n - 1) / R_out ^ (n - 1)) = R_out ^ (1 - n) := by
    have hprod : r_in ^ (1 - n) * r_in ^ (n - 1) = 1 := by
      rw [← Real.rpow_add hr]; ring_nf; exact Real.rpow_zero _
    have hRinv : (R_out ^ (n - 1))⁻¹ = R_out ^ (1 - n) := by
      rw [← Real.rpow_neg (le_of_lt hR0)]; congr 1; ring
    calc r_in ^ (1 - n) * (r_in ^ (n - 1) / R_out ^ (n - 1))
        = (r_in ^ (1 - n) * r_in ^ (n - 1)) * (R_out ^ (n - 1))⁻¹ := by ring
      _ = 1 * R_out ^ (1 - n) := by rw [hprod, hRinv]
      _ = R_out ^ (1 - n) := one_mul _
  have hne : n - 1 ≠ 0 := by linarith
  have hne2 : 1 - n ≠ 0 := by linarith
  rw [mul_sub, mul_one, h1]
  field_simp; ring

/-- Exact `n = 1` logarithmic streamfunction trial integrals `I₁ = 6/5` and `I₂ = 12`
proving the upper half of the Newtonian 2D Stokes paradox (Eq. (26)). -/
theorem law2_stokes_paradox_n1_upper {B H U r_out : ℝ} (hr : 0 < r_out) :
    (∫ s in (0 : ℝ)..1, (6 * s - 6 * s ^ 2) ^ 2) = 6 / 5 ∧
    (∫ s in (0 : ℝ)..1, (6 - 12 * s) ^ 2) = 12 ∧
    Tendsto (fun R_in : ℝ =>
      2 * Real.pi * B * H * U * (6 / (5 * Real.log (R_in / r_out)) +
        3 / (Real.log (R_in / r_out)) ^ 3)) atTop (𝓝 0) := by
  refine ⟨?_, ?_, ?_⟩
  · have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => 12 * s ^ 3 - 18 * s ^ 4 + (36 / 5 : ℝ) * s ^ 5)
          ((6 * s - 6 * s ^ 2) ^ 2) s := by
      intro s _
      have h3 := ((hasDerivAt_id' s).fun_pow 3).const_mul (12 : ℝ)
      have h4 := ((hasDerivAt_id' s).fun_pow 4).const_mul (18 : ℝ)
      have h5 := ((hasDerivAt_id' s).fun_pow 5).const_mul (36 / 5 : ℝ)
      convert (h3.fun_sub h4).fun_add h5 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous (fun s : ℝ => (6 * s - 6 * s ^ 2) ^ 2)).intervalIntegrable 0 1)]
    norm_num
  · have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => 36 * s - 72 * s ^ 2 + 48 * s ^ 3)
          ((6 - 12 * s) ^ 2) s := by
      intro s _
      have h1 := (hasDerivAt_id' s).const_mul (36 : ℝ)
      have h2 := ((hasDerivAt_id' s).fun_pow 2).const_mul (72 : ℝ)
      have h3 := ((hasDerivAt_id' s).fun_pow 3).const_mul (48 : ℝ)
      convert (h1.fun_sub h2).fun_add h3 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous (fun s : ℝ => (6 - 12 * s) ^ 2)).intervalIntegrable 0 1)]
    norm_num
  · have hlog : Tendsto (fun R_in : ℝ => Real.log (R_in / r_out)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const hr)
    have ht1 : Tendsto (fun R_in : ℝ => 6 / (5 * Real.log (R_in / r_out))) atTop (𝓝 0) := by
      have hinv := tendsto_inv_atTop_zero.comp hlog
      have : (fun R_in : ℝ => 6 / (5 * Real.log (R_in / r_out))) =
          fun R_in => (6 / 5 : ℝ) * (Real.log (R_in / r_out))⁻¹ := by ext R; ring
      rw [this]; simpa using hinv.const_mul (6 / 5 : ℝ)
    have ht3 : Tendsto (fun R_in : ℝ => 3 / (Real.log (R_in / r_out)) ^ 3) atTop (𝓝 0) := by
      have hinv := tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp hlog)
      have : (fun R_in : ℝ => 3 / (Real.log (R_in / r_out)) ^ 3) =
          fun R_in => (3 : ℝ) * ((Real.log (R_in / r_out)) ^ 3)⁻¹ := by ext R; ring
      rw [this]; simpa using hinv.const_mul (3 : ℝ)
    simpa using (ht1.add ht3).const_mul (2 * Real.pi * B * H * U)

/-! ### 4. Sphere-Drag Reflection Constant & `O(r/H)` Suppression Ratio -/

/-- Certified sphere-drag reflection prefactor `6π · 4^(-1/3) ∈ (11.8744, 11.8746)` and
`X(1/3) ≤ 18.230 / (6π · 4^(-1/3)) < 1.5353` (Theorem 2 Claim 2). -/
theorem law2_sphere_reflection_X13 :
    let prefac := 6 * Real.pi * (4 : ℝ) ^ (-(1 / 3 : ℝ))
    (118744 : ℝ) / 10000 < prefac ∧ prefac < (118746 : ℝ) / 10000 ∧
    (18230 : ℝ) / 1000 / prefac < (15353 : ℝ) / 10000 := by
  intro prefac
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
  have h4inv : (4 : ℝ) ^ (-(1 / 3 : ℝ)) = ((4 : ℝ) ^ ((1 : ℝ) / 3))⁻¹ :=
    Real.rpow_neg (by norm_num) _
  have h4_lo : (1.58740 : ℝ) < (4 : ℝ) ^ ((1 : ℝ) / 3) := by
    have hcube : (1.58740 : ℝ) ^ (3 : ℝ) < 4 := by
      rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
    have hlt := Real.rpow_lt_rpow (by positivity) hcube (by norm_num : (0 : ℝ) < 1 / 3)
    rw [← Real.rpow_mul (by positivity)] at hlt; norm_num at hlt; linarith
  have h4_hi : (4 : ℝ) ^ ((1 : ℝ) / 3) < (1.58741 : ℝ) := by
    have hcube : (4 : ℝ) < (1.58741 : ℝ) ^ (3 : ℝ) := by
      rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
    have hlt := Real.rpow_lt_rpow (by norm_num) hcube (by norm_num : (0 : ℝ) < 1 / 3)
    rw [← Real.rpow_mul (by positivity)] at hlt; norm_num at hlt; linarith
  have hlo : (118744 : ℝ) / 10000 < prefac := by
    unfold prefac; rw [h4inv, ← div_eq_mul_inv, lt_div_iff₀ h4pos]
    nlinarith
  have hhi : prefac < (118746 : ℝ) / 10000 := by
    unfold prefac; rw [h4inv, ← div_eq_mul_inv, div_lt_iff₀ h4pos]
    nlinarith
  have hX : (18230 : ℝ) / 1000 / prefac < (15353 : ℝ) / 10000 := by
    have hp0 : 0 < prefac := by linarith
    rw [div_lt_iff₀ hp0]
    nlinarith
  exact ⟨hlo, hhi, hX⟩

/-- Exact `O(r/H)` rumple-to-rise suppression ratio (Theorem 2 Claim 2):
whenever `0 ≤ Frumple ≤ C_{3,+}(n) B U^(1/n) r_out^((2n-1)/n)` and
`F_rise ≥ c_-^{3D}(n) B H U^(1/n) r_in^((n-1)/n)` with positive parameters,
`F_rumple / F_rise ≤ (C_{3,+}(n) / c_-^{3D}(n)) * (r_out / H) * (r_out / r_in)^((n-1)/n)`. -/
theorem law2_rumple_over_rise_suppression
    {n B H U r_in r_out C3p cm3 Frumple Frise : ℝ}
    (hn : 1 < n) (hB : 0 < B) (hH : 0 < H) (hU : 0 < U)
    (hrin : 0 < r_in) (hrout : 0 < r_out) (hC3p : 0 ≤ C3p) (hcm : 0 < cm3)
    (h_up : Frumple ≤ C3p * B * U ^ (1 / n) * r_out ^ ((2 * n - 1) / n))
    (h_lo : cm3 * B * H * U ^ (1 / n) * r_in ^ ((n - 1) / n) ≤ Frise) :
    Frumple / Frise ≤ (C3p / cm3) * (r_out / H) * (r_out / r_in) ^ ((n - 1) / n) := by
  have hU_pos : 0 < U ^ (1 / n) := Real.rpow_pos_of_pos hU _
  have hrin_p : 0 < r_in ^ ((n - 1) / n) := Real.rpow_pos_of_pos hrin _
  have hrout_p : 0 < r_out ^ ((2 * n - 1) / n) := Real.rpow_pos_of_pos hrout _
  have hden_pos : 0 < cm3 * B * H * U ^ (1 / n) * r_in ^ ((n - 1) / n) := by positivity
  have hFrise_pos : 0 < Frise := lt_of_lt_of_le hden_pos h_lo
  have hnum_nn : 0 ≤ C3p * B * U ^ (1 / n) * r_out ^ ((2 * n - 1) / n) := by positivity
  have hsplit : r_out ^ ((2 * n - 1) / n) = r_out * r_out ^ ((n - 1) / n) := by
    have h1 : (2 * n - 1) / n = 1 + (n - 1) / n := by
      have : n ≠ 0 := by linarith
      field_simp; ring
    rw [h1, Real.rpow_add hrout, Real.rpow_one]
  calc Frumple / Frise
      ≤ (C3p * B * U ^ (1 / n) * r_out ^ ((2 * n - 1) / n)) / Frise :=
        div_le_div_of_nonneg_right h_up (le_of_lt hFrise_pos)
    _ ≤ (C3p * B * U ^ (1 / n) * r_out ^ ((2 * n - 1) / n)) /
          (cm3 * B * H * U ^ (1 / n) * r_in ^ ((n - 1) / n)) :=
        div_le_div_of_nonneg_left hnum_nn hden_pos h_lo
    _ = (C3p / cm3) * (r_out / H) * (r_out / r_in) ^ ((n - 1) / n) := by
        rw [hsplit, Real.div_rpow (le_of_lt hrout) (le_of_lt hrin)]
        have hBne : B ≠ 0 := ne_of_gt hB
        have hUne : U ^ (1 / n) ≠ 0 := ne_of_gt hU_pos
        have hHne : H ≠ 0 := ne_of_gt hH
        have hcmne : cm3 ≠ 0 := ne_of_gt hcm
        have hrne : r_in ^ ((n - 1) / n) ≠ 0 := ne_of_gt hrin_p
        field_simp

/-! ### 5. Claim 3: `M`-Pinning Fragmentation `M^((n+1)/(2n))` Ceiling (Eq. (29)) -/

/-- Exact discrete Hölder fragmentation inequality (Theorem 2 Claim 3, Eq. (29)):
for any `M ≥ 1` pinning radii `r : Fin M → ℝ` (`r j ≥ 0`), `n > 1`, and
`A_tot = ∑ j, π (r j)²`:
`∑ j : Fin M, (r j)^((n - 1) / n) ≤ (A_tot / π)^((n - 1) / (2 n)) * (M : ℝ)^((n + 1) / (2 n))`. -/
theorem law2_fragmentation_holder {M : ℕ} {n : ℝ} (hn : 1 < n)
    (r : Fin M → ℝ) (hr : ∀ j, 0 ≤ r j) :
    (∑ j : Fin M, (r j) ^ ((n - 1) / n)) ≤
      ((∑ j : Fin M, Real.pi * (r j) ^ 2) / Real.pi) ^ ((n - 1) / (2 * n)) *
        (M : ℝ) ^ ((n + 1) / (2 * n)) := by
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hAtot : (∑ j : Fin M, Real.pi * (r j) ^ 2) / Real.pi = ∑ j : Fin M, (r j) ^ 2 := by
    rw [← Finset.mul_sum, mul_div_cancel_left₀ _ hpi]
  rw [hAtot]
  set q1 : ℝ := (2 * n) / (n - 1)
  set q2 : ℝ := (2 * n) / (n + 1)
  have hconj : Real.HolderConjugate q1 q2 := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · unfold q1; rw [one_lt_div (by linarith)]; linarith
    · unfold q1 q2
      have h1 : n - 1 ≠ 0 := by linarith
      have h2 : n + 1 ≠ 0 := by linarith
      have h3 : n ≠ 0 := by linarith
      field_simp; ring
  have h := Real.inner_le_Lp_mul_Lq (Finset.univ : Finset (Fin M))
    (fun j => (r j) ^ ((n - 1) / n)) (fun _ => (1 : ℝ)) hconj
  have hlhs : (∑ j : Fin M, (r j) ^ ((n - 1) / n) * 1) = ∑ j : Fin M, (r j) ^ ((n - 1) / n) := by
    simp
  have hterm1 : (∑ j : Fin M, |(r j) ^ ((n - 1) / n)| ^ q1) = ∑ j : Fin M, (r j) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [abs_of_nonneg (Real.rpow_nonneg (hr j) _), ← Real.rpow_mul (hr j)]
    have hexp : (n - 1) / n * q1 = 2 := by
      unfold q1
      have hn0 : n ≠ 0 := by linarith
      have hn1 : n - 1 ≠ 0 := by linarith
      field_simp
    rw [hexp, Real.rpow_two]
  have hterm2 : (∑ _j : Fin M, |(1 : ℝ)| ^ q2) = (M : ℝ) := by
    simp
  have hinv1 : 1 / q1 = (n - 1) / (2 * n) := by
    unfold q1; exact one_div_div (2 * n) (n - 1)
  have hinv2 : 1 / q2 = (n + 1) / (2 * n) := by
    unfold q2; exact one_div_div (2 * n) (n + 1)
  rw [hlhs, hterm1, hterm2, hinv1, hinv2] at h
  exact h

/-- Certified `n = 3, λ = 3` relative fragmentation ratios (`27.436 / c_-^{3D}(3) < 3.815`
and `27.436 / c_-^{2D}(3) < 3.149`). -/
theorem law2_fragmentation_ratios_lam3 :
    (27436 : ℝ) / 1000 / cMinus3D 3 < (3815 : ℝ) / 1000 ∧
    (27436 : ℝ) / 1000 / cMinus2D 3 < (3149 : ℝ) / 1000 := by
  have h3 := law2_cMinus3D_n3.2
  have h2 := law2_cMinus2D_n3.2
  constructor
  · rw [div_lt_iff₀ (by linarith)]; nlinarith
  · rw [div_lt_iff₀ (by linarith)]; nlinarith

end GlenStokesIceLaw
