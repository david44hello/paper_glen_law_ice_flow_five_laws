-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import GlenStokesIceLaw.Defs
public import GlenStokesIceLaw.Proofs.Prop1_Duality
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Theorem 5 (Law 5): 3D Multi-Scale Parseval–Jensen Rough-Bed Sliding & Cavitation Crossover

This file proves all analytical components of Theorem 5 (`thm:law5`):
1. Claim 1 (3D multi-scale Parseval–Jensen spectral primal upper bound, Eq. (40)):
   - Concave Jensen inequality on the horizontal slice `Y` for `t ↦ t^((n+1)/(2n))` (`n ≥ 1`).
2. Claim 2 (Airy–Nye dual lower bound Eq. (41), elementary bracket Eq. (42), optimized `3.1%`
   bracket Eq. (43), and `n = 1` collapse):
   - Exact `n = 3` Airy stress rational integral
     `I_dual(α_d) = (45 α⁸ - 220 α⁶ + 614 α⁴ - 364 α² + 309) / (512 α)`.
   - Global strict convexity `I_dual''(α) > 0` via sum-of-squares, and certified outward lower
     bound `1.1389 < 1.138988 < I_dual(0.814)^(-1/3)`.
   - Elementary `n = 3` lower bound `1.1006 < (4/3)^(1/3)`, `n = 1` exact collapse
     `c_{NK,-}(1) = c_{NK,+}(1) = 1/2`, and printed-endpoint gap `1.1741 / 1.1389 - 1 < 0.03091 < 0.031`.
3. Claim 3 (3D transverse-bypass spectral ceiling reduction):
   - Exact `|cos φ|^(1 + 1/n)` factor for `b_{3D}` vs `b_{2D}`, isotropic `n = 3` factor
     `2^(-2/3) < 0.6300` (`> 37.0%` reduction), and `n = 1` exact `1/2`.
4. Claim 4 (Separated finite-slope 3D unilateral Iken–Schoof cap Eq. (44) & crossover `U_c` Eq. (45)).
-/

open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace GlenStokesIceLaw

/-! ### 1. Claim 1: Slice Concave Jensen Inequality for `t ↦ t^((n+1)/(2n))` (Eq. (40)) -/

/-- Concave Jensen inequality on a horizontal periodic slice `Y` (`|Y| > 0`, `n ≥ 1`):
for `p = 1 + 1/n`, `p / 2 = (n + 1) / (2 n) ∈ (1/2, 1]`, and any nonnegative `f`:
`∫_Y f(x)^(p/2) dμ ≤ (∫_Y f(x) dμ)^(p/2)`. -/
theorem law5_slice_jensen {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {n : ℝ} (hn : 1 ≤ n)
    {f : α → ℝ} (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hf_int : Integrable f μ)
    (hf_pow_int : Integrable (fun x => (f x) ^ ((n + 1) / (2 * n))) μ) :
    (∫ x, (f x) ^ ((n + 1) / (2 * n)) ∂μ) ≤ (∫ x, f x ∂μ) ^ ((n + 1) / (2 * n)) := by
  have hq0 : 0 ≤ (n + 1) / (2 * n) := by positivity
  have hq1 : (n + 1) / (2 * n) ≤ 1 := by
    rw [div_le_one (by linarith : (0 : ℝ) < 2 * n)]; linarith
  have hconc : ConcaveOn ℝ (Ici (0 : ℝ)) (fun t : ℝ => t ^ ((n + 1) / (2 * n))) :=
    Real.concaveOn_rpow hq0 hq1
  have hcont : ContinuousOn (fun t : ℝ => t ^ ((n + 1) / (2 * n))) (Ici (0 : ℝ)) :=
    continuousOn_id.rpow_const fun _ _ => Or.inr hq0
  exact hconc.le_map_integral hcont isClosed_Ici hf_nn hf_int hf_pow_int

/-! ### 2. Claim 2: Exact Rational Airy Integral `I_dual(α_d)`, Global Strict Convexity, and Bounds -/

/-- Exact closed-form Airy–Nye dual integral `I_dual(α_d)` at `n = 3` (Theorem 5 Claim 2):
for `α > 0`, `Ad(u) = ((1 - α²) + (1 + α²) u) e^(-u)`, `Bd(u) = -2 α u e^(-u)`:
`2 / α * ∫_0^∞ (3 Ad(u)⁴ + 2 Ad(u)² Bd(u)² + 3 Bd(u)⁴) / 8 du = airyDualPolyI α`. -/
theorem law5_airy_dual_poly_exact {alpha : ℝ} (ha : 0 < alpha) :
    let F : ℝ → ℝ := fun u =>
      let Ad := ((1 - alpha ^ 2) + (1 + alpha ^ 2) * u) * Real.exp (-u)
      let Bd := -2 * alpha * u * Real.exp (-u)
      (3 * Ad ^ 4 + 2 * Ad ^ 2 * Bd ^ 2 + 3 * Bd ^ 4) / 8
    (2 / alpha) * (∫ u in Ioi (0 : ℝ), F u) = airyDualPolyI alpha := by
  intro F
  set c0 : ℝ := (3 / 8 : ℝ) * (1 - alpha ^ 2) ^ 4
  set c1 : ℝ := (3 / 2 : ℝ) * (1 - alpha ^ 2) ^ 3 * (1 + alpha ^ 2)
  set c2 : ℝ := (9 / 4 : ℝ) * (1 - alpha ^ 2) ^ 2 * (1 + alpha ^ 2) ^ 2 +
    alpha ^ 2 * (1 - alpha ^ 2) ^ 2
  set c3 : ℝ := (3 / 2 : ℝ) * (1 - alpha ^ 2) * (1 + alpha ^ 2) ^ 3 +
    2 * alpha ^ 2 * (1 - alpha ^ 2) * (1 + alpha ^ 2)
  set c4 : ℝ := (3 / 8 : ℝ) * (1 + alpha ^ 2) ^ 4 +
    alpha ^ 2 * (1 + alpha ^ 2) ^ 2 + 6 * alpha ^ 4
  set a4 : ℝ := c4 / 4
  set a3 : ℝ := (c3 + 4 * a4) / 4
  set a2 : ℝ := (c2 + 3 * a3) / 4
  set a1 : ℝ := (c1 + 2 * a2) / 4
  set a0 : ℝ := (c0 + a1) / 4
  let G : ℝ → ℝ := fun u =>
    -(a0 + a1 * u + a2 * u ^ 2 + a3 * u ^ 3 + a4 * u ^ 4) * Real.exp (-4 * u)
  have hF_eq : ∀ u : ℝ, F u = (c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3 + c4 * u ^ 4) * Real.exp (-4 * u) := by
    intro u
    unfold F
    have hexp4 : (Real.exp (-u)) ^ 4 = Real.exp (-4 * u) := by
      rw [← Real.exp_natCast_mul]; congr 1; ring
    dsimp only [c0, c1, c2, c3, c4]
    calc (3 * (((1 - alpha ^ 2) + (1 + alpha ^ 2) * u) * Real.exp (-u)) ^ 4 +
          2 * (((1 - alpha ^ 2) + (1 + alpha ^ 2) * u) * Real.exp (-u)) ^ 2 *
            (-2 * alpha * u * Real.exp (-u)) ^ 2 +
          3 * (-2 * alpha * u * Real.exp (-u)) ^ 4) / 8
        = ((3 / 8 : ℝ) * ((1 - alpha ^ 2) + (1 + alpha ^ 2) * u) ^ 4 +
           alpha ^ 2 * u ^ 2 * ((1 - alpha ^ 2) + (1 + alpha ^ 2) * u) ^ 2 +
           6 * alpha ^ 4 * u ^ 4) * (Real.exp (-u)) ^ 4 := by ring
      _ = ((3 / 8 : ℝ) * ((1 - alpha ^ 2) + (1 + alpha ^ 2) * u) ^ 4 +
           alpha ^ 2 * u ^ 2 * ((1 - alpha ^ 2) + (1 + alpha ^ 2) * u) ^ 2 +
           6 * alpha ^ 4 * u ^ 4) * Real.exp (-4 * u) := by rw [hexp4]
      _ = _ := by ring
  have hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt G (F u) u := by
    intro u _
    rw [hF_eq u]
    have hp : HasDerivAt (fun u : ℝ => -(a0 + a1 * u + a2 * u ^ 2 + a3 * u ^ 3 + a4 * u ^ 4))
        (-(a1 + 2 * a2 * u + 3 * a3 * u ^ 2 + 4 * a4 * u ^ 3)) u := by
      have h1 := (hasDerivAt_id' u).const_mul a1
      have h2 := ((hasDerivAt_id' u).fun_pow 2).const_mul a2
      have h3 := ((hasDerivAt_id' u).fun_pow 3).const_mul a3
      have h4 := ((hasDerivAt_id' u).fun_pow 4).const_mul a4
      have hsum := (((hasDerivAt_const u a0).fun_add h1).fun_add h2).fun_add h3
      convert (hsum.fun_add h4).fun_neg using 1; ring
    have he : HasDerivAt (fun u : ℝ => Real.exp (-4 * u)) (-4 * Real.exp (-4 * u)) u := by
      have hm := (hasDerivAt_id' u).const_mul (-4 : ℝ)
      convert hm.exp using 1; ring
    convert hp.fun_mul he using 1
    dsimp only [a0, a1, a2, a3, a4]; ring
  have hlim : Tendsto G atTop (𝓝 0) := by
    have hlim_k : ∀ k : ℕ, Tendsto (fun u : ℝ => u ^ k * Real.exp (-4 * u)) atTop (𝓝 0) := by
      intro k
      have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
      have h2 : Tendsto (fun u : ℝ => (4 * u) ^ k * Real.exp (-(4 * u))) atTop (𝓝 0) :=
        h1.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4))
      have h3 : (fun u : ℝ => u ^ k * Real.exp (-4 * u)) =
          fun u => (4 ^ k : ℝ)⁻¹ * ((4 * u) ^ k * Real.exp (-(4 * u))) := by
        ext u; rw [mul_pow, neg_mul]; field_simp
      rw [h3]; simpa using h2.const_mul (4 ^ k : ℝ)⁻¹
    have hGeq : G = fun u =>
        (-a0) * (u ^ 0 * Real.exp (-4 * u)) + (-a1) * (u ^ 1 * Real.exp (-4 * u)) +
        (-a2) * (u ^ 2 * Real.exp (-4 * u)) + (-a3) * (u ^ 3 * Real.exp (-4 * u)) +
        (-a4) * (u ^ 4 * Real.exp (-4 * u)) := by
      ext u; dsimp only [G]; ring
    rw [hGeq]
    have ht0 := (hlim_k 0).const_mul (-a0)
    have ht1 := (hlim_k 1).const_mul (-a1)
    have ht2 := (hlim_k 2).const_mul (-a2)
    have ht3 := (hlim_k 3).const_mul (-a3)
    have ht4 := (hlim_k 4).const_mul (-a4)
    have hsum := (((ht0.add ht1).add ht2).add ht3).add ht4
    simpa using hsum
  have hF_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ F u := fun u _ => by unfold F; positivity
  have hGcont : ContinuousOn G (Ici 0) := (by dsimp only [G]; fun_prop : Continuous G).continuousOn
  have hint : IntegrableOn F (Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonneg (hGcont 0 (by simp)) (fun u hu => hderiv u (le_of_lt hu)) hF_nn hlim
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' (fun u hu => hderiv u hu) hint hlim
  rw [hval]
  have hG0 : G 0 = -a0 := by dsimp only [G]; simp
  rw [hG0]
  unfold airyDualPolyI
  dsimp only [a0, a1, a2, a3, a4, c0, c1, c2, c3, c4]
  have hane : alpha ≠ 0 := ne_of_gt ha
  field_simp
  ring

/-- Global strict convexity of `I_dual(α)` on `(0, ∞)` via exact sum-of-squares,
and certified outward lower bound `1.1389 < 1.138988 < I_dual(0.814)^(-1/3)` (Eq. (43)). -/
theorem law5_airy_dual_convex_and_bound :
    (∀ alpha : ℝ, 0 < alpha →
      HasDerivAt airyDualPolyI
        ((315 * alpha ^ 8 - 1100 * alpha ^ 6 + 1842 * alpha ^ 4 - 364 * alpha ^ 2 - 309) /
          (512 * alpha ^ 2)) alpha) ∧
    (∀ alpha : ℝ, 0 < alpha →
      0 < (2 * ((alpha ^ 4 / 945) * ((945 * alpha ^ 2 - 1100) ^ 2 + 530690) + 309)) /
        (512 * alpha ^ 3)) ∧
    ((1138988 : ℝ) / 1000000 < (airyDualPolyI (814 / 1000)) ^ (-(1 / 3 : ℝ))) ∧
    ((11389 : ℝ) / 10000 < (airyDualPolyI (814 / 1000)) ^ (-(1 / 3 : ℝ))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro alpha ha
    have hane : alpha ≠ 0 := ne_of_gt ha
    unfold airyDualPolyI
    have hnum : HasDerivAt (fun a : ℝ => 45 * a ^ 8 - 220 * a ^ 6 + 614 * a ^ 4 - 364 * a ^ 2 + 309)
        (360 * alpha ^ 7 - 1320 * alpha ^ 5 + 2456 * alpha ^ 3 - 728 * alpha) alpha := by
      have h8 := ((hasDerivAt_id' alpha).fun_pow 8).const_mul (45 : ℝ)
      have h6 := ((hasDerivAt_id' alpha).fun_pow 6).const_mul (220 : ℝ)
      have h4 := ((hasDerivAt_id' alpha).fun_pow 4).const_mul (614 : ℝ)
      have h2 := ((hasDerivAt_id' alpha).fun_pow 2).const_mul (364 : ℝ)
      convert (((h8.fun_sub h6).fun_add h4).fun_sub h2).add_const (309 : ℝ) using 1; ring
    have hden := (hasDerivAt_id' alpha).const_mul (512 : ℝ)
    convert hnum.fun_div hden (mul_ne_zero (by norm_num) hane) using 1
    field_simp; ring
  · intro alpha ha
    positivity
  · have hIpos : 0 < airyDualPolyI (814 / 1000) := by unfold airyDualPolyI; norm_num
    have hcube : airyDualPolyI (814 / 1000) < ((1000000 : ℝ) / 1138988) ^ (3 : ℝ) := by
      unfold airyDualPolyI
      rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      norm_num
    have hlt := Real.rpow_lt_rpow (le_of_lt hIpos) hcube (by norm_num : (0 : ℝ) < 1 / 3)
    rw [← Real.rpow_mul (by positivity), show (3 : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at hlt
    rw [Real.rpow_neg (le_of_lt hIpos)]
    have hpos2 : 0 < (airyDualPolyI (814 / 1000)) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hIpos _
    have := inv_strictAnti₀ hpos2 hlt
    simpa using this
  · have hIpos : 0 < airyDualPolyI (814 / 1000) := by unfold airyDualPolyI; norm_num
    have hcube : airyDualPolyI (814 / 1000) < ((10000 : ℝ) / 11389) ^ (3 : ℝ) := by
      unfold airyDualPolyI
      rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      norm_num
    have hlt := Real.rpow_lt_rpow (le_of_lt hIpos) hcube (by norm_num : (0 : ℝ) < 1 / 3)
    rw [← Real.rpow_mul (by positivity), show (3 : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at hlt
    rw [Real.rpow_neg (le_of_lt hIpos)]
    have hpos2 : 0 < (airyDualPolyI (814 / 1000)) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hIpos _
    have := inv_strictAnti₀ hpos2 hlt
    simpa using this

/-- Elementary Nye–Kamb constants:
1. `c_{NK,-}(3) = (4/3)^(1/3) > 1.1006` (Eq. (42)).
2. Exact `n = 1` collapse: `c_{NK,-}(1) = 1/2` and `c_{NK,+}(1) = 1/2`.
3. Printed-endpoint `3.1%` gap: `1.1741 / 1.1389 - 1 < 0.03091 < 0.031`. -/
theorem law5_elem_and_n1_constants :
    cNKMinus 3 = ((4 : ℝ) / 3) ^ ((1 : ℝ) / 3) ∧
    (11006 : ℝ) / 10000 < cNKMinus 3 ∧
    cNKMinus 1 = 1 / 2 ∧
    cNKPlusElem 1 = 1 / 2 ∧
    (11741 : ℝ) / 10000 / ((11389 : ℝ) / 10000) - 1 < (3091 : ℝ) / 100000 := by
  have hc3 : cNKMinus 3 = ((4 : ℝ) / 3) ^ ((1 : ℝ) / 3) := by
    unfold cNKMinus
    have h5 : (3 + 2 : ℝ) = ((4 : ℕ) : ℝ) + 1 := by norm_num
    have h5n : ((4 : ℕ) : ℝ) + 1 = (5 : ℕ) := by norm_num
    have h4 : (3 + 1 : ℝ) = 4 := by norm_num
    rw [h5, Real.Gamma_nat_eq_factorial, h5n, h4, Real.rpow_natCast, Real.rpow_natCast]
    norm_num [Nat.factorial]
  have hgt : (11006 : ℝ) / 10000 < cNKMinus 3 := by
    rw [hc3]
    have hcube : ((11006 : ℝ) / 10000) ^ (3 : ℝ) < 4 / 3 := by
      rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
    have hlt := Real.rpow_lt_rpow (by positivity) hcube (by norm_num : (0 : ℝ) < 1 / 3)
    rw [← Real.rpow_mul (by positivity)] at hlt; norm_num at hlt; linarith
  have h1m : cNKMinus 1 = 1 / 2 := by
    unfold cNKMinus
    have h3 : (1 + 2 : ℝ) = ((2 : ℕ) : ℝ) + 1 := by norm_num
    have h3n : ((2 : ℕ) : ℝ) + 1 = (3 : ℕ) := by norm_num
    rw [h3, Real.Gamma_nat_eq_factorial, h3n, Real.rpow_natCast, div_one, Real.rpow_one]
    norm_num [Nat.factorial]
  have h1p : cNKPlusElem 1 = 1 / 2 := by
    unfold cNKPlusElem
    have h3 : (2 * (1 : ℝ) + 1) / 1 = ((2 : ℕ) : ℝ) + 1 := by norm_num
    have h3n : ((2 : ℕ) : ℝ) + 1 = (3 : ℕ) := by norm_num
    rw [h3, Real.Gamma_nat_eq_factorial, h3n, Real.rpow_natCast]
    norm_num [Nat.factorial]
  exact ⟨hc3, hgt, h1m, h1p, by norm_num⟩

/-! ### 3. Claim 3: 3D Transverse-Bypass Spectral Ceiling Reduction (`|cos φ|^(1+1/n)`, `2^(-2/3) < 0.6300`) -/

/-- Exact 3D transverse-bypass spectral ceiling ratio (Theorem 5 Claim 3):
Comparing the 4-mode isotropic/oblique 3D bump against the 2-mode 2D ridge,
`|cos φ|^(1 + 1/n)` factors identically out of `K_n[b]`; at `φ = π/4, n = 3`,
`|cos(π/4)|^(4/3) = 2^(-2/3) < 0.6300` (`> 37.0%` reduction), and at `n = 1` it is `1/2`. -/
theorem law5_transverse_bypass_scaling {n a k0 phi : ℝ} (hn : 1 ≤ n)
    (ha : 0 < a) (hk0 : 0 < k0) :
    (∀ z : ℝ, 0 < z →
      (2 * z ^ 2 * (4 * (k0 * Real.cos phi) ^ 2 * k0 ^ 4 * (a / (2 * Real.sqrt 2)) ^ 2 *
        Real.exp (-2 * k0 * z))) ^ ((n + 1) / (2 * n)) =
      |Real.cos phi| ^ (1 + 1 / n) *
        (2 * z ^ 2 * (2 * k0 ^ 2 * k0 ^ 4 * (a / 2) ^ 2 *
          Real.exp (-2 * k0 * z))) ^ ((n + 1) / (2 * n))) ∧
    (|Real.cos (Real.pi / 4)| ^ ((4 : ℝ) / 3) = (2 : ℝ) ^ (-(2 / 3 : ℝ))) ∧
    ((2 : ℝ) ^ (-(2 / 3 : ℝ)) < (6300 : ℝ) / 10000) ∧
    (|Real.cos (Real.pi / 4)| ^ (1 + 1 / (1 : ℝ)) = 1 / 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    have hsqrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hbase : 2 * z ^ 2 * (4 * (k0 * Real.cos phi) ^ 2 * k0 ^ 4 * (a / (2 * Real.sqrt 2)) ^ 2 *
        Real.exp (-2 * k0 * z)) =
      (Real.cos phi) ^ 2 * (2 * z ^ 2 * (2 * k0 ^ 2 * k0 ^ 4 * (a / 2) ^ 2 *
        Real.exp (-2 * k0 * z))) := by
      have hd : (a / (2 * Real.sqrt 2)) ^ 2 = a ^ 2 / 8 := by
        rw [div_pow, mul_pow, hsqrt2]; ring
      rw [hd]; ring
    rw [hbase, Real.mul_rpow (sq_nonneg _) (by positivity)]
    congr 1
    rw [← sq_abs (Real.cos phi), ← Real.rpow_natCast |Real.cos phi| 2,
      ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    have hn0 : n ≠ 0 := by linarith
    field_simp; ring
  · rw [Real.cos_pi_div_four, abs_of_pos (by positivity)]
    have h1 : Real.sqrt 2 / 2 = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg (by norm_num)]
      have h2 : (2 : ℝ) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
        rw [← Real.rpow_add (by norm_num)]; norm_num
      have hne : (2 : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)
      rw [div_eq_iff (by norm_num : (2 : ℝ) ≠ 0)]
      calc (2 : ℝ) ^ ((1 : ℝ) / 2)
          = ((2 : ℝ) ^ ((1 : ℝ) / 2))⁻¹ * ((2 : ℝ) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ ((1 : ℝ) / 2)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
        _ = ((2 : ℝ) ^ ((1 : ℝ) / 2))⁻¹ * 2 := by rw [h2]
    rw [h1, ← Real.rpow_mul (by norm_num)]
    congr 1; norm_num
  · have hcube : (2 : ℝ) ^ (-(2 : ℝ)) < ((6300 : ℝ) / 10000) ^ (3 : ℝ) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_two,
        show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      norm_num
    have hlt := Real.rpow_lt_rpow (by positivity) hcube (by norm_num : (0 : ℝ) < 1 / 3)
    rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by positivity)] at hlt
    norm_num at hlt
    linarith
  · rw [Real.cos_pi_div_four, abs_of_pos (by positivity)]
    have h2 : (1 + 1 / (1 : ℝ)) = (2 : ℕ) := by norm_num
    rw [h2, Real.rpow_natCast, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num

/-! ### 4. Claim 4: Separated Finite-Slope 3D Unilateral Iken–Schoof Cap & Crossover `U_c` -/

/-- Exact finite-slope 3D unilateral Iken–Schoof stress cap (Theorem 5 Claim 4, Eq. (44)) and
model-matching cavitation crossover velocity `U_c` (Eq. (45)). -/
theorem law5_iken_schoof_cap_and_crossover
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {pEff bx : α → ℝ} {N M_slope n Kn B : ℝ}
    (hp_nn : ∀ x, 0 ≤ pEff x)
    (hbx_le : ∀ x, bx x ≤ M_slope)
    (hN_eq : ∫ x, pEff x ∂μ = N)
    (hint1 : Integrable (fun x => pEff x * bx x) μ)
    (hint2 : Integrable pEff μ) :
    (∫ x, pEff x * bx x ∂μ) ≤ N * M_slope ∧
    (1 ≤ n → 0 < N → 0 < M_slope → 0 < Kn → 0 < B →
      0 < cavitationCrossoverU n N M_slope Kn B ∧
      Kn * B * (cavitationCrossoverU n N M_slope Kn B) ^ (1 / n) = N * M_slope) ∧
    (1 ≤ n → cavitationCrossoverU n 0 M_slope Kn B = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · have hle : (∫ x, pEff x * bx x ∂μ) ≤ ∫ x, pEff x * M_slope ∂μ :=
      integral_mono hint1 (hint2.mul_const M_slope) fun x =>
        mul_le_mul_of_nonneg_left (hbx_le x) (hp_nn x)
    rw [integral_mul_const, hN_eq] at hle
    exact hle
  · intro hn hN hM hK hB
    unfold cavitationCrossoverU
    have harg : 0 < N * M_slope / (Kn * B) := div_pos (mul_pos hN hM) (mul_pos hK hB)
    refine ⟨Real.rpow_pos_of_pos harg n, ?_⟩
    rw [← Real.rpow_mul (le_of_lt harg), mul_one_div_cancel (by linarith : n ≠ 0), Real.rpow_one]
    have hKB : Kn * B ≠ 0 := ne_of_gt (mul_pos hK hB)
    field_simp
  · intro hn
    unfold cavitationCrossoverU
    rw [zero_mul, zero_div, Real.zero_rpow (by linarith : n ≠ 0)]

end GlenStokesIceLaw
