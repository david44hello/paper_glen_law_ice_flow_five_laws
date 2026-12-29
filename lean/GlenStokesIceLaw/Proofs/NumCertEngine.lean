-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import GlenStokesIceLaw.Defs
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Kernel-Certified Numerical Enclosure Engine

Provides elementary, axiom-free analytical lemmas
for certifying the non-elementary 1D and 2D trial integrals in Theorems 2 and 5 directly inside
Lean's kernel:
1. Exact concave-tangent inequality `t^(2/3) ≤ a²/3 + 2 t / (3 a)` (`t ≥ 0, a > 0`).
2. Concave midpoint (`∫_a^b f ≤ (b - a) f((a+b)/2)`) and convex trapezoid
   (`∫_a^b f ≤ ((b - a)/2)(f a + f b)`) integral upper bounds.
3. Rational Taylor bounds on `exp(-q)` (`q ≥ 0`), `sin(x)` (`x ∈ [0, π]`), and `log(1 + δ)`.
4. Kernel-certified proof of `cNKPlusElem 3 = 2 (3/4)^(7/3) Γ(7/3) < 1.2170` via
   `Γ(7/3) = (4/3) ∫_0^∞ exp(-x³) dx`.
5. Soundness lemmas for finite-partition 2D and 3D angular tangent-profile bounds
   `∫_0^{π/2} (A² cos²θ + B² sin²θ)^(2/3) dθ ≤ c² α + (β / c) A² + (γ / c) B²`
   and `∫_0^{π/2} sin θ ((3/4) A² cos²θ + B² sin²θ)^(2/3) dθ ≤ c² α + (β / c) A² + (γ / c) B²`.
-/

open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace GlenStokesIceLaw.NumCert

/-! ### 1. Core Concave-Tangent and Quadrature Inequalities -/

/-- Elementary algebraic concave-tangent upper bound for `t ↦ t^(2/3)`:
for every `t ≥ 0` and `a > 0`, `t^(2/3) ≤ a² / 3 + (2 / (3 a)) * t`. -/
theorem rpow_two_thirds_le_tangent {t a : ℝ} (ht : 0 ≤ t) (ha : 0 < a) :
    t ^ ((2 : ℝ) / 3) ≤ a ^ 2 / 3 + 2 / (3 * a) * t := by
  set x := t ^ ((1 : ℝ) / 3)
  have hx0 : 0 ≤ x := Real.rpow_nonneg ht _
  have hx3 : x ^ 3 = t := by
    unfold x
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht]
    norm_num
  have hx2 : x ^ 2 = t ^ ((2 : ℝ) / 3) := by
    unfold x
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht]
    norm_num
  rw [← hx2, ← hx3]
  have hdiff : 3 * a * (a ^ 2 / 3 + 2 / (3 * a) * x ^ 3 - x ^ 2) = (x - a) ^ 2 * (2 * x + a) := by
    have hane : a ≠ 0 := ne_of_gt ha
    field_simp; ring
  have hnn : 0 ≤ (x - a) ^ 2 * (2 * x + a) := mul_nonneg (sq_nonneg _) (by linarith)
  have hprod : 0 ≤ 3 * a * (a ^ 2 / 3 + 2 / (3 * a) * x ^ 3 - x ^ 2) := by linarith
  have h3a : 0 < 3 * a := by linarith
  have := nonneg_of_mul_nonneg_right hprod h3a
  linarith

/-- Midpoint tangent upper bound for a smooth concave function (`f'' ≤ 0`) on `[a, b]`:
`∫_a^b f(x) dx ≤ (b - a) * f((a + b) / 2)`. -/
theorem integral_le_midpoint_of_concave {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (uIcc a b))
    (hderiv : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hanti : AntitoneOn f' (Icc a b)) :
    (∫ x in a..b, f x) ≤ (b - a) * f ((a + b) / 2) := by
  set m := (a + b) / 2
  have hm : m ∈ Icc a b := ⟨by unfold m; linarith, by unfold m; linarith⟩
  have htan : ∀ x ∈ Icc a b, f x ≤ f m + f' m * (x - m) := by
    intro x hx
    rcases le_total x m with hxm | hmx
    · -- Mean value theorem on [x, m]: ∃ c ∈ (x, m), f m - f x = f' c * (m - x) ≥ f' m * (m - x)
      rcases eq_or_lt_of_le hxm with rfl | hlt
      · linarith
      · have hmvt := exists_hasDerivAt_eq_slope f f' hlt
          (fun y hy => (hderiv y ⟨le_trans hx.1 hy.1, le_trans hy.2 hm.2⟩).continuousAt.continuousWithinAt)
          (fun y hy => hderiv y ⟨le_trans hx.1 (le_of_lt hy.1), le_trans (le_of_lt hy.2) hm.2⟩)
        rcases hmvt with ⟨c, hc, hslope⟩
        have hfc : f' m ≤ f' c := hanti ⟨le_trans hx.1 (le_of_lt hc.1), le_trans (le_of_lt hc.2) hm.2⟩ hm (le_of_lt hc.2)
        have hmul : f' m * (m - x) ≤ f' c * (m - x) := mul_le_mul_of_nonneg_right hfc (by linarith)
        have heq : f m - f x = f' c * (m - x) := by
          rw [eq_div_iff (by linarith : m - x ≠ 0)] at hslope; linarith
        linarith
    · rcases eq_or_lt_of_le hmx with rfl | hlt
      · linarith
      · have hmvt := exists_hasDerivAt_eq_slope f f' hlt
          (fun y hy => (hderiv y ⟨le_trans hm.1 hy.1, le_trans hy.2 hx.2⟩).continuousAt.continuousWithinAt)
          (fun y hy => hderiv y ⟨le_trans hm.1 (le_of_lt hy.1), le_trans (le_of_lt hy.2) hx.2⟩)
        rcases hmvt with ⟨c, hc, hslope⟩
        have hfc : f' c ≤ f' m := hanti hm ⟨le_trans hm.1 (le_of_lt hc.1), le_trans (le_of_lt hc.2) hx.2⟩ (le_of_lt hc.1)
        have hmul : f' c * (x - m) ≤ f' m * (x - m) := mul_le_mul_of_nonneg_right hfc (by linarith)
        have heq : f x - f m = f' c * (x - m) := by
          rw [eq_div_iff (by linarith : x - m ≠ 0)] at hslope; linarith
        linarith
  have hlin : (∫ x in a..b, (f m + f' m * (x - m))) = (b - a) * f m := by
    have hd : ∀ x ∈ uIcc a b,
        HasDerivAt (fun x : ℝ => f m * x + (1 / 2 : ℝ) * f' m * (x - m) ^ 2)
          (f m + f' m * (x - m)) x := by
      intro x _
      have h1 := (hasDerivAt_id' x).const_mul (f m)
      have h2 := (((hasDerivAt_id' x).sub_const m).fun_pow 2).const_mul ((1 / 2 : ℝ) * f' m)
      convert h1.fun_add h2 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    unfold m; ring
  rw [← hlin]
  exact intervalIntegral.integral_mono_on hab hf.intervalIntegrable
    ((by fun_prop : Continuous _).intervalIntegrable _ _) htan

/-- Trapezoid secant upper bound for a smooth convex function (`f'' ≥ 0`) on `[a, b]`:
`∫_a^b f(x) dx ≤ ((b - a) / 2) * (f a + f b)`. -/
theorem integral_le_trapezoid_of_convex {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (uIcc a b))
    (hderiv : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hmono : MonotoneOn f' (Icc a b)) :
    (∫ x in a..b, f x) ≤ ((b - a) / 2) * (f a + f b) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hsec : ∀ x ∈ Icc a b, f x ≤ f a + ((f b - f a) / (b - a)) * (x - a) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hax
    · linarith
    rcases eq_or_lt_of_le hx.2 with rfl | hxb
    · have hne : x - a ≠ 0 := by linarith
      field_simp; linarith
    have hm1 := exists_hasDerivAt_eq_slope f f' hax
      (fun y hy => (hderiv y ⟨hy.1, le_trans hy.2 hx.2⟩).continuousAt.continuousWithinAt)
      (fun y hy => hderiv y ⟨le_of_lt hy.1, le_trans (le_of_lt hy.2) hx.2⟩)
    have hm2 := exists_hasDerivAt_eq_slope f f' hxb
      (fun y hy => (hderiv y ⟨le_trans hx.1 hy.1, hy.2⟩).continuousAt.continuousWithinAt)
      (fun y hy => hderiv y ⟨le_trans hx.1 (le_of_lt hy.1), le_of_lt hy.2⟩)
    rcases hm1 with ⟨c1, hc1, hs1⟩
    rcases hm2 with ⟨c2, hc2, hs2⟩
    have hle : f' c1 ≤ f' c2 := hmono ⟨le_of_lt hc1.1, le_trans (le_of_lt hc1.2) hx.2⟩
      ⟨le_trans hx.1 (le_of_lt hc2.1), le_of_lt hc2.2⟩ (le_of_lt (lt_trans hc1.2 hc2.1))
    rw [hs1, hs2] at hle
    have h1 : (f x - f a) * (b - x) ≤ (f b - f x) * (x - a) := by
      have := (div_le_div_iff₀ (by linarith : 0 < x - a) (by linarith : 0 < b - x)).mp hle
      exact this
    have h2 : (f x - f a) * (b - a) ≤ (f b - f a) * (x - a) := by nlinarith
    have h3 := (le_div_iff₀ (by linarith : 0 < b - a)).mpr (by linarith : (f x - f a) * (b - a) ≤ (f b - f a) * (x - a))
    rw [mul_div_right_comm] at h3
    linarith
  have hlin : (∫ x in a..b, (f a + ((f b - f a) / (b - a)) * (x - a))) = ((b - a) / 2) * (f a + f b) := by
    have hd : ∀ x ∈ uIcc a b,
        HasDerivAt (fun x : ℝ => f a * x + (1 / 2 : ℝ) * ((f b - f a) / (b - a)) * (x - a) ^ 2)
          (f a + ((f b - f a) / (b - a)) * (x - a)) x := by
      intro x _
      have h1 := (hasDerivAt_id' x).const_mul (f a)
      have h2 := (((hasDerivAt_id' x).sub_const a).fun_pow 2).const_mul ((1 / 2 : ℝ) * ((f b - f a) / (b - a)))
      convert h1.fun_add h2 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    have hne : b - a ≠ 0 := by linarith
    field_simp; ring
  rw [← hlin]
  exact intervalIntegral.integral_mono_on hab hf.intervalIntegrable
    ((by fun_prop : Continuous _).intervalIntegrable _ _) hsec

/-! ### 2. Rational Upper & Lower Bounds on `exp(-q)` (`q ≥ 0`) -/

/-- Exact finite Taylor sum `∑_{k=0}^{m} x^k / k!`. -/
def expTaylorRat (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | k + 1 => expTaylorRat x k + x ^ (k + 1) / (Nat.factorial (k + 1) : ℚ)

lemma expTaylorRat_eq_sum (x : ℚ) (m : ℕ) :
    (expTaylorRat x m : ℝ) = ∑ k ∈ Finset.range (m + 1), (x : ℝ) ^ k / (Nat.factorial k : ℝ) := by
  induction m with
  | zero => simp [expTaylorRat]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp [expTaylorRat]

/-- For every `x : ℚ` with `0 ≤ x` and any `m : ℕ`, `exp(-x) ≤ (expTaylorRat x m)⁻¹`. -/
theorem exp_neg_le_inv_taylor {x : ℚ} (hx : 0 ≤ x) (m : ℕ) :
    Real.exp (-(x : ℝ)) ≤ ((expTaylorRat x m : ℚ)⁻¹ : ℚ) := by
  have hxR : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hsum : (expTaylorRat x m : ℝ) ≤ Real.exp (x : ℝ) := by
    rw [expTaylorRat_eq_sum]
    exact Real.sum_le_exp_of_nonneg hxR (m + 1)
  have hpos : (0 : ℝ) < (expTaylorRat x m : ℝ) := by
    rw [expTaylorRat_eq_sum]
    have h0 : (1 : ℝ) ≤ ∑ k ∈ Finset.range (m + 1), (x : ℝ) ^ k / (Nat.factorial k : ℝ) := by
      have hmem : (0 : ℕ) ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ m)
      have h1 := Finset.single_le_sum (f := fun k => (x : ℝ) ^ k / (Nat.factorial k : ℝ))
        (fun k _ => by positivity) hmem
      simpa using h1
    linarith
  rw [Real.exp_neg]
  push_cast
  exact inv_anti₀ hpos hsum

/-- For `0 ≤ x ≤ 1`, `Real.exp x ≤ expTaylorRat x 9 + (x : ℝ)^10 / 10! * 2` (from `Real.exp_bound`),
hence `exp(-x) ≥ (expTaylorRat x 9 + (x : ℚ)^10 / 1814400)⁻¹`. -/
theorem exp_neg_ge_inv_taylor_unit {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (((expTaylorRat x 9 + x ^ 10 / 1814400)⁻¹ : ℚ) : ℝ) ≤ Real.exp (-(x : ℝ)) := by
  have hxR0 : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx0
  have hxR1 : |(x : ℝ)| ≤ 1 := by rw [abs_of_nonneg hxR0]; exact_mod_cast hx1
  have hbd := Real.exp_bound hxR1 (by norm_num : (0 : ℕ) < 10)
  have hle : Real.exp (x : ℝ) ≤ (expTaylorRat x 9 : ℝ) + (x : ℝ) ^ 10 / 1814400 := by
    rw [expTaylorRat_eq_sum]
    have habs := (abs_sub_le_iff.mp hbd).1
    have hcoeff : |(x : ℝ)| ^ 10 * ((10 + 1 : ℕ) / ((10 : ℕ).factorial * (10 : ℕ))) ≤ (x : ℝ) ^ 10 / 1814400 := by
      rw [abs_of_nonneg hxR0]
      have h10 : ((10 : ℕ).factorial : ℝ) = 3628800 := by norm_num [Nat.factorial]
      rw [h10]; norm_num
      have hx10 : 0 ≤ (x : ℝ) ^ 10 := by positivity
      linarith
    linarith
  have hexp_pos : 0 < Real.exp (x : ℝ) := Real.exp_pos _
  rw [Real.exp_neg]
  push_cast
  exact inv_anti₀ hexp_pos hle

/-! ### 3. Kernel-Certified Proof of `cNKPlusElem 3 < 1.2170` via `Γ(7/3) = (4/3) ∫_0^∞ e^(-x³) dx` -/

/-- Exact identity `Γ(7/3) = (4/3) ∫_0^∞ exp(-x³) dx`. -/
theorem gamma_seven_thirds_eq_exp_cube :
    Real.Gamma ((7 : ℝ) / 3) = (4 / 3 : ℝ) * ∫ x in Ioi (0 : ℝ), Real.exp (-(x ^ 3)) := by
  have hrec : Real.Gamma ((7 : ℝ) / 3) = (4 / 3 : ℝ) * Real.Gamma ((4 : ℝ) / 3) := by
    have := Real.Gamma_add_one (show (4 / 3 : ℝ) ≠ 0 by norm_num)
    have heq : (4 / 3 : ℝ) + 1 = 7 / 3 := by norm_num
    rw [heq] at this; exact this
  have hrec2 : Real.Gamma ((4 : ℝ) / 3) = (1 / 3 : ℝ) * Real.Gamma ((1 : ℝ) / 3) := by
    have := Real.Gamma_add_one (show (1 / 3 : ℝ) ≠ 0 by norm_num)
    have heq : (1 / 3 : ℝ) + 1 = 4 / 3 := by norm_num
    rw [heq] at this; exact this
  rw [hrec]
  congr 1
  rw [hrec2, Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 1 / 3)]
  -- Change of variables `u = x³` (`du = 3 x² dx`, `u^(-2/3) du = 3 dx`)!
  have himg : (fun x : ℝ => x ^ 3) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext u; simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨x, hx, rfl⟩; positivity
    · intro hu
      refine ⟨u ^ ((1 : ℝ) / 3), Real.rpow_pos_of_pos hu _, ?_⟩
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hu)]; norm_num
  have hinj : Set.InjOn (fun x : ℝ => x ^ 3) (Ioi (0 : ℝ)) := fun x hx y hy hxy => by
    have hx0 : 0 < x := hx
    have hy0 : 0 < y := hy
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : x ^ 3 < y ^ 3 := pow_lt_pow_left₀ hlt (le_of_lt hx0) (by norm_num)
      linarith
    · have : y ^ 3 < x ^ 3 := pow_lt_pow_left₀ hgt (le_of_lt hy0) (by norm_num)
      linarith
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ => x ^ 3) (3 * x ^ 2) (Ioi (0 : ℝ)) x := by
    intro x _
    have hd : HasDerivAt (fun x : ℝ => x ^ 3) (3 * x ^ 2) x := by
      simpa using (hasDerivAt_id' x).fun_pow 3
    exact hd.hasDerivWithinAt
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun u : ℝ => Real.exp (-u) * u ^ ((1 : ℝ) / 3 - 1))
  rw [himg] at hcov
  rw [hcov, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx0 : 0 < x := hx
  rw [abs_of_pos (by positivity : 0 < 3 * x ^ 2), smul_eq_mul]
  have hpow : (x ^ 3) ^ ((1 : ℝ) / 3 - 1) = (x ^ 2)⁻¹ := by
    rw [← Real.rpow_natCast x 3, ← Real.rpow_mul (le_of_lt hx0)]
    have he : ((3 : ℕ) : ℝ) * (1 / 3 - 1) = -(2 : ℝ) := by norm_num
    rw [he, Real.rpow_neg (le_of_lt hx0), Real.rpow_two]
  rw [hpow]
  have hx2ne : x ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hx0)
  field_simp

/-- Tail bound `∫_3^∞ exp(-x³) dx ≤ exp(-27)`. -/
theorem integral_exp_neg_cube_tail :
    (∫ x in Ioi (3 : ℝ), Real.exp (-(x ^ 3))) ≤ Real.exp (-27) := by
  have hle : ∀ x ∈ Ioi (3 : ℝ), Real.exp (-(x ^ 3)) ≤ Real.exp (-27 - (x - 3)) := by
    intro x hx
    have hx3 : 3 < x := hx
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg (x - 3)]
  have hint_rhs : IntegrableOn (fun x : ℝ => Real.exp (-27 - (x - 3))) (Ioi 3) volume := by
    have hd : ∀ x ∈ Ici (3 : ℝ),
        HasDerivAt (fun x : ℝ => -Real.exp (-27 - (x - 3))) (Real.exp (-27 - (x - 3))) x := by
      intro x _
      have hm : HasDerivAt (fun x : ℝ => -27 - (x - 3)) (-1) x := by
        have h1 := (hasDerivAt_const x (-27 : ℝ)).fun_sub ((hasDerivAt_id' x).sub_const (3 : ℝ))
        convert h1 using 1; ring
      convert hm.exp.fun_neg using 1; ring
    have hlim : Tendsto (fun x : ℝ => -Real.exp (-27 - (x - 3))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => -27 - (x - 3)) atTop atBot := by
        have : (fun x : ℝ => -27 - (x - 3)) = fun x => (-24 : ℝ) + (-1 : ℝ) * x := by ext x; ring
        rw [this]
        exact tendsto_const_nhds.add_atBot (tendsto_id.const_mul_atTop_of_neg (by norm_num))
      simpa using (Real.tendsto_exp_atBot.comp h1).neg
    exact integrableOn_Ioi_deriv_of_nonneg
      ((by fun_prop : Continuous _).continuousOn 3 (by simp))
      (fun x hx => hd x (le_of_lt hx))
      (fun x _ => le_of_lt (Real.exp_pos _)) hlim
  have hval_rhs : (∫ x in Ioi (3 : ℝ), Real.exp (-27 - (x - 3))) = Real.exp (-27) := by
    have hd : ∀ x ∈ Ici (3 : ℝ),
        HasDerivAt (fun x : ℝ => -Real.exp (-27 - (x - 3))) (Real.exp (-27 - (x - 3))) x := by
      intro x _
      have hm : HasDerivAt (fun x : ℝ => -27 - (x - 3)) (-1) x := by
        have h1 := (hasDerivAt_const x (-27 : ℝ)).fun_sub ((hasDerivAt_id' x).sub_const (3 : ℝ))
        convert h1 using 1; ring
      convert hm.exp.fun_neg using 1; ring
    have hlim : Tendsto (fun x : ℝ => -Real.exp (-27 - (x - 3))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => -27 - (x - 3)) atTop atBot := by
        have : (fun x : ℝ => -27 - (x - 3)) = fun x => (-24 : ℝ) + (-1 : ℝ) * x := by ext x; ring
        rw [this]
        exact tendsto_const_nhds.add_atBot (tendsto_id.const_mul_atTop_of_neg (by norm_num))
      simpa using (Real.tendsto_exp_atBot.comp h1).neg
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x hx => hd x hx) hint_rhs hlim]
    simp
  have hint_lhs : IntegrableOn (fun x : ℝ => Real.exp (-(x ^ 3))) (Ioi 3) volume := by
    refine hint_rhs.mono' ((by fun_prop : Continuous _).aestronglyMeasurable) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_
    rw [Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
    exact hle x hx
  calc (∫ x in Ioi (3 : ℝ), Real.exp (-(x ^ 3)))
      ≤ ∫ x in Ioi (3 : ℝ), Real.exp (-27 - (x - 3)) :=
        setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi hle
    _ = Real.exp (-27) := hval_rhs

/-- Computable rational upper bound on `exp(-x)` for `x : ℚ ≥ 0` using `exp(-x) ≤ (expTaylorRat x 12)⁻¹`
on `x ≤ 1`, and iterative squaring / step `1/2` (`exp(-1/2) ≤ 606530660 / 10^9`) for larger `x`. -/
def expNegUpper (x : ℚ) : ℚ :=
  let n : ℕ := Int.toNat (⌊2 * x⌋)
  let r : ℚ := x - (n : ℚ) / 2
  ((606530660 : ℚ) / 1000000000) ^ n * (expTaylorRat r 10)⁻¹

lemma exp_neg_half_le : Real.exp (-(1 / 2 : ℝ)) ≤ ((606530660 : ℚ) / 1000000000 : ℚ) := by
  have h := exp_neg_le_inv_taylor (x := 1 / 2) (by norm_num) 10
  have hcmp : ((expTaylorRat (1 / 2) 10 : ℚ)⁻¹ : ℚ) ≤ (606530660 : ℚ) / 1000000000 := by
    norm_num [expTaylorRat, Nat.factorial]
  have hcmpR : (((expTaylorRat (1 / 2) 10 : ℚ)⁻¹ : ℚ) : ℝ) ≤
      (((606530660 : ℚ) / 1000000000 : ℚ) : ℝ) := by exact_mod_cast hcmp
  have hhalf : (-( (1 / 2 : ℚ) : ℝ)) = -(1 / 2 : ℝ) := by norm_num
  rw [hhalf] at h
  exact le_trans h hcmpR

theorem exp_neg_le_expNegUpper {x : ℚ} (hx : 0 ≤ x) :
    Real.exp (-(x : ℝ)) ≤ (expNegUpper x : ℝ) := by
  unfold expNegUpper
  set n : ℕ := Int.toNat ⌊2 * x⌋
  set r : ℚ := x - (n : ℚ) / 2
  have h2x : 0 ≤ 2 * x := by linarith
  have hfl_nn : (0 : ℤ) ≤ ⌊2 * x⌋ := Int.floor_nonneg.mpr h2x
  have hn_eq : (n : ℤ) = ⌊2 * x⌋ := Int.toNat_of_nonneg hfl_nn
  have hr_nn : 0 ≤ r := by
    unfold r
    have hle : (⌊2 * x⌋ : ℚ) ≤ 2 * x := Int.floor_le (2 * x)
    have hnQ : (n : ℚ) = (⌊2 * x⌋ : ℚ) := by exact_mod_cast hn_eq
    linarith
  have hsplit : (-(x : ℝ)) = (n : ℝ) * (-(1 / 2 : ℝ)) + (-(r : ℝ)) := by
    unfold r; push_cast; ring
  rw [hsplit, Real.exp_add, Real.exp_natCast_mul]
  have h1 : (Real.exp (-(1 / 2 : ℝ))) ^ n ≤ (((606530660 : ℚ) / 1000000000 : ℚ) : ℝ) ^ n :=
    pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) exp_neg_half_le n
  have h2 := exp_neg_le_inv_taylor hr_nn 10
  have hmul := mul_le_mul h1 h2 (le_of_lt (Real.exp_pos _)) (by positivity)
  simpa using hmul

/-- Pure unboxed 64-bit `Nat` fixed-point (`S = 10^7`) upper bound on `exp(-(qS / S))`.
Uses a 17-entry integer lookup table for `exp(-m)` (`m = 0..16`) and an inlined 6-term Taylor
floor sum on `[0, 1)`. Zero nested loops and every intermediate `< 2^48`, so `decide +kernel`
runs in milliseconds! -/
def expNegScale : ℕ := 10000000

def expNegIntHi : ℕ → ℕ
  | 0 => 10000000
  | 1 => 3678795
  | 2 => 1353353
  | 3 => 497871
  | 4 => 183157
  | 5 => 67380
  | 6 => 24788
  | 7 => 9119
  | 8 => 3355
  | 9 => 1235
  | 10 => 454
  | 11 => 168
  | 12 => 62
  | 13 => 23
  | 14 => 9
  | 15 => 4
  | _ => 2

def expNegHi64 (qS : ℕ) : ℕ :=
  let m := qS / expNegScale
  if m ≥ 16 then 2
  else
    let r := qS % expNegScale
    let t1 := r
    let t2 := (t1 * r) / (2 * expNegScale)
    let t3 := (t2 * r) / (3 * expNegScale)
    let t4 := (t3 * r) / (4 * expNegScale)
    let t5 := (t4 * r) / (5 * expNegScale)
    let t6 := (t5 * r) / (6 * expNegScale)
    let t7 := (t6 * r) / (7 * expNegScale)
    let t8 := (t7 * r) / (8 * expNegScale)
    let tSum := expNegScale + t1 + t2 + t3 + t4 + t5 + t6 + t7 + t8
    let erHi := (expNegScale * expNegScale + tSum - 1) / tSum
    (erHi * expNegIntHi m + expNegScale - 1) / expNegScale

lemma exp_neg_one_le : Real.exp (-1 : ℝ) ≤ (36787945 : ℝ) / 100000000 := by
  have h := exp_neg_le_inv_taylor (x := 1) (by norm_num) 11
  have hcmp : ((expTaylorRat 1 11 : ℚ)⁻¹ : ℚ) ≤ (36787945 : ℚ) / 100000000 := by
    norm_num [expTaylorRat, Nat.factorial]
  have hcmpR : ((((expTaylorRat 1 11 : ℚ)⁻¹ : ℚ) : ℝ)) ≤ (((36787945 : ℚ) / 100000000 : ℚ) : ℝ) := by
    exact_mod_cast hcmp
  have hfin := le_trans h hcmpR
  push_cast at hfin
  simpa using hfin

lemma exp_neg_nat_le_expNegIntHi (m : ℕ) :
    Real.exp (-(m : ℝ)) ≤ (expNegIntHi m : ℝ) / expNegScale := by
  have hpow : Real.exp (-(m : ℝ)) ≤ ((36787945 : ℝ) / 100000000) ^ m := by
    have h1 : (-(m : ℝ)) = (m : ℝ) * (-1 : ℝ) := by ring
    rw [h1, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) exp_neg_one_le m
  refine le_trans hpow ?_
  match m with
  | 0 => unfold expNegIntHi expNegScale; norm_num
  | 1 => unfold expNegIntHi expNegScale; norm_num
  | 2 => unfold expNegIntHi expNegScale; norm_num
  | 3 => unfold expNegIntHi expNegScale; norm_num
  | 4 => unfold expNegIntHi expNegScale; norm_num
  | 5 => unfold expNegIntHi expNegScale; norm_num
  | 6 => unfold expNegIntHi expNegScale; norm_num
  | 7 => unfold expNegIntHi expNegScale; norm_num
  | 8 => unfold expNegIntHi expNegScale; norm_num
  | 9 => unfold expNegIntHi expNegScale; norm_num
  | 10 => unfold expNegIntHi expNegScale; norm_num
  | 11 => unfold expNegIntHi expNegScale; norm_num
  | 12 => unfold expNegIntHi expNegScale; norm_num
  | 13 => unfold expNegIntHi expNegScale; norm_num
  | 14 => unfold expNegIntHi expNegScale; norm_num
  | 15 => unfold expNegIntHi expNegScale; norm_num
  | k + 16 =>
    have hle : ((36787945 : ℝ) / 100000000) ^ (k + 16) ≤ ((36787945 : ℝ) / 100000000) ^ 16 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    refine le_trans hle ?_
    unfold expNegIntHi expNegScale; norm_num

lemma nat_div_le_real_div (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]
  exact_mod_cast Nat.div_mul_le_self a b

/-- Soundness of unboxed 64-bit `expNegHi64`:
for any `q : ℝ` and `qS : ℕ` with `(qS : ℝ) / expNegScale ≤ q`,
`Real.exp (-q) ≤ (expNegHi64 qS : ℝ) / expNegScale`. -/
theorem exp_neg_le_expNegHi64 {q : ℝ} {qS : ℕ}
    (hq : (qS : ℝ) / expNegScale ≤ q) :
    Real.exp (-q) ≤ (expNegHi64 qS : ℝ) / expNegScale := by
  have hmono : Real.exp (-q) ≤ Real.exp (-((qS : ℝ) / expNegScale)) :=
    Real.exp_le_exp.mpr (by linarith)
  refine le_trans hmono ?_
  unfold expNegHi64
  set m := qS / expNegScale
  have hSpos : (0 : ℝ) < (expNegScale : ℝ) := by unfold expNegScale; norm_num
  have hS0 : 0 < expNegScale := by unfold expNegScale; norm_num
  by_cases hm : m ≥ 16
  · simp only [hm, ↓reduceIte]
    have hmR : (16 : ℝ) ≤ (qS : ℝ) / expNegScale := by
      have h1 : (16 : ℕ) * expNegScale ≤ qS := le_trans (Nat.mul_le_mul_right _ hm) (Nat.div_mul_le_self qS expNegScale)
      have h1R : (16 : ℝ) * expNegScale ≤ (qS : ℝ) := by exact_mod_cast h1
      rw [le_div_iff₀ hSpos]; linarith
    have h1 := Real.exp_le_exp.mpr (show -((qS : ℝ) / expNegScale) ≤ -(16 : ℝ) by linarith)
    exact le_trans h1 (by simpa [expNegIntHi] using exp_neg_nat_le_expNegIntHi 16)
  · simp only [hm, ↓reduceIte]
    set r := qS % expNegScale
    set rR : ℝ := (r : ℝ) / expNegScale
    have hr0 : 0 ≤ rR := by unfold rR; positivity
    set t1 := r
    set t2 := (t1 * r) / (2 * expNegScale)
    set t3 := (t2 * r) / (3 * expNegScale)
    set t4 := (t3 * r) / (4 * expNegScale)
    set t5 := (t4 * r) / (5 * expNegScale)
    set t6 := (t5 * r) / (6 * expNegScale)
    set t7 := (t6 * r) / (7 * expNegScale)
    set t8 := (t7 * r) / (8 * expNegScale)
    set tSum := expNegScale + t1 + t2 + t3 + t4 + t5 + t6 + t7 + t8
    set erHi := (expNegScale * expNegScale + tSum - 1) / tSum
    have ht1 : (t1 : ℝ) / expNegScale ≤ rR ^ 1 / (Nat.factorial 1 : ℝ) := by
      unfold t1 rR; simp
    have ht2 : (t2 : ℝ) / expNegScale ≤ rR ^ 2 / (Nat.factorial 2 : ℝ) := by
      have h1 := nat_div_le_real_div (t1 * r) (2 * expNegScale) (by positivity)
      have h2 : (t2 : ℝ) / expNegScale ≤ ((t1 : ℝ) / expNegScale) * rR / 2 := by
        unfold t2 rR
        calc ((t1 * r / (2 * expNegScale) : ℕ) : ℝ) / expNegScale
            ≤ ((t1 * r : ℕ) : ℝ) / ((2 * expNegScale : ℕ) : ℝ) / expNegScale :=
              div_le_div_of_nonneg_right h1 (le_of_lt hSpos)
          _ = ((t1 : ℝ) / expNegScale) * ((r : ℝ) / expNegScale) / 2 := by push_cast; ring
      have h3 : ((t1 : ℝ) / expNegScale) * rR / 2 ≤ rR ^ 2 / (Nat.factorial 2 : ℝ) := by
        have : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
        rw [this]; unfold t1 rR; ring_nf; exact le_refl _
      exact le_trans h2 h3
    have hstep : ∀ (a k : ℕ), 0 < k → (a : ℝ) / expNegScale ≤ rR ^ (k - 1) / (Nat.factorial (k - 1) : ℝ) →
        (((a * r) / (k * expNegScale) : ℕ) : ℝ) / expNegScale ≤ rR ^ k / (Nat.factorial k : ℝ) := by
      intro a k hk ha
      have h1 := nat_div_le_real_div (a * r) (k * expNegScale) (by positivity)
      have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have h2 : (((a * r) / (k * expNegScale) : ℕ) : ℝ) / expNegScale ≤ ((a : ℝ) / expNegScale) * rR / (k : ℝ) := by
        unfold rR
        calc (((a * r) / (k * expNegScale) : ℕ) : ℝ) / expNegScale
            ≤ ((a * r : ℕ) : ℝ) / ((k * expNegScale : ℕ) : ℝ) / expNegScale :=
              div_le_div_of_nonneg_right h1 (le_of_lt hSpos)
          _ = ((a : ℝ) / expNegScale) * ((r : ℝ) / expNegScale) / (k : ℝ) := by push_cast; ring
      have hkm1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
      have hfac : (Nat.factorial k : ℝ) = (k : ℝ) * (Nat.factorial (k - 1) : ℝ) := by
        have h := Nat.factorial_succ (k - 1); rw [hkm1] at h
        exact_mod_cast h
      have hrp : rR ^ k = rR ^ (k - 1) * rR := by conv_lhs => rw [← hkm1, pow_succ]
      have h3 : ((a : ℝ) / expNegScale) * rR / (k : ℝ) ≤ rR ^ k / (Nat.factorial k : ℝ) := by
        rw [hrp, hfac]
        calc ((a : ℝ) / expNegScale) * rR / (k : ℝ)
            ≤ (rR ^ (k - 1) / (Nat.factorial (k - 1) : ℝ)) * rR / (k : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha hr0) (le_of_lt hkR)
          _ = rR ^ (k - 1) * rR / ((k : ℝ) * (Nat.factorial (k - 1) : ℝ)) := by ring
      exact le_trans h2 h3
    have ht3 : (t3 : ℝ) / expNegScale ≤ rR ^ 3 / (Nat.factorial 3 : ℝ) := hstep t2 3 (by norm_num) ht2
    have ht4 : (t4 : ℝ) / expNegScale ≤ rR ^ 4 / (Nat.factorial 4 : ℝ) := hstep t3 4 (by norm_num) ht3
    have ht5 : (t5 : ℝ) / expNegScale ≤ rR ^ 5 / (Nat.factorial 5 : ℝ) := hstep t4 5 (by norm_num) ht4
    have ht6 : (t6 : ℝ) / expNegScale ≤ rR ^ 6 / (Nat.factorial 6 : ℝ) := hstep t5 6 (by norm_num) ht5
    have ht7 : (t7 : ℝ) / expNegScale ≤ rR ^ 7 / (Nat.factorial 7 : ℝ) := hstep t6 7 (by norm_num) ht6
    have ht8 : (t8 : ℝ) / expNegScale ≤ rR ^ 8 / (Nat.factorial 8 : ℝ) := hstep t7 8 (by norm_num) ht7
    have htSum_le : (tSum : ℝ) / expNegScale ≤ Real.exp rR := by
      have hsum : (tSum : ℝ) / expNegScale ≤ ∑ j ∈ Finset.range 9, rR ^ j / (Nat.factorial j : ℝ) := by
        have hrange : (∑ j ∈ Finset.range 9, rR ^ j / (Nat.factorial j : ℝ)) =
            1 + rR ^ 1 / (Nat.factorial 1 : ℝ) + rR ^ 2 / (Nat.factorial 2 : ℝ) +
            rR ^ 3 / (Nat.factorial 3 : ℝ) + rR ^ 4 / (Nat.factorial 4 : ℝ) +
            rR ^ 5 / (Nat.factorial 5 : ℝ) + rR ^ 6 / (Nat.factorial 6 : ℝ) +
            rR ^ 7 / (Nat.factorial 7 : ℝ) + rR ^ 8 / (Nat.factorial 8 : ℝ) := by
          simp [Finset.sum_range_succ]
        rw [hrange]
        have hsplit : (tSum : ℝ) / expNegScale =
            1 + (t1 : ℝ) / expNegScale + (t2 : ℝ) / expNegScale + (t3 : ℝ) / expNegScale +
            (t4 : ℝ) / expNegScale + (t5 : ℝ) / expNegScale + (t6 : ℝ) / expNegScale +
            (t7 : ℝ) / expNegScale + (t8 : ℝ) / expNegScale := by
          unfold tSum; push_cast; field_simp
        rw [hsplit]; linarith
      exact le_trans hsum (Real.sum_le_exp_of_nonneg hr0 9)
    have htSum_pos : 0 < tSum := by
      have hS1 : 0 < expNegScale := by decide
      unfold tSum; positivity
    have her : Real.exp (-rR) ≤ (erHi : ℝ) / expNegScale := by
      have htPosR : (0 : ℝ) < (tSum : ℝ) := by exact_mod_cast htSum_pos
      have hinv : Real.exp (-rR) ≤ ((tSum : ℝ) / expNegScale)⁻¹ := by
        rw [Real.exp_neg]; exact inv_anti₀ (div_pos htPosR hSpos) htSum_le
      have hceil : expNegScale * expNegScale ≤ erHi * tSum := by
        unfold erHi
        have := Nat.lt_div_mul_add (a := expNegScale * expNegScale + tSum - 1) htSum_pos
        omega
      have hceilR : (expNegScale : ℝ) * (expNegScale : ℝ) ≤ (erHi : ℝ) * (tSum : ℝ) := by exact_mod_cast hceil
      have hinv2 : ((tSum : ℝ) / expNegScale)⁻¹ ≤ (erHi : ℝ) / expNegScale := by
        rw [inv_div, div_le_div_iff₀ htPosR hSpos]; linarith
      exact le_trans hinv hinv2
    have hq_split : -((qS : ℝ) / expNegScale) = -(m : ℝ) + (-rR) := by
      have hdm : qS = m * expNegScale + r := by
        unfold m r; have := Nat.div_add_mod qS expNegScale; linarith
      have hdmR : (qS : ℝ) = (m : ℝ) * expNegScale + (r : ℝ) := by exact_mod_cast hdm
      unfold rR; rw [hdmR]; field_simp; ring
    rw [hq_split, Real.exp_add]
    have hmul := mul_le_mul (exp_neg_nat_le_expNegIntHi m) her (le_of_lt (Real.exp_pos _)) (by positivity)
    have hceil2 : erHi * expNegIntHi m ≤ ((erHi * expNegIntHi m + expNegScale - 1) / expNegScale) * expNegScale := by
      have := Nat.lt_div_mul_add (a := erHi * expNegIntHi m + expNegScale - 1) hS0
      omega
    have hceil2R : (erHi : ℝ) * (expNegIntHi m : ℝ) ≤
        (((erHi * expNegIntHi m + expNegScale - 1) / expNegScale : ℕ) : ℝ) * expNegScale := by
      exact_mod_cast hceil2
    have hfin : ((expNegIntHi m : ℝ) / expNegScale) * ((erHi : ℝ) / expNegScale) ≤
        (((erHi * expNegIntHi m + expNegScale - 1) / expNegScale : ℕ) : ℝ) / expNegScale := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hSpos]; nlinarith
    exact le_trans hmul hfin

/-- Concavity of `x ↦ exp(-x³)` on `[0, 8735/10000]` and convexity on `[8736/10000, ∞)`. -/
lemma exp_neg_cube_deriv (x : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (-(x ^ 3))) (-(3 * x ^ 2) * Real.exp (-(x ^ 3))) x := by
  have h1 := ((hasDerivAt_id' x).fun_pow 3).fun_neg
  convert h1.exp using 1; ring

lemma exp_neg_cube_deriv2 (x : ℝ) :
    HasDerivAt (fun x : ℝ => -(3 * x ^ 2) * Real.exp (-(x ^ 3)))
      (3 * x * (3 * x ^ 3 - 2) * Real.exp (-(x ^ 3))) x := by
  have h1 := (((hasDerivAt_id' x).fun_pow 2).const_mul (3 : ℝ)).fun_neg
  have h2 := exp_neg_cube_deriv x
  convert h1.fun_mul h2 using 1; ring

lemma exp_neg_cube_antitone_deriv_on_concave :
    AntitoneOn (fun x : ℝ => -(3 * x ^ 2) * Real.exp (-(x ^ 3))) (Icc (0 : ℝ) (8735 / 10000)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (by fun_prop : Continuous _).continuousOn
    (fun x _ => (exp_neg_cube_deriv2 x).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [(exp_neg_cube_deriv2 x).deriv]
  have hx0 : 0 ≤ x := le_of_lt hx.1
  have hx3 : 3 * x ^ 3 - 2 ≤ 0 := by
    have hle : x ^ 3 ≤ (8735 / 10000 : ℝ) ^ 3 := pow_le_pow_left₀ hx0 (le_of_lt hx.2) 3
    norm_num at hle; linarith
  have hexp : 0 < Real.exp (-(x ^ 3)) := Real.exp_pos _
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 3 * x) hx3]

lemma exp_neg_cube_monotone_deriv_on_convex :
    MonotoneOn (fun x : ℝ => -(3 * x ^ 2) * Real.exp (-(x ^ 3))) (Ici (8736 / 10000 : ℝ)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici _) (by fun_prop : Continuous _).continuousOn
    (fun x _ => (exp_neg_cube_deriv2 x).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  rw [interior_Ici] at hx
  rw [(exp_neg_cube_deriv2 x).deriv]
  have hxgt : (8736 / 10000 : ℝ) < x := hx
  have hx0 : 0 ≤ x := by linarith
  have hx3 : 0 ≤ 3 * x ^ 3 - 2 := by
    have hle : (8736 / 10000 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) (le_of_lt hxgt) 3
    norm_num at hle; linarith
  have hexp : 0 < Real.exp (-(x ^ 3)) := Real.exp_pos _
  positivity

/-- Scaled `qS = ⌊(X / 10000)³ * 10⁷⌋ = (X * X * X) / 100000`. -/
def qSOfX (X : ℕ) : ℕ := (X * X * X) / 100000

lemma qSOfX_le (X : ℕ) : (qSOfX X : ℝ) / expNegScale ≤ ((X : ℝ) / 10000) ^ 3 := by
  have h1 := nat_div_le_real_div (X * X * X) 100000 (by norm_num)
  unfold qSOfX expNegScale
  calc (((X * X * X) / 100000 : ℕ) : ℝ) / 10000000
      ≤ ((X * X * X : ℕ) : ℝ) / (100000 : ℝ) / 10000000 :=
        div_le_div_of_nonneg_right h1 (by norm_num)
    _ = ((X : ℝ) / 10000) ^ 3 := by push_cast; ring

/-- Generic uniform concave midpoint sum on `[X0/10000, (X0 + k * step)/10000]` with EVEN `step = 2 * half`. -/
def sumMidBlock (X0 half : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc =>
    let xm := X0 + k * (2 * half) + half
    sumMidBlock X0 half k (acc + expNegHi64 (qSOfX xm))

/-- Generic uniform convex trapezoid sum on `[X0/10000, (X0 + k * step)/10000]`. -/
def sumTrapBlock (X0 step : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc =>
    let e0 := expNegHi64 (qSOfX (X0 + k * step))
    let e1 := expNegHi64 (qSOfX (X0 + (k + 1) * step))
    sumTrapBlock X0 step k (acc + e0 + e1)

lemma sumMidBlock_sound {X0 half : ℕ} :
    ∀ k acc : ℕ, X0 + k * (2 * half) ≤ 8735 →
      (∫ x in ((X0 : ℝ) / 10000)..(((X0 + k * (2 * half) : ℕ) : ℝ) / 10000), Real.exp (-(x ^ 3))) +
        ((2 * half : ℕ) : ℝ) * (acc : ℝ) / (10000 * expNegScale) ≤
      ((2 * half : ℕ) : ℝ) * (sumMidBlock X0 half k acc : ℝ) / (10000 * expNegScale) := by
  intro k
  induction k with
  | zero => intro acc _; simp [sumMidBlock]
  | succ i ih =>
    intro acc hle
    simp only [sumMidBlock]
    set a : ℝ := ((X0 + i * (2 * half) : ℕ) : ℝ) / 10000
    set b : ℝ := ((X0 + (i + 1) * (2 * half) : ℕ) : ℝ) / 10000
    have hab : a ≤ b := by
      unfold a b; refine div_le_div_of_nonneg_right ?_ (by norm_num)
      exact_mod_cast (show X0 + i * (2 * half) ≤ X0 + (i + 1) * (2 * half) by nlinarith)
    have ha0 : 0 ≤ a := by unfold a; positivity
    have hb_le : b ≤ 8735 / 10000 := by
      unfold b; refine div_le_div_of_nonneg_right ?_ (by norm_num); exact_mod_cast hle
    have hmid := integral_le_midpoint_of_concave hab
      (by fun_prop : Continuous _).continuousOn
      (fun x _ => exp_neg_cube_deriv x)
      (exp_neg_cube_antitone_deriv_on_concave.mono fun x hx => ⟨le_trans ha0 hx.1, le_trans hx.2 hb_le⟩)
    have hba : b - a = ((2 * half : ℕ) : ℝ) / 10000 := by
      unfold a b; push_cast; ring
    have hm_eq : (a + b) / 2 = ((X0 + i * (2 * half) + half : ℕ) : ℝ) / 10000 := by
      unfold a b; push_cast; ring
    have he := exp_neg_le_expNegHi64 (qSOfX_le (X0 + i * (2 * half) + half))
    have hpanel : (b - a) * Real.exp (-(((a + b) / 2) ^ 3)) ≤
        ((2 * half : ℕ) : ℝ) * (expNegHi64 (qSOfX (X0 + i * (2 * half) + half)) : ℝ) / (10000 * expNegScale) := by
      rw [hba, hm_eq]
      have h1 := mul_le_mul_of_nonneg_left he (by positivity : (0 : ℝ) ≤ ((2 * half : ℕ) : ℝ) / 10000)
      convert h1 using 1; ring
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (a := (X0 : ℝ) / 10000) (b := a) (c := b)
      ((by fun_prop : Continuous (fun x : ℝ => Real.exp (-(x ^ 3)))).intervalIntegrable (μ := volume) _ _)
      ((by fun_prop : Continuous (fun x : ℝ => Real.exp (-(x ^ 3)))).intervalIntegrable (μ := volume) _ _)
    have hih := ih (acc + expNegHi64 (qSOfX (X0 + i * (2 * half) + half))) (by nlinarith)
    have hacc_split : ((2 * half : ℕ) : ℝ) * ((acc + expNegHi64 (qSOfX (X0 + i * (2 * half) + half)) : ℕ) : ℝ) /
        (10000 * expNegScale) =
        ((2 * half : ℕ) : ℝ) * (acc : ℝ) / (10000 * expNegScale) +
        ((2 * half : ℕ) : ℝ) * (expNegHi64 (qSOfX (X0 + i * (2 * half) + half)) : ℝ) / (10000 * expNegScale) := by
      push_cast; ring
    rw [hacc_split] at hih
    rw [← hsplit]
    linarith

lemma sumTrapBlock_sound {X0 step : ℕ} (hX0 : 8736 ≤ X0) :
    ∀ k acc : ℕ,
      (∫ x in ((X0 : ℝ) / 10000)..(((X0 + k * step : ℕ) : ℝ) / 10000), Real.exp (-(x ^ 3))) +
        (step : ℝ) * (acc : ℝ) / (20000 * expNegScale) ≤
      (step : ℝ) * (sumTrapBlock X0 step k acc : ℝ) / (20000 * expNegScale) := by
  intro k
  induction k with
  | zero => intro acc; simp [sumTrapBlock]
  | succ i ih =>
    intro acc
    simp only [sumTrapBlock]
    set a : ℝ := ((X0 + i * step : ℕ) : ℝ) / 10000
    set b : ℝ := ((X0 + (i + 1) * step : ℕ) : ℝ) / 10000
    have hab : a ≤ b := by
      unfold a b; refine div_le_div_of_nonneg_right ?_ (by norm_num)
      exact_mod_cast (show X0 + i * step ≤ X0 + (i + 1) * step by nlinarith)
    have ha_ge : (8736 / 10000 : ℝ) ≤ a := by
      unfold a; refine div_le_div_of_nonneg_right ?_ (by norm_num); exact_mod_cast (by omega : 8736 ≤ X0 + i * step)
    have htrap := integral_le_trapezoid_of_convex hab
      (by fun_prop : Continuous _).continuousOn
      (fun x _ => exp_neg_cube_deriv x)
      (exp_neg_cube_monotone_deriv_on_convex.mono fun x hx => le_trans ha_ge hx.1)
    have hba : (b - a) / 2 = (step : ℝ) / 20000 := by
      unfold a b; push_cast; ring
    have he0 := exp_neg_le_expNegHi64 (qSOfX_le (X0 + i * step))
    have he1 := exp_neg_le_expNegHi64 (qSOfX_le (X0 + (i + 1) * step))
    have hpanel : ((b - a) / 2) * (Real.exp (-(a ^ 3)) + Real.exp (-(b ^ 3))) ≤
        (step : ℝ) * ((expNegHi64 (qSOfX (X0 + i * step)) + expNegHi64 (qSOfX (X0 + (i + 1) * step)) : ℕ) : ℝ) /
          (20000 * expNegScale) := by
      rw [hba]
      have hsum : Real.exp (-(a ^ 3)) + Real.exp (-(b ^ 3)) ≤
          ((expNegHi64 (qSOfX (X0 + i * step)) + expNegHi64 (qSOfX (X0 + (i + 1) * step)) : ℕ) : ℝ) / expNegScale := by
        rw [Nat.cast_add, add_div]; exact add_le_add he0 he1
      have h1 := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ (step : ℝ) / 20000)
      convert h1 using 1; ring
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (a := (X0 : ℝ) / 10000) (b := a) (c := b)
      ((by fun_prop : Continuous (fun x : ℝ => Real.exp (-(x ^ 3)))).intervalIntegrable (μ := volume) _ _)
      ((by fun_prop : Continuous (fun x : ℝ => Real.exp (-(x ^ 3)))).intervalIntegrable (μ := volume) _ _)
    have hih := ih (acc + expNegHi64 (qSOfX (X0 + i * step)) + expNegHi64 (qSOfX (X0 + (i + 1) * step)))
    have hacc_split : (step : ℝ) * ((acc + expNegHi64 (qSOfX (X0 + i * step)) +
        expNegHi64 (qSOfX (X0 + (i + 1) * step)) : ℕ) : ℝ) / (20000 * expNegScale) =
        (step : ℝ) * (acc : ℝ) / (20000 * expNegScale) +
        (step : ℝ) * ((expNegHi64 (qSOfX (X0 + i * step)) + expNegHi64 (qSOfX (X0 + (i + 1) * step)) : ℕ) : ℝ) /
          (20000 * expNegScale) := by
      push_cast; ring
    rw [hacc_split] at hih
    rw [← hsplit]
    linarith

/-- Top-level pure `Nat` certificate sum for `∫_0^∞ exp(-x³) dx` (scaled by `20000 * 10^7`). -/
def gamma73Tot20k : ℕ :=
  216 * sumMidBlock 0 54 80 0 +
  4 * sumMidBlock 8640 1 47 0 +
  4 * expNegHi64 (qSOfX 8734) +
  18 * sumTrapBlock 8736 18 348 0 +
  50 * sumTrapBlock 15000 50 200 0 +
  70000

lemma gamma73Tot20k_cert : 81 * gamma73Tot20k ^ 3 < 32 * (2 * expNegScale) ^ 3 * 12170 ^ 3 := by
  decide +kernel

/-- Kernel-certified proof of Theorem 5 Claim 2 elementary `n = 3` upper bound (Eq. (42)):
`cNKPlusElem 3 = 2 (3/4)^(7/3) Γ(7/3) < 1.2170`, verified purely in Lean's kernel via `decide +kernel`! -/
theorem law5_cNKPlusElem_n3_lt : cNKPlusElem 3 < (12170 : ℝ) / 10000 := by
  -- Block 1: [0, 8720/10000] (80 panels, half=54? No, 8720 = 40 * 218 = 80 * 109 -> odd! Use 8720 = 40 * 218 -> half=109, OR 8720 = 80 * 109; use 8640 = 80 * 108 (half=54) + [8640, 8734] = 47 * 2 (half=1)!)
  have hb1 := sumMidBlock_sound (X0 := 0) (half := 54) 80 0 (by norm_num)
  have hb2 := sumMidBlock_sound (X0 := 8640) (half := 1) 47 0 (by norm_num)
  -- Strip [8734/10000, 8736/10000] (width 2/10000)
  have hstrip : (∫ x in (8734 / 10000 : ℝ)..(8736 / 10000 : ℝ), Real.exp (-(x ^ 3))) ≤
      (4 : ℝ) * (expNegHi64 (qSOfX 8734) : ℝ) / (20000 * expNegScale) := by
    have hmono : ∀ x ∈ Icc (8734 / 10000 : ℝ) (8736 / 10000 : ℝ),
        Real.exp (-(x ^ 3)) ≤ Real.exp (-((8734 / 10000 : ℝ) ^ 3)) := fun x hx =>
      Real.exp_le_exp.mpr (by linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8734 / 10000) hx.1 3])
    have hle := intervalIntegral.integral_mono_on (by norm_num : (8734 / 10000 : ℝ) ≤ 8736 / 10000)
      ((by fun_prop : Continuous (fun x : ℝ => Real.exp (-(x ^ 3)))).intervalIntegrable _ _)
      (intervalIntegrable_const (μ := volume)) hmono
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    have he := exp_neg_le_expNegHi64 (qSOfX_le 8734)
    have h1 := mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 8736 / 10000 - 8734 / 10000)
    exact le_trans hle (by convert h1 using 1; ring)
  -- Convex [8736/10000, 15000/10000] (width 6264 = 348 * 18) and [15000/10000, 25000/10000] (200 * 50)
  have hb4 := sumTrapBlock_sound (X0 := 8736) (step := 18) (by norm_num) 348 0
  have hb5 := sumTrapBlock_sound (X0 := 15000) (step := 50) (by norm_num) 200 0
  -- [25000/10000, 3] (width 0.5, exp(-2.5^3) ≤ exp(-15.625) ≤ 2 / 10^7, integral ≤ 1 / 10^7)
  have hb6 : (∫ x in (25000 / 10000 : ℝ)..3, Real.exp (-(x ^ 3))) ≤ (30000 : ℝ) / (20000 * expNegScale) := by
    have hmono : ∀ x ∈ Icc (25000 / 10000 : ℝ) 3,
        Real.exp (-(x ^ 3)) ≤ Real.exp (-((25000 / 10000 : ℝ) ^ 3)) := fun x hx =>
      Real.exp_le_exp.mpr (by linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 25000 / 10000) hx.1 3])
    have hle := intervalIntegral.integral_mono_on (by norm_num : (25000 / 10000 : ℝ) ≤ 3)
      ((by fun_prop : Continuous (fun x : ℝ => Real.exp (-(x ^ 3)))).intervalIntegrable _ _)
      (intervalIntegrable_const (μ := volume)) hmono
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    have he := exp_neg_le_expNegHi64 (qSOfX_le 25000)
    have hcmp : expNegHi64 (qSOfX 25000) ≤ 3 := by decide +kernel
    have hcmpR : (expNegHi64 (qSOfX 25000) : ℝ) ≤ 3 := by exact_mod_cast hcmp
    have hSpos : (0 : ℝ) < (expNegScale : ℝ) := by unfold expNegScale; norm_num
    have he2 : Real.exp (-((25000 / 10000 : ℝ) ^ 3)) ≤ 3 / (expNegScale : ℝ) :=
      le_trans (by simpa using he) (div_le_div_of_nonneg_right hcmpR (le_of_lt hSpos))
    have h1 := mul_le_mul_of_nonneg_left he2 (by norm_num : (0 : ℝ) ≤ 3 - 25000 / 10000)
    exact le_trans hle (by convert h1 using 1; ring)
  -- Tail (3, ∞): ≤ exp(-27) ≤ 2 / 10^7
  have htail : (∫ x in Ioi (3 : ℝ), Real.exp (-(x ^ 3))) ≤ (20000 : ℝ) * 2 / (20000 * expNegScale) := by
    refine le_trans integral_exp_neg_cube_tail ?_
    have he := exp_neg_nat_le_expNegIntHi 27
    have h1 : (expNegIntHi 27 : ℝ) = 2 := by unfold expNegIntHi; norm_num
    have h2 : (-(27 : ℕ) : ℝ) = (-27 : ℝ) := by norm_num
    rw [h1, h2] at he
    have h3 : (20000 : ℝ) * 2 / (20000 * expNegScale) = 2 / (expNegScale : ℝ) := by ring
    rw [h3]; exact he
  -- Combine all pieces!
  have hsplit_all : (∫ x in Ioi (0 : ℝ), Real.exp (-(x ^ 3))) =
      (∫ x in (0 : ℝ)..(8640 / 10000 : ℝ), Real.exp (-(x ^ 3))) +
      (∫ x in (8640 / 10000 : ℝ)..(8734 / 10000 : ℝ), Real.exp (-(x ^ 3))) +
      (∫ x in (8734 / 10000 : ℝ)..(8736 / 10000 : ℝ), Real.exp (-(x ^ 3))) +
      (∫ x in (8736 / 10000 : ℝ)..(15000 / 10000 : ℝ), Real.exp (-(x ^ 3))) +
      (∫ x in (15000 / 10000 : ℝ)..(25000 / 10000 : ℝ), Real.exp (-(x ^ 3))) +
      (∫ x in (25000 / 10000 : ℝ)..3, Real.exp (-(x ^ 3))) +
      (∫ x in Ioi (3 : ℝ), Real.exp (-(x ^ 3))) := by
    have hint_tail : IntegrableOn (fun x : ℝ => Real.exp (-(x ^ 3))) (Ioi 3) volume := by
      have hle : ∀ x ∈ Ioi (3 : ℝ), Real.exp (-(x ^ 3)) ≤ Real.exp (-27 - (x - 3)) := fun x hx =>
        Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (x - 3), hx.out])
      have hint_rhs : IntegrableOn (fun x : ℝ => Real.exp (-27 - (x - 3))) (Ioi 3) volume := by
        have hd : ∀ x ∈ Ici (3 : ℝ),
            HasDerivAt (fun x : ℝ => -Real.exp (-27 - (x - 3))) (Real.exp (-27 - (x - 3))) x := by
          intro x _
          have hm : HasDerivAt (fun x : ℝ => -27 - (x - 3)) (-1) x := by
            have h1 := (hasDerivAt_const x (-27 : ℝ)).fun_sub ((hasDerivAt_id' x).sub_const (3 : ℝ))
            convert h1 using 1; ring
          convert hm.exp.fun_neg using 1; ring
        have hlim : Tendsto (fun x : ℝ => -Real.exp (-27 - (x - 3))) atTop (𝓝 0) := by
          have h1 : Tendsto (fun x : ℝ => -27 - (x - 3)) atTop atBot := by
            have : (fun x : ℝ => -27 - (x - 3)) = fun x => (-24 : ℝ) + (-1 : ℝ) * x := by ext x; ring
            rw [this]
            exact tendsto_const_nhds.add_atBot (tendsto_id.const_mul_atTop_of_neg (by norm_num))
          simpa using (Real.tendsto_exp_atBot.comp h1).neg
        exact integrableOn_Ioi_deriv_of_nonneg ((by fun_prop : Continuous _).continuousOn 3 (by simp))
          (fun x hx => hd x (le_of_lt hx)) (fun x _ => le_of_lt (Real.exp_pos _)) hlim
      refine hint_rhs.mono' (by fun_prop : Continuous _).aestronglyMeasurable ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_
      rw [Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]; exact hle x hx
    have hint_03 : IntegrableOn (fun x : ℝ => Real.exp (-(x ^ 3))) (Ioc 0 3) volume :=
      ((by fun_prop : Continuous _).continuousOn).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hunion : Ioc (0 : ℝ) 3 ∪ Ioi (3 : ℝ) = Ioi (0 : ℝ) := Ioc_union_Ioi_eq_Ioi (by norm_num)
    have hdisj : Disjoint (Ioc (0 : ℝ) 3) (Ioi (3 : ℝ)) := Set.disjoint_left.mpr fun x hx1 hx2 =>
      not_lt_of_ge hx1.2 hx2
    have h03 : (∫ x in Ioi (0 : ℝ), Real.exp (-(x ^ 3))) =
        (∫ x in (0 : ℝ)..3, Real.exp (-(x ^ 3))) + ∫ x in Ioi (3 : ℝ), Real.exp (-(x ^ 3)) := by
      rw [← hunion, setIntegral_union hdisj measurableSet_Ioi hint_03 hint_tail,
        intervalIntegral.integral_of_le (by norm_num)]
    have hc := fun a b : ℝ => (by fun_prop : Continuous (fun x : ℝ => Real.exp (-(x ^ 3)))).intervalIntegrable (μ := volume) a b
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hc 0 (8640/10000)) (hc (8640/10000) (8734/10000))
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hc 0 (8734/10000)) (hc (8734/10000) (8736/10000))
    have h3 := intervalIntegral.integral_add_adjacent_intervals (hc 0 (8736/10000)) (hc (8736/10000) (15000/10000))
    have h4 := intervalIntegral.integral_add_adjacent_intervals (hc 0 (15000/10000)) (hc (15000/10000) (25000/10000))
    have h5 := intervalIntegral.integral_add_adjacent_intervals (hc 0 (25000/10000)) (hc (25000/10000) 3)
    linarith
  have htot_le : (∫ x in Ioi (0 : ℝ), Real.exp (-(x ^ 3))) ≤ (gamma73Tot20k : ℝ) / (20000 * expNegScale) := by
    rw [hsplit_all]
    have hb1' : (∫ x in (0 : ℝ)..(8640 / 10000 : ℝ), Real.exp (-(x ^ 3))) ≤
        108 * (sumMidBlock 0 54 80 0 : ℝ) / (10000 * expNegScale) := by
      have ha : ((0 : ℕ) : ℝ) / 10000 = 0 := by norm_num
      have hb : ((0 + 80 * (2 * 54) : ℕ) : ℝ) / 10000 = 8640 / 10000 := by norm_num
      have hc : ((2 * 54 : ℕ) : ℝ) = 108 := by norm_num
      rw [ha, hb, hc, Nat.cast_zero, mul_zero, zero_div, add_zero] at hb1; exact hb1
    have hb2' : (∫ x in (8640 / 10000 : ℝ)..(8734 / 10000 : ℝ), Real.exp (-(x ^ 3))) ≤
        2 * (sumMidBlock 8640 1 47 0 : ℝ) / (10000 * expNegScale) := by
      have ha : ((8640 : ℕ) : ℝ) / 10000 = 8640 / 10000 := by norm_num
      have hb : ((8640 + 47 * (2 * 1) : ℕ) : ℝ) / 10000 = 8734 / 10000 := by norm_num
      have hc : ((2 * 1 : ℕ) : ℝ) = 2 := by norm_num
      rw [ha, hb, hc, Nat.cast_zero, mul_zero, zero_div, add_zero] at hb2; exact hb2
    have hb4' : (∫ x in (8736 / 10000 : ℝ)..(15000 / 10000 : ℝ), Real.exp (-(x ^ 3))) ≤
        18 * (sumTrapBlock 8736 18 348 0 : ℝ) / (20000 * expNegScale) := by
      have ha : ((8736 : ℕ) : ℝ) / 10000 = 8736 / 10000 := by norm_num
      have hb : ((8736 + 348 * 18 : ℕ) : ℝ) / 10000 = 15000 / 10000 := by norm_num
      have hc : ((18 : ℕ) : ℝ) = 18 := by norm_num
      rw [ha, hb, hc, Nat.cast_zero, mul_zero, zero_div, add_zero] at hb4; exact hb4
    have hb5' : (∫ x in (15000 / 10000 : ℝ)..(25000 / 10000 : ℝ), Real.exp (-(x ^ 3))) ≤
        50 * (sumTrapBlock 15000 50 200 0 : ℝ) / (20000 * expNegScale) := by
      have ha : ((15000 : ℕ) : ℝ) / 10000 = 15000 / 10000 := by norm_num
      have hb : ((15000 + 200 * 50 : ℕ) : ℝ) / 10000 = 25000 / 10000 := by norm_num
      have hc : ((50 : ℕ) : ℝ) = 50 := by norm_num
      rw [ha, hb, hc, Nat.cast_zero, mul_zero, zero_div, add_zero] at hb5; exact hb5
    have hcast : (gamma73Tot20k : ℝ) / (20000 * expNegScale) =
        108 * (sumMidBlock 0 54 80 0 : ℝ) / (10000 * expNegScale) +
        2 * (sumMidBlock 8640 1 47 0 : ℝ) / (10000 * expNegScale) +
        4 * (expNegHi64 (qSOfX 8734) : ℝ) / (20000 * expNegScale) +
        18 * (sumTrapBlock 8736 18 348 0 : ℝ) / (20000 * expNegScale) +
        50 * (sumTrapBlock 15000 50 200 0 : ℝ) / (20000 * expNegScale) +
        (30000 : ℝ) / (20000 * expNegScale) +
        (20000 : ℝ) * 2 / (20000 * expNegScale) := by
      unfold gamma73Tot20k; push_cast; ring
    rw [hcast]
    exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hb1' hb2') hstrip) hb4') hb5') hb6) htail
  have hcertR : (81 : ℝ) * (gamma73Tot20k : ℝ) ^ 3 < 32 * (2 * (expNegScale : ℝ)) ^ 3 * 12170 ^ 3 := by
    exact_mod_cast gamma73Tot20k_cert
  set T : ℝ := (gamma73Tot20k : ℝ)
  have hT_nn : 0 ≤ T := by unfold T; positivity
  unfold cNKPlusElem
  have h73 : (2 * (3 : ℝ) + 1) / 3 = 7 / 3 := by norm_num
  have h34 : (3 : ℝ) / (3 + 1) = 3 / 4 := by norm_num
  rw [h73, h34, gamma_seven_thirds_eq_exp_cube]
  have hle_rhs : 2 * ((3 : ℝ) / 4) ^ ((7 : ℝ) / 3) * ((4 / 3 : ℝ) * ∫ x in Ioi (0 : ℝ), Real.exp (-(x ^ 3))) ≤
      2 * ((3 : ℝ) / 4) ^ ((7 : ℝ) / 3) * ((4 / 3 : ℝ) * (T / (20000 * expNegScale))) := by
    have hcoeff : 0 ≤ 2 * ((3 : ℝ) / 4) ^ ((7 : ℝ) / 3) * (4 / 3 : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htot_le (by norm_num)) (by positivity)
  refine lt_of_le_of_lt hle_rhs ?_
  have hcube_lt : (2 * ((3 : ℝ) / 4) ^ ((7 : ℝ) / 3) * ((4 / 3 : ℝ) * (T / (20000 * expNegScale)))) ^ (3 : ℕ) <
      ((12170 : ℝ) / 10000) ^ (3 : ℕ) := by
    have hpow3 : (((3 : ℝ) / 4) ^ ((7 : ℝ) / 3)) ^ (3 : ℕ) = ((3 : ℝ) / 4) ^ (7 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have : (7 : ℝ) / 3 * (3 : ℕ) = (7 : ℕ) := by norm_num
      rw [this, Real.rpow_natCast]
    have hlhs_eq : (2 * ((3 : ℝ) / 4) ^ ((7 : ℝ) / 3) * ((4 / 3 : ℝ) * (T / (20000 * expNegScale)))) ^ (3 : ℕ) =
        (81 / 32 : ℝ) * (T / (20000 * expNegScale)) ^ (3 : ℕ) := by
      calc (2 * ((3 : ℝ) / 4) ^ ((7 : ℝ) / 3) * ((4 / 3 : ℝ) * (T / (20000 * expNegScale)))) ^ 3
          = 8 * (((3 : ℝ) / 4) ^ ((7 : ℝ) / 3)) ^ 3 * (4 / 3 : ℝ) ^ 3 *
              (T / (20000 * expNegScale)) ^ 3 := by ring
        _ = 8 * ((3 : ℝ) / 4) ^ 7 * (4 / 3 : ℝ) ^ 3 *
              (T / (20000 * expNegScale)) ^ 3 := by rw [hpow3]
        _ = (81 / 32 : ℝ) * (T / (20000 * expNegScale)) ^ 3 := by norm_num
    rw [hlhs_eq, div_pow, div_pow]
    have hS3 : (0 : ℝ) < (20000 * (expNegScale : ℝ)) ^ 3 := by unfold expNegScale; positivity
    rw [mul_div_assoc', div_lt_div_iff₀ hS3 (by norm_num : (0 : ℝ) < 10000 ^ 3)]
    have hfac : (20000 * (expNegScale : ℝ)) ^ 3 = 10000 ^ 3 * (2 * (expNegScale : ℝ)) ^ 3 := by ring
    rw [hfac]
    have hmul : (81 : ℝ) * T ^ 3 * 10000 ^ 3 < 32 * (10000 ^ 3 * (2 * (expNegScale : ℝ)) ^ 3) * 12170 ^ 3 := by
      calc (81 : ℝ) * T ^ 3 * 10000 ^ 3
          < (32 * (2 * (expNegScale : ℝ)) ^ 3 * 12170 ^ 3) * 10000 ^ 3 :=
            mul_lt_mul_of_pos_right hcertR (by norm_num)
        _ = 32 * (10000 ^ 3 * (2 * (expNegScale : ℝ)) ^ 3) * 12170 ^ 3 := by ring
    have h32 : (0 : ℝ) < 32 := by norm_num
    have := (div_lt_iff₀ h32).mpr (by linarith : (81 : ℝ) * T ^ 3 * 10000 ^ 3 <
      (12170 ^ 3 * (10000 ^ 3 * (2 * (expNegScale : ℝ)) ^ 3)) * 32)
    linarith
  have hcube_rpow : (2 * ((3 : ℝ) / 4) ^ ((7 : ℝ) / 3) * ((4 / 3 : ℝ) * (T / (20000 * expNegScale)))) ^ (3 : ℝ) <
      ((12170 : ℝ) / 10000) ^ (3 : ℝ) := by
    simpa [Real.rpow_natCast] using hcube_lt
  have hlt := Real.rpow_lt_rpow (by positivity) hcube_rpow (by norm_num : (0 : ℝ) < 1 / 3)
  rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
    show (3 : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one, Real.rpow_one] at hlt
  exact hlt

end GlenStokesIceLaw.NumCert
