-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import GlenStokesIceLaw.Proofs.NumCertEngine

@[expose] public section

/-!
# Kernel-Certified 2D Trial Integral Enclosures (Laws 2A and 5)

Proves all five non-elementary 2D trial integral upper bounds in Theorems 2 and 5 directly
inside Lean's kernel (`decide +kernel`, zero custom axioms, pure kernel reduction):
1. `law2_rise_opt_lt`: `∫_0^∞ ∫_0^{π/2} riseOptIntegrandU 0.880 u θ dθ du < 15.997`
2. `law2_rise_elem_lt`: `∫_0^1 ∫_0^{π/2} riseElemIntegrandT t θ dθ dt < 18.220`
3. `law2_rise_hermite2_lt`: `∫_0^1 ∫_0^{π/2} riseHermiteIntegrandS 2 s θ dθ ds < 40.68`
4. `law2_rise_hermite3_lt`: `∫_0^1 ∫_0^{π/2} riseHermiteIntegrandS 3 s θ dθ ds < 27.436`
5. `law5_sliding_opt_lt`: `∫_0^∞ ∫_0^{π/2} slidingOptIntegrandU 1.251 1.163 u θ dθ du < 1.1741`

All intermediate `Nat` computations stay strictly below `2^62`, ensuring fast unboxed
reduction in Lean's kernel and independent kernel checkers (`leanchecker`, `lean4lean`,
`nanoda`, `con-ron`).
-/

open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace GlenStokesIceLaw.NumCert

/-! ### 1. Scales, `π` Bounds, Degree-4 Exponential Polynomial, and `expNegHi9` -/

def S9 : ℕ := 1000000000
def S8 : ℕ := 100000000
def CS : ℕ := 100000
def Qak : ℕ := 100000
def PI_LO9 : ℕ := 3141592653
def PI_HI9 : ℕ := 3141592654

/-- Strict call-by-value `Nat` binder for Lean's kernel (`Nat.casesOn` forces `x` to a `Nat` literal
once before substituting into `k`, eliminating `let`-duplication inside `decide +kernel`). -/
def letNat {α : Type*} (x : ℕ) (k : ℕ → α) : α :=
  match x with
  | 0 => k 0
  | m + 1 => k (m + 1)

lemma letNat_eq {α : Type*} (x : ℕ) (k : ℕ → α) : letNat x k = k x := by
  cases x <;> rfl

/-- Single-evaluation `max 1 x` (avoids duplicating `x` in kernel WHNF). -/
def max1 (x : ℕ) : ℕ :=
  match x with
  | 0 => 1
  | m + 1 => m + 1

lemma max1_pos (x : ℕ) : 0 < max1 x := by
  cases x <;> simp [max1]

/-- Strictly evaluate every pair in a `List (ℕ × ℕ)` once in Lean's kernel before passing to `k`. -/
def forcePairList {α : Type*} : List (ℕ × ℕ) → List (ℕ × ℕ) → (List (ℕ × ℕ) → α) → α
  | [], acc, k => k acc.reverse
  | (a, b) :: rest, acc, k =>
    letNat a fun a' => letNat b fun b' => forcePairList rest ((a', b') :: acc) k

lemma forcePairList_eq {α : Type*} (L acc : List (ℕ × ℕ)) (k : List (ℕ × ℕ) → α) :
    forcePairList L acc k = k (acc.reverse ++ L) := by
  induction L generalizing acc with
  | nil => simp [forcePairList]
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [forcePairList, letNat_eq, ih, List.reverse_cons, List.append_assoc, List.singleton_append]

lemma pi_lo9_le : (PI_LO9 : ℝ) / S9 ≤ Real.pi := by
  have h := Real.pi_gt_d20
  unfold PI_LO9 S9; linarith

lemma pi_le_hi9 : Real.pi ≤ (PI_HI9 : ℝ) / S9 := by
  have h := Real.pi_lt_d20
  unfold PI_HI9 S9; linarith

lemma nat_ceil_div_sound (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + b - 1) / b : ℕ) : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  have hnat : a ≤ ((a + b - 1) / b) * b := by
    have := Nat.lt_div_mul_add (a := a + b - 1) hb
    omega
  exact_mod_cast hnat

/-- Degree-4 polynomial upper bound `exp(-x) ≤ 1 - x + x²/2 - x³/6 + x⁴/24` for all `x ≥ 0`. -/
noncomputable def expPoly4 (x : ℝ) : ℝ :=
  1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24

lemma expPoly4_pos (x : ℝ) : 0 < expPoly4 x := by
  unfold expPoly4
  have h : 24 * (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24) =
      (x ^ 2 - 2 * x + 2) ^ 2 + 4 * (x - 2) ^ 2 + 4 := by ring
  nlinarith [sq_nonneg (x ^ 2 - 2 * x + 2), sq_nonneg (x - 2)]

lemma exp_neg_le_expPoly4 {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ expPoly4 x := by
  have h0 : ∀ t : ℝ, 0 ≤ t → Real.exp (-t) ≤ 1 := fun t ht =>
    Real.exp_le_one_iff.mpr (by linarith)
  have step : ∀ (f g : ℝ → ℝ), f 0 = 0 →
      (∀ t, HasDerivAt f (g t) t) → (∀ t, 0 ≤ t → 0 ≤ g t) → ∀ t, 0 ≤ t → 0 ≤ f t := by
    intro f g hf0 hderiv hg t ht
    have hmono : MonotoneOn f (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun y _ => (hderiv y).continuousAt.continuousWithinAt)
        (fun y _ => (hderiv y).differentiableAt.differentiableWithinAt)
        (fun y hy => by rw [(hderiv y).deriv]; exact hg y (le_of_lt (by rwa [interior_Ici] at hy)))
    have := hmono (by simp : (0 : ℝ) ∈ Ici 0) ht ht
    linarith
  have h1 : ∀ t, 0 ≤ t → 0 ≤ Real.exp (-t) - (1 - t) :=
    step (fun t => Real.exp (-t) - (1 - t)) (fun t => 1 - Real.exp (-t)) (by simp)
      (fun t => by
        have ha := ((hasDerivAt_id' t).fun_neg.exp).fun_sub ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t))
        convert ha using 1; ring)
      (fun t ht => by linarith [h0 t ht])
  have h2 : ∀ t, 0 ≤ t → 0 ≤ (1 - t + t ^ 2 / 2) - Real.exp (-t) :=
    step (fun t => (1 - t + t ^ 2 / 2) - Real.exp (-t)) (fun t => Real.exp (-t) - (1 - t)) (by simp)
      (fun t => by
        have ha := ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).fun_add
          (((hasDerivAt_id' t).fun_pow 2).div_const (2 : ℝ))
        convert ha.fun_sub ((hasDerivAt_id' t).fun_neg.exp) using 1; ring)
      h1
  have h3 : ∀ t, 0 ≤ t → 0 ≤ Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6) :=
    step (fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6))
      (fun t => (1 - t + t ^ 2 / 2) - Real.exp (-t)) (by simp)
      (fun t => by
        have ha := (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).fun_add
          (((hasDerivAt_id' t).fun_pow 2).div_const (2 : ℝ))).fun_sub
          (((hasDerivAt_id' t).fun_pow 3).div_const (6 : ℝ))
        convert ((hasDerivAt_id' t).fun_neg.exp).fun_sub ha using 1; ring)
      h2
  have h4 : ∀ t, 0 ≤ t → 0 ≤ expPoly4 t - Real.exp (-t) :=
    step (fun t => expPoly4 t - Real.exp (-t))
      (fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)) (by simp [expPoly4])
      (fun t => by
        unfold expPoly4
        have ha := ((((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).fun_add
          (((hasDerivAt_id' t).fun_pow 2).div_const (2 : ℝ))).fun_sub
          (((hasDerivAt_id' t).fun_pow 3).div_const (6 : ℝ))).fun_add
          (((hasDerivAt_id' t).fun_pow 4).div_const (24 : ℝ))
        convert ha.fun_sub ((hasDerivAt_id' t).fun_neg.exp) using 1; ring)
      h3
  linarith [h4 x hx]

/-- Exact moments `M_k(γ, h) = ∫_0^h s^k expPoly4(γ s) ds` (`k = 0, 1, 2`). -/
noncomputable def expMom (k : ℕ) (gam h : ℝ) : ℝ :=
  h ^ (k + 1) / (k + 1 : ℝ) - gam * h ^ (k + 2) / (k + 2 : ℝ) +
  gam ^ 2 * h ^ (k + 3) / (2 * (k + 3 : ℝ)) -
  gam ^ 3 * h ^ (k + 4) / (6 * (k + 4 : ℝ)) +
  gam ^ 4 * h ^ (k + 5) / (24 * (k + 5 : ℝ))

lemma integral_pow_mul_expPoly4 (k : ℕ) (gam h : ℝ) :
    (∫ s in (0 : ℝ)..h, s ^ k * expPoly4 (gam * s)) = expMom k gam h := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) h,
      HasDerivAt (fun s : ℝ =>
        s ^ (k + 1) / (k + 1 : ℝ) - gam * s ^ (k + 2) / (k + 2 : ℝ) +
        gam ^ 2 * s ^ (k + 3) / (2 * (k + 3 : ℝ)) -
        gam ^ 3 * s ^ (k + 4) / (6 * (k + 4 : ℝ)) +
        gam ^ 4 * s ^ (k + 5) / (24 * (k + 5 : ℝ)))
      (s ^ k * expPoly4 (gam * s)) s := by
    intro s _
    have h1 := ((hasDerivAt_id' s).fun_pow (k + 1)).div_const ((k + 1 : ℝ))
    have h2 := (((hasDerivAt_id' s).fun_pow (k + 2)).const_mul gam).div_const ((k + 2 : ℝ))
    have h3 := (((hasDerivAt_id' s).fun_pow (k + 3)).const_mul (gam ^ 2)).div_const (2 * (k + 3 : ℝ))
    have h4 := (((hasDerivAt_id' s).fun_pow (k + 4)).const_mul (gam ^ 3)).div_const (6 * (k + 4 : ℝ))
    have h5 := (((hasDerivAt_id' s).fun_pow (k + 5)).const_mul (gam ^ 4)).div_const (24 * (k + 5 : ℝ))
    have hc1 : (k + 1 : ℝ) ≠ 0 := by positivity
    have hc2 : (k + 2 : ℝ) ≠ 0 := by positivity
    have hc3 : (k + 3 : ℝ) ≠ 0 := by positivity
    have hc4 : (k + 4 : ℝ) ≠ 0 := by positivity
    have hc5 : (k + 5 : ℝ) ≠ 0 := by positivity
    convert (((h1.fun_sub h2).fun_add h3).fun_sub h4).fun_add h5 using 1
    unfold expPoly4
    have hp1 : s ^ (k + 1) = s ^ k * s := pow_succ s k
    have hp2 : s ^ (k + 2) = s ^ k * s ^ 2 := by rw [pow_add]
    have hp3 : s ^ (k + 3) = s ^ k * s ^ 3 := by rw [pow_add]
    have hp4 : s ^ (k + 4) = s ^ k * s ^ 4 := by rw [pow_add]
    push_cast
    rw [hp1, hp2, hp3, hp4]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by unfold expPoly4; fun_prop : Continuous _).intervalIntegrable _ _)]
  unfold expMom
  simp [zero_pow (Nat.succ_ne_zero _)]

/-- 24-entry unboxed 64-bit table for `ceil(exp(-m) * 10^9)`. -/
def expNegIntHi9 : ℕ → ℕ
  | 0 => 1000000000
  | 1 => 367879442
  | 2 => 135335284
  | 3 => 49787069
  | 4 => 18315639
  | 5 => 6737947
  | 6 => 2478753
  | 7 => 911882
  | 8 => 335463
  | 9 => 123410
  | 10 => 45400
  | 11 => 16702
  | 12 => 6145
  | 13 => 2261
  | 14 => 832
  | 15 => 306
  | 16 => 113
  | 17 => 42
  | 18 => 16
  | 19 => 6
  | 20 => 3
  | 21 => 1
  | 22 => 1
  | 23 => 1
  | _ => 1

/-- Pure linear Horner `expNegHi9` with strict `letNat` binders (zero `let`-duplication in kernel). -/
def expNegHi9 (q9 : ℕ) : ℕ :=
  letNat (q9 / S9) fun m =>
  if m ≥ 24 then 1
  else
    letNat (q9 % S9) fun r =>
    letNat (S9 + (S9 * r) / (10 * S9)) fun h9 =>
    letNat (S9 + (h9 * r) / (9 * S9)) fun h8 =>
    letNat (S9 + (h8 * r) / (8 * S9)) fun h7 =>
    letNat (S9 + (h7 * r) / (7 * S9)) fun h6 =>
    letNat (S9 + (h6 * r) / (6 * S9)) fun h5 =>
    letNat (S9 + (h5 * r) / (5 * S9)) fun h4 =>
    letNat (S9 + (h4 * r) / (4 * S9)) fun h3 =>
    letNat (S9 + (h3 * r) / (3 * S9)) fun h2 =>
    letNat (S9 + (h2 * r) / (2 * S9)) fun h1 =>
    letNat (S9 + (h1 * r) / S9) fun tSum =>
    letNat ((S9 * S9 + tSum - 1) / tSum) fun erHi =>
    (erHi * expNegIntHi9 m + S9 - 1) / S9

lemma exp_neg_one_le_d12 : Real.exp (-1 : ℝ) ≤ (367879441172 : ℝ) / 1000000000000 := by
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 16
  have hfac : ∀ k < 16, (Nat.factorial k : ℝ) = ((Nat.factorial k : ℕ) : ℝ) := fun _ _ => rfl
  have hf :
      (Nat.factorial 0 : ℝ) = 1 ∧ (Nat.factorial 1 : ℝ) = 1 ∧ (Nat.factorial 2 : ℝ) = 2 ∧
      (Nat.factorial 3 : ℝ) = 6 ∧ (Nat.factorial 4 : ℝ) = 24 ∧ (Nat.factorial 5 : ℝ) = 120 ∧
      (Nat.factorial 6 : ℝ) = 720 ∧ (Nat.factorial 7 : ℝ) = 5040 ∧ (Nat.factorial 8 : ℝ) = 40320 ∧
      (Nat.factorial 9 : ℝ) = 362880 ∧ (Nat.factorial 10 : ℝ) = 3628800 ∧ (Nat.factorial 11 : ℝ) = 39916800 ∧
      (Nat.factorial 12 : ℝ) = 479001600 ∧ (Nat.factorial 13 : ℝ) = 6227020800 ∧
      (Nat.factorial 14 : ℝ) = 87178291200 ∧ (Nat.factorial 15 : ℝ) = 1307674368000 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact_mod_cast (by decide +kernel : Nat.factorial _ = _)
  have hval : (∑ k ∈ Finset.range 16, (1 : ℝ) ^ k / (Nat.factorial k : ℝ)) = 888656868019 / 326918592000 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, one_pow,
      hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1,
      hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.1,
      hf.2.2.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    norm_num
  rw [hval] at hsum
  rw [Real.exp_neg]
  have hpos : (0 : ℝ) < 888656868019 / 326918592000 := by norm_num
  have hinv := inv_anti₀ hpos hsum
  refine le_trans hinv ?_
  norm_num

def expNegIntHi12 : ℕ → ℕ
  | 0 => 1000000000000 | 1 => 367879441172 | 2 => 135335283238 | 3 => 49787068369
  | 4 => 18315638890 | 5 => 6737947000 | 6 => 2478752178 | 7 => 911881967
  | 8 => 335462629 | 9 => 123409805 | 10 => 45399931 | 11 => 16701702
  | 12 => 6144213 | 13 => 2260330 | 14 => 831529 | 15 => 305903
  | 16 => 112536 | 17 => 41400 | 18 => 15231 | 19 => 5604
  | 20 => 2062 | 21 => 759 | 22 => 280 | _ => 104

lemma expNegIntHi12_step_nat :
    ∀ m < 23, expNegIntHi12 m * 367879441172 ≤ expNegIntHi12 (m + 1) * 1000000000000 := by
  decide +kernel

lemma expNegIntHi12_le_hi9 :
    ∀ m < 24, expNegIntHi12 m ≤ expNegIntHi9 m * 1000 := by
  decide +kernel

lemma exp_neg_nat_le_expNegIntHi9 (m : ℕ) :
    Real.exp (-(m : ℝ)) ≤ (expNegIntHi9 m : ℝ) / S9 := by
  have hS9 : (0 : ℝ) < (S9 : ℝ) := by unfold S9; norm_num
  have hlt24 : ∀ k : ℕ, k ≤ 23 → Real.exp (-(k : ℝ)) ≤ (expNegIntHi12 k : ℝ) / 1000000000000 := by
    intro k
    induction k with
    | zero => intro _; unfold expNegIntHi12; norm_num
    | succ j ih =>
      intro hj
      have hj23 : j < 23 := by omega
      have h1 := ih (by omega)
      have hsplit : (-((j + 1 : ℕ) : ℝ)) = -(j : ℝ) + (-1 : ℝ) := by push_cast; ring
      rw [hsplit, Real.exp_add]
      have hmul := mul_le_mul h1 exp_neg_one_le_d12 (le_of_lt (Real.exp_pos _)) (by positivity)
      refine le_trans hmul ?_
      have hstep : (expNegIntHi12 j : ℝ) * 367879441172 ≤ (expNegIntHi12 (j + 1) : ℝ) * 1000000000000 := by
        exact_mod_cast expNegIntHi12_step_nat j hj23
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
  have hto9 : ∀ k : ℕ, k ≤ 23 → Real.exp (-(k : ℝ)) ≤ (expNegIntHi9 k : ℝ) / S9 := fun k hk => by
    refine le_trans (hlt24 k hk) ?_
    have hle : (expNegIntHi12 k : ℝ) ≤ (expNegIntHi9 k : ℝ) * 1000 := by
      exact_mod_cast expNegIntHi12_le_hi9 k (by omega)
    rw [div_le_div_iff₀ (by norm_num) hS9]
    have hS9v : (S9 : ℝ) = 1000000000 := by unfold S9; norm_num
    rw [hS9v]; linarith
  by_cases hm : m ≤ 23
  · exact hto9 m hm
  · have h23 := hto9 23 (le_refl _)
    have hm23 : (23 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 23 ≤ m by omega)
    have hle : Real.exp (-(m : ℝ)) ≤ Real.exp (-(23 : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have htbl : expNegIntHi9 m = expNegIntHi9 23 := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 24 ≤ m by omega)
      rfl
    rw [htbl]; exact le_trans hle h23

/-- Soundness of unboxed 64-bit `expNegHi9`:
for any `q : ℝ` and `q9 : ℕ` with `(q9 : ℝ) / S9 ≤ q`, `exp(-q) ≤ (expNegHi9 q9 : ℝ) / S9`. -/
theorem exp_neg_le_expNegHi9 {q : ℝ} {q9 : ℕ}
    (hq : (q9 : ℝ) / S9 ≤ q) :
    Real.exp (-q) ≤ (expNegHi9 q9 : ℝ) / S9 := by
  have hmono : Real.exp (-q) ≤ Real.exp (-((q9 : ℝ) / S9)) := Real.exp_le_exp.mpr (by linarith)
  refine le_trans hmono ?_
  unfold expNegHi9
  simp only [letNat_eq]
  set m := q9 / S9
  have hSpos : (0 : ℝ) < (S9 : ℝ) := by unfold S9; norm_num
  have hS0 : 0 < S9 := by unfold S9; norm_num
  by_cases hm : m ≥ 24
  · simp only [hm, ↓reduceIte]
    have hmR : (24 : ℝ) ≤ (q9 : ℝ) / S9 := by
      have h1 : (24 : ℕ) * S9 ≤ q9 := le_trans (Nat.mul_le_mul_right _ hm) (Nat.div_mul_le_self q9 S9)
      have h1R : (24 : ℝ) * S9 ≤ (q9 : ℝ) := by exact_mod_cast h1
      rw [le_div_iff₀ hSpos]; linarith
    have h1 := Real.exp_le_exp.mpr (show -((q9 : ℝ) / S9) ≤ -(24 : ℝ) by linarith)
    exact le_trans h1 (by simpa [expNegIntHi9] using exp_neg_nat_le_expNegIntHi9 24)
  · simp only [hm, ↓reduceIte]
    set r := q9 % S9
    set rR : ℝ := (r : ℝ) / S9
    have hr0 : 0 ≤ rR := by unfold rR; positivity
    set h9 := S9 + (S9 * r) / (10 * S9)
    set h8 := S9 + (h9 * r) / (9 * S9)
    set h7 := S9 + (h8 * r) / (8 * S9)
    set h6 := S9 + (h7 * r) / (7 * S9)
    set h5 := S9 + (h6 * r) / (6 * S9)
    set h4 := S9 + (h5 * r) / (5 * S9)
    set h3 := S9 + (h4 * r) / (4 * S9)
    set h2 := S9 + (h3 * r) / (3 * S9)
    set h1 := S9 + (h2 * r) / (2 * S9)
    set tSum := S9 + (h1 * r) / S9
    set erHi := (S9 * S9 + tSum - 1) / tSum
    have hstep : ∀ (a k : ℕ) (v : ℝ), 0 < k → (a : ℝ) / S9 ≤ v →
        ((S9 + (a * r) / (k * S9) : ℕ) : ℝ) / S9 ≤ 1 + v * rR / (k : ℝ) := by
      intro a k v hk ha
      have h1 := nat_div_le_real_div (a * r) (k * S9) (by positivity)
      have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      rw [Nat.cast_add, add_div, div_self (ne_of_gt hSpos)]
      have hterm : (((a * r) / (k * S9) : ℕ) : ℝ) / S9 ≤ v * rR / (k : ℝ) :=
        calc (((a * r) / (k * S9) : ℕ) : ℝ) / S9
            ≤ ((a * r : ℕ) : ℝ) / ((k * S9 : ℕ) : ℝ) / S9 := div_le_div_of_nonneg_right h1 (le_of_lt hSpos)
          _ = ((a : ℝ) / S9) * rR / (k : ℝ) := by unfold rR; push_cast; ring
          _ ≤ v * rR / (k : ℝ) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha hr0) (le_of_lt hkR)
      linarith only [hterm]
    have htSum_le : (tSum : ℝ) / S9 ≤ Real.exp rR := by
      have hh9 : (h9 : ℝ) / S9 ≤ 1 + rR / 10 := by
        have := hstep S9 10 1 (by norm_num) (by rw [div_self (ne_of_gt hSpos)])
        simpa [h9] using this
      have hh8 := hstep h9 9 _ (by norm_num) hh9
      have hh7 := hstep h8 8 _ (by norm_num) hh8
      have hh6 := hstep h7 7 _ (by norm_num) hh7
      have hh5 := hstep h6 6 _ (by norm_num) hh6
      have hh4 := hstep h5 5 _ (by norm_num) hh5
      have hh3 := hstep h4 4 _ (by norm_num) hh4
      have hh2 := hstep h3 3 _ (by norm_num) hh3
      have hh1 := hstep h2 2 _ (by norm_num) hh2
      have hh0 : (tSum : ℝ) / S9 ≤ 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + rR / 10) * rR / 9) * rR / 8) * rR / 7) * rR / 6) * rR / 5) * rR / 4) * rR / 3) * rR / 2) * rR / 1 := by
        have := hstep h1 1 _ (by norm_num) hh1
        simpa [tSum] using this
      have hrange : (∑ j ∈ Finset.range 11, rR ^ j / (Nat.factorial j : ℝ)) =
          1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + rR / 10) * rR / 9) * rR / 8) * rR / 7) * rR / 6) * rR / 5) * rR / 4) * rR / 3) * rR / 2) * rR / 1 := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
        have hf : (Nat.factorial 0 : ℝ) = 1 ∧ (Nat.factorial 1 : ℝ) = 1 ∧ (Nat.factorial 2 : ℝ) = 2 ∧
            (Nat.factorial 3 : ℝ) = 6 ∧ (Nat.factorial 4 : ℝ) = 24 ∧ (Nat.factorial 5 : ℝ) = 120 ∧
            (Nat.factorial 6 : ℝ) = 720 ∧ (Nat.factorial 7 : ℝ) = 5040 ∧ (Nat.factorial 8 : ℝ) = 40320 ∧
            (Nat.factorial 9 : ℝ) = 362880 ∧ (Nat.factorial 10 : ℝ) = 3628800 := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            exact_mod_cast (by decide +kernel : Nat.factorial _ = _)
        rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1,
          hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1,
          hf.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2]
        ring
      rw [← hrange] at hh0
      exact le_trans hh0 (Real.sum_le_exp_of_nonneg hr0 11)
    have htSum_pos : 0 < tSum := by unfold tSum; positivity
    have her : Real.exp (-rR) ≤ (erHi : ℝ) / S9 := by
      have htPosR : (0 : ℝ) < (tSum : ℝ) := by exact_mod_cast htSum_pos
      have hinv : Real.exp (-rR) ≤ ((tSum : ℝ) / S9)⁻¹ := by
        rw [Real.exp_neg]; exact inv_anti₀ (div_pos htPosR hSpos) htSum_le
      have hceil := nat_ceil_div_sound (S9 * S9) tSum htSum_pos
      have hinv2 : ((tSum : ℝ) / S9)⁻¹ ≤ (erHi : ℝ) / S9 := by
        rw [inv_div, div_le_div_iff₀ htPosR hSpos]
        have hmul := (div_le_iff₀ htPosR).mp hceil
        push_cast at hmul; linarith only [hmul]
      exact le_trans hinv hinv2
    have hq_split : -((q9 : ℝ) / S9) = -(m : ℝ) + (-rR) := by
      have hdm : q9 = m * S9 + r := by unfold m r; have := Nat.div_add_mod q9 S9; linarith
      have hdmR : (q9 : ℝ) = (m : ℝ) * S9 + (r : ℝ) := by exact_mod_cast hdm
      unfold rR; rw [hdmR]; field_simp; ring
    rw [hq_split, Real.exp_add]
    have hmul := mul_le_mul (exp_neg_nat_le_expNegIntHi9 m) her (le_of_lt (Real.exp_pos _)) (by positivity)
    have hceil2 := nat_ceil_div_sound (erHi * expNegIntHi9 m) S9 hS0
    have hfin : ((expNegIntHi9 m : ℝ) / S9) * ((erHi : ℝ) / S9) ≤
        (((erHi * expNegIntHi9 m + S9 - 1) / S9 : ℕ) : ℝ) / S9 := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hSpos]
      have h2 := (div_le_iff₀ hSpos).mp hceil2
      push_cast at h2; nlinarith only [h2, hSpos]
    exact le_trans hmul hfin

/-! ### 2. Alternating Taylor Bounds on `sin(x)` (`x ≥ 0`) and Pure-`Nat` `sinLo9` / `sinHi9` -/

noncomputable def cosPoly : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k + 1, x => cosPoly k x + (-1 : ℝ) ^ (k + 1) * x ^ (2 * k + 2) / (Nat.factorial (2 * k + 2) : ℝ)

noncomputable def sinPoly : ℕ → ℝ → ℝ
  | 0, x => x
  | k + 1, x => sinPoly k x + (-1 : ℝ) ^ (k + 1) * x ^ (2 * k + 3) / (Nat.factorial (2 * k + 3) : ℝ)

lemma cosPoly_zero (k : ℕ) : cosPoly k 0 = 1 := by
  induction k with
  | zero => rfl
  | succ j ih => simp [cosPoly, ih, zero_pow (by omega : 2 * j + 2 ≠ 0)]

lemma sinPoly_zero (k : ℕ) : sinPoly k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ j ih => simp [sinPoly, ih, zero_pow (by omega : 2 * j + 3 ≠ 0)]

lemma hasDerivAt_sinPoly (k : ℕ) (x : ℝ) : HasDerivAt (sinPoly k) (cosPoly k x) x := by
  induction k with
  | zero => simpa [sinPoly, cosPoly] using hasDerivAt_id' x
  | succ j ih =>
    have ht : HasDerivAt (fun x : ℝ => (-1 : ℝ) ^ (j + 1) * x ^ (2 * j + 3) / (Nat.factorial (2 * j + 3) : ℝ))
        ((-1 : ℝ) ^ (j + 1) * x ^ (2 * j + 2) / (Nat.factorial (2 * j + 2) : ℝ)) x := by
      have h1 := (((hasDerivAt_id' x).fun_pow (2 * j + 3)).const_mul ((-1 : ℝ) ^ (j + 1))).div_const (Nat.factorial (2 * j + 3) : ℝ)
      have hfac : (Nat.factorial (2 * j + 3) : ℝ) = ((2 * j + 3 : ℕ) : ℝ) * (Nat.factorial (2 * j + 2) : ℝ) := by
        exact_mod_cast Nat.factorial_succ (2 * j + 2)
      have hne1 : ((2 * j + 3 : ℕ) : ℝ) ≠ 0 := by positivity
      have hne2 : (Nat.factorial (2 * j + 2) : ℝ) ≠ 0 := by positivity
      have hsub : 2 * j + 3 - 1 = 2 * j + 2 := by omega
      have hder : (-1 : ℝ) ^ (j + 1) * (((2 * j + 3 : ℕ) : ℝ) * x ^ (2 * j + 3 - 1) * 1) / (Nat.factorial (2 * j + 3) : ℝ) =
          (-1 : ℝ) ^ (j + 1) * x ^ (2 * j + 2) / (Nat.factorial (2 * j + 2) : ℝ) := by
        rw [hsub, hfac, mul_one]; field_simp
      rw [hder] at h1; exact h1
    exact ih.fun_add ht

lemma hasDerivAt_cosPoly_succ (k : ℕ) (x : ℝ) : HasDerivAt (cosPoly (k + 1)) (-(sinPoly k x)) x := by
  induction k with
  | zero =>
    have h1 := (hasDerivAt_const x (1 : ℝ)).fun_add
      ((((hasDerivAt_id' x).fun_pow 2).const_mul ((-1 : ℝ) ^ 1)).div_const (Nat.factorial 2 : ℝ))
    have hder : 0 + (-1 : ℝ) ^ 1 * (((2 : ℕ) : ℝ) * x ^ (2 - 1) * 1) / (Nat.factorial 2 : ℝ) = -x := by
      have hf : (Nat.factorial 2 : ℝ) = 2 := by exact_mod_cast (by decide +kernel : Nat.factorial 2 = 2)
      rw [hf]; norm_num; ring
    rw [hder] at h1; exact h1
  | succ j ih =>
    have ht : HasDerivAt (fun x : ℝ => (-1 : ℝ) ^ (j + 2) * x ^ (2 * j + 4) / (Nat.factorial (2 * j + 4) : ℝ))
        (-((-1 : ℝ) ^ (j + 1) * x ^ (2 * j + 3) / (Nat.factorial (2 * j + 3) : ℝ))) x := by
      have h1 := (((hasDerivAt_id' x).fun_pow (2 * j + 4)).const_mul ((-1 : ℝ) ^ (j + 2))).div_const (Nat.factorial (2 * j + 4) : ℝ)
      have hfac : (Nat.factorial (2 * j + 4) : ℝ) = ((2 * j + 4 : ℕ) : ℝ) * (Nat.factorial (2 * j + 3) : ℝ) := by
        exact_mod_cast Nat.factorial_succ (2 * j + 3)
      have hne1 : ((2 * j + 4 : ℕ) : ℝ) ≠ 0 := by positivity
      have hne2 : (Nat.factorial (2 * j + 3) : ℝ) ≠ 0 := by positivity
      have hsub : 2 * j + 4 - 1 = 2 * j + 3 := by omega
      have hpow : (-1 : ℝ) ^ (j + 2) = -((-1 : ℝ) ^ (j + 1)) := by rw [pow_succ]; ring
      have hder : (-1 : ℝ) ^ (j + 2) * (((2 * j + 4 : ℕ) : ℝ) * x ^ (2 * j + 4 - 1) * 1) / (Nat.factorial (2 * j + 4) : ℝ) =
          -((-1 : ℝ) ^ (j + 1) * x ^ (2 * j + 3) / (Nat.factorial (2 * j + 3) : ℝ)) := by
        rw [hsub, hfac, hpow, mul_one]; field_simp
      rw [hder] at h1; exact h1
    have hsum := ih.fun_add ht
    have hrew : -(sinPoly j x) + -((-1 : ℝ) ^ (j + 1) * x ^ (2 * j + 3) / (Nat.factorial (2 * j + 3) : ℝ)) =
        -(sinPoly (j + 1) x) := by
      change -(sinPoly j x) + -((-1 : ℝ) ^ (j + 1) * x ^ (2 * j + 3) / (Nat.factorial (2 * j + 3) : ℝ)) =
        -(sinPoly j x + (-1 : ℝ) ^ (j + 1) * x ^ (2 * j + 3) / (Nat.factorial (2 * j + 3) : ℝ))
      ring
    rw [hrew] at hsum; exact hsum

lemma sinPoly_alternating (k : ℕ) :
    (∀ x ≥ 0, (0 : ℝ) ≤ (-1 : ℝ) ^ k * (cosPoly k x - Real.cos x)) ∧
    (∀ x ≥ 0, (0 : ℝ) ≤ (-1 : ℝ) ^ k * (sinPoly k x - Real.sin x)) := by
  have step : ∀ (f g : ℝ → ℝ), f 0 = 0 →
      (∀ t, HasDerivAt f (g t) t) → (∀ t ≥ 0, 0 ≤ g t) → ∀ t ≥ 0, 0 ≤ f t := by
    intro f g hf0 hderiv hg t ht
    have hmono : MonotoneOn f (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun y _ => (hderiv y).continuousAt.continuousWithinAt)
        (fun y _ => (hderiv y).differentiableAt.differentiableWithinAt)
        (fun y hy => by rw [(hderiv y).deriv]; exact hg y (le_of_lt (by rwa [interior_Ici] at hy)))
    linarith [hmono (by simp : (0 : ℝ) ∈ Ici 0) ht ht]
  induction k with
  | zero =>
    have hc : ∀ x ≥ 0, (0 : ℝ) ≤ (-1 : ℝ) ^ 0 * (cosPoly 0 x - Real.cos x) := fun x _ => by
      simp [cosPoly]; linarith [Real.cos_le_one x]
    have hs : ∀ x ≥ 0, (0 : ℝ) ≤ (-1 : ℝ) ^ 0 * (sinPoly 0 x - Real.sin x) :=
      step (fun x => (-1 : ℝ) ^ 0 * (sinPoly 0 x - Real.sin x))
        (fun x => (-1 : ℝ) ^ 0 * (cosPoly 0 x - Real.cos x))
        (by simp [sinPoly])
        (fun x => ((hasDerivAt_sinPoly 0 x).fun_sub (Real.hasDerivAt_sin x)).const_mul _) hc
    exact ⟨hc, hs⟩
  | succ j ih =>
    have hc : ∀ x ≥ 0, (0 : ℝ) ≤ (-1 : ℝ) ^ (j + 1) * (cosPoly (j + 1) x - Real.cos x) :=
      step (fun x => (-1 : ℝ) ^ (j + 1) * (cosPoly (j + 1) x - Real.cos x))
        (fun x => (-1 : ℝ) ^ j * (sinPoly j x - Real.sin x))
        (by simp [cosPoly_zero])
        (fun x => by
          have hd := ((hasDerivAt_cosPoly_succ j x).fun_sub (Real.hasDerivAt_cos x)).const_mul ((-1 : ℝ) ^ (j + 1))
          have heq : (-1 : ℝ) ^ (j + 1) * (-sinPoly j x - -Real.sin x) = (-1 : ℝ) ^ j * (sinPoly j x - Real.sin x) := by
            rw [pow_succ]; ring
          rw [heq] at hd; exact hd) ih.2
    have hs : ∀ x ≥ 0, (0 : ℝ) ≤ (-1 : ℝ) ^ (j + 1) * (sinPoly (j + 1) x - Real.sin x) :=
      step (fun x => (-1 : ℝ) ^ (j + 1) * (sinPoly (j + 1) x - Real.sin x))
        (fun x => (-1 : ℝ) ^ (j + 1) * (cosPoly (j + 1) x - Real.cos x))
        (by simp [sinPoly_zero])
        (fun x => ((hasDerivAt_sinPoly (j + 1) x).fun_sub (Real.hasDerivAt_sin x)).const_mul _) hc
    exact ⟨hc, hs⟩

lemma sin_taylor15_bounds {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 -
      x ^ 11 / 39916800 + x ^ 13 / 6227020800 - x ^ 15 / 1307674368000 ≤ Real.sin x ∧
    Real.sin x ≤
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 -
      x ^ 11 / 39916800 + x ^ 13 / 6227020800 := by
  have h7 := (sinPoly_alternating 7).2 x hx
  have h6 := (sinPoly_alternating 6).2 x hx
  have heq6 : sinPoly 6 x = x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 -
      x ^ 11 / 39916800 + x ^ 13 / 6227020800 := by
    simp only [sinPoly]
    have hf : (Nat.factorial 3 : ℝ) = 6 ∧ (Nat.factorial 5 : ℝ) = 120 ∧ (Nat.factorial 7 : ℝ) = 5040 ∧
        (Nat.factorial 9 : ℝ) = 362880 ∧ (Nat.factorial 11 : ℝ) = 39916800 ∧
        (Nat.factorial 13 : ℝ) = 6227020800 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact_mod_cast (by decide +kernel : Nat.factorial _ = _)
    rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2]; ring
  have heq7 : sinPoly 7 x = sinPoly 6 x - x ^ 15 / 1307674368000 := by
    change sinPoly 6 x + (-1 : ℝ) ^ 7 * x ^ 15 / (Nat.factorial 15 : ℝ) = _
    have hf15 : (Nat.factorial 15 : ℝ) = 1307674368000 := by
      exact_mod_cast (by decide +kernel : Nat.factorial 15 = 1307674368000)
    rw [hf15]; ring
  rw [heq7, heq6] at h7
  rw [heq6] at h6
  have hm7 : (-1 : ℝ) ^ 7 = -1 := by norm_num
  have hm6 : (-1 : ℝ) ^ 6 = 1 := by norm_num
  rw [hm7] at h7; rw [hm6] at h6
  exact ⟨by linarith only [h7], by linarith only [h6]⟩

/-- Pure linear Horner `sinTaylorLo9` / `sinTaylorHi9` with strict `letNat` binders. -/
def sinTaylorLo9 (x9 : ℕ) : ℕ :=
  letNat ((x9 * x9) / S9) fun xsq_lo =>
  letNat ((x9 * x9 + S9 - 1) / S9) fun xsq_hi =>
  letNat (S9 - (xsq_hi + 209) / 210) fun u13 =>
  letNat (S9 - (xsq_lo * u13) / (156 * S9)) fun u11 =>
  letNat (S9 - (xsq_hi * u11 + 110 * S9 - 1) / (110 * S9)) fun u9 =>
  letNat (S9 - (xsq_lo * u9) / (72 * S9)) fun u7 =>
  letNat (S9 - (xsq_hi * u7 + 42 * S9 - 1) / (42 * S9)) fun u5 =>
  letNat (S9 - (xsq_lo * u5) / (20 * S9)) fun u3 =>
  letNat (S9 - (xsq_hi * u3 + 6 * S9 - 1) / (6 * S9)) fun u1 =>
  (x9 * u1) / S9

def sinTaylorHi9 (x9 : ℕ) : ℕ :=
  letNat ((x9 * x9) / S9) fun xsq_lo =>
  letNat ((x9 * x9 + S9 - 1) / S9) fun xsq_hi =>
  letNat (S9 - (xsq_hi + 155) / 156) fun v11 =>
  letNat (S9 - (xsq_lo * v11) / (110 * S9)) fun v9 =>
  letNat (S9 - (xsq_hi * v9 + 72 * S9 - 1) / (72 * S9)) fun v7 =>
  letNat (S9 - (xsq_lo * v7) / (42 * S9)) fun v5 =>
  letNat (S9 - (xsq_hi * v5 + 20 * S9 - 1) / (20 * S9)) fun v3 =>
  letNat (S9 - (xsq_lo * v3) / (6 * S9)) fun v1 =>
  min S9 ((x9 * v1 + S9 - 1) / S9)

lemma sinTaylor_lo_sound {x9 : ℕ} (hx2 : (x9 : ℝ) / S9 ≤ 2) :
    (sinTaylorLo9 x9 : ℝ) / S9 ≤ Real.sin ((x9 : ℝ) / S9) := by
  set x : ℝ := (x9 : ℝ) / S9
  have hx0 : 0 ≤ x := by unfold x; positivity
  have hSpos : (0 : ℝ) < (S9 : ℝ) := by unfold S9; norm_num
  have hS0 : 0 < S9 := by unfold S9; norm_num
  set xsq_lo := (x9 * x9) / S9
  set xsq_hi := (x9 * x9 + S9 - 1) / S9
  have hxsq_lo : (xsq_lo : ℝ) / S9 ≤ x ^ 2 := by
    have h1 := nat_div_le_real_div (x9 * x9) S9 hS0
    unfold xsq_lo x
    calc (((x9 * x9) / S9 : ℕ) : ℝ) / S9
        ≤ ((x9 * x9 : ℕ) : ℝ) / S9 / S9 := div_le_div_of_nonneg_right h1 (le_of_lt hSpos)
      _ = ((x9 : ℝ) / S9) ^ 2 := by push_cast; ring
  have hxsq_hi : x ^ 2 ≤ (xsq_hi : ℝ) / S9 := by
    have h1 := nat_ceil_div_sound (x9 * x9) S9 hS0
    unfold xsq_hi x
    calc ((x9 : ℝ) / S9) ^ 2
        = ((x9 * x9 : ℕ) : ℝ) / S9 / S9 := by push_cast; ring
      _ ≤ (((x9 * x9 + S9 - 1) / S9 : ℕ) : ℝ) / S9 := div_le_div_of_nonneg_right h1 (le_of_lt hSpos)
  have hxsq_le4 : xsq_hi ≤ 4 * S9 + 1 := by
    have hx9_le : x9 ≤ 2 * S9 := by
      have := (div_le_iff₀ hSpos).mp hx2; exact_mod_cast (show (x9 : ℝ) ≤ 2 * (S9 : ℝ) by linarith only [this])
    have hmul : x9 * x9 ≤ (2 * S9) * (2 * S9) := Nat.mul_le_mul hx9_le hx9_le
    unfold xsq_hi
    rw [Nat.div_le_iff_le_mul_add_pred hS0]
    have hS9_v : S9 = 1000000000 := rfl
    rw [hS9_v] at hmul ⊢
    omega
  have hLo : ∀ (u c : ℕ) (cR v : ℝ), (c : ℝ) = cR → 6 ≤ c → u ≤ S9 → 0 ≤ v → v ≤ (u : ℝ) / S9 →
      (((S9 - (xsq_hi * u + c * S9 - 1) / (c * S9) : ℕ) : ℝ) / S9) ≤ 1 - x ^ 2 * v / cR := by
    intro u c cR v hcR_eq hc hu hv huv
    subst hcR_eq
    have hle : (xsq_hi * u + c * S9 - 1) / (c * S9) ≤ S9 := by
      rw [Nat.div_le_iff_le_mul_add_pred (by positivity)]
      have h1 : xsq_hi * u ≤ (4 * S9 + 1) * S9 := Nat.mul_le_mul hxsq_le4 hu
      have h2 : (4 * S9 + 1) * S9 ≤ 5 * (S9 * S9) := by unfold S9; norm_num
      have h3 : 5 * (S9 * S9) ≤ c * (S9 * S9) := Nat.mul_le_mul_right (S9 * S9) (by omega)
      have h4 : c * (S9 * S9) = (c * S9) * S9 := by ring
      have h5 : xsq_hi * u ≤ (c * S9) * S9 := h4 ▸ le_trans h1 (le_trans h2 h3)
      rw [Nat.add_sub_assoc (Nat.mul_pos (by omega) hS0)]
      exact Nat.add_le_add_right h5 (c * S9 - 1)
    have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
    have hceil := nat_ceil_div_sound (xsq_hi * u) (c * S9) (by positivity)
    have hterm : x ^ 2 * v / (c : ℝ) ≤ (((xsq_hi * u + c * S9 - 1) / (c * S9) : ℕ) : ℝ) / S9 := by
      calc x ^ 2 * v / (c : ℝ)
          ≤ ((xsq_hi : ℝ) / S9) * ((u : ℝ) / S9) / (c : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul hxsq_hi huv hv (by positivity)) (le_of_lt hcR)
        _ = ((xsq_hi * u : ℕ) : ℝ) / ((c * S9 : ℕ) : ℝ) / S9 := by push_cast; ring
        _ ≤ (((xsq_hi * u + c * S9 - 1) / (c * S9) : ℕ) : ℝ) / S9 := div_le_div_of_nonneg_right hceil (le_of_lt hSpos)
    rw [Nat.cast_sub hle, sub_div, div_self (ne_of_gt hSpos)]; linarith only [hterm]
  have hHi : ∀ (u c : ℕ) (cR v : ℝ), (c : ℝ) = cR → 0 < c → (u : ℝ) / S9 ≤ v →
      1 - x ^ 2 * v / cR ≤ (((S9 - (xsq_lo * u) / (c * S9) : ℕ) : ℝ) / S9) := by
    intro u c cR v hcR_eq hc huv
    subst hcR_eq
    have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    have hdiv := nat_div_le_real_div (xsq_lo * u) (c * S9) (by positivity)
    have hterm : (((xsq_lo * u) / (c * S9) : ℕ) : ℝ) / S9 ≤ x ^ 2 * v / (c : ℝ) := by
      calc (((xsq_lo * u) / (c * S9) : ℕ) : ℝ) / S9
          ≤ ((xsq_lo * u : ℕ) : ℝ) / ((c * S9 : ℕ) : ℝ) / S9 := div_le_div_of_nonneg_right hdiv (le_of_lt hSpos)
        _ = ((xsq_lo : ℝ) / S9) * ((u : ℝ) / S9) / (c : ℝ) := by push_cast; ring
        _ ≤ x ^ 2 * v / (c : ℝ) := div_le_div_of_nonneg_right
            (mul_le_mul hxsq_lo huv (by positivity) (sq_nonneg x)) (le_of_lt hcR)
    by_cases hle : (xsq_lo * u) / (c * S9) ≤ S9
    · rw [Nat.cast_sub hle, sub_div, div_self (ne_of_gt hSpos)]; linarith only [hterm]
    · have hgt : (1 : ℝ) ≤ (((xsq_lo * u) / (c * S9) : ℕ) : ℝ) / S9 := by
        rw [one_le_div hSpos]; exact_mod_cast (le_of_lt (lt_of_not_ge hle))
      rw [Nat.sub_eq_zero_of_le (le_of_not_ge hle)]; simp only [Nat.cast_zero, zero_div]; linarith only [hterm, hgt]
  have hx4 : x ^ 2 ≤ 4 := by nlinarith only [hx0, hx2]
  have hunit : ∀ (c v : ℝ), 6 ≤ c → 0 ≤ v → v ≤ 1 → 0 ≤ 1 - x ^ 2 * v / c ∧ 1 - x ^ 2 * v / c ≤ 1 := by
    intro c v hc hv0 hv1
    have hxv0 : 0 ≤ x ^ 2 * v := mul_nonneg (sq_nonneg x) hv0
    have hxv4 : x ^ 2 * v ≤ 4 := by nlinarith only [hx4, hv0, hv1, sq_nonneg x]
    have hc0 : 0 < c := by linarith only [hc]
    exact ⟨by rw [sub_nonneg, div_le_one hc0]; linarith only [hc, hxv4],
      by rw [sub_le_self_iff]; exact div_nonneg hxv0 (le_of_lt hc0)⟩
  set u13 := S9 - (xsq_hi + 209) / 210
  set u11 := S9 - (xsq_lo * u13) / (156 * S9)
  set u9 := S9 - (xsq_hi * u11 + 110 * S9 - 1) / (110 * S9)
  set u7 := S9 - (xsq_lo * u9) / (72 * S9)
  set u5 := S9 - (xsq_hi * u7 + 42 * S9 - 1) / (42 * S9)
  set u3 := S9 - (xsq_lo * u5) / (20 * S9)
  set u1 := S9 - (xsq_hi * u3 + 6 * S9 - 1) / (6 * S9)
  set w13 : ℝ := 1 - x ^ 2 * 1 / 210
  have hw13 := hunit 210 1 (by norm_num) (by norm_num) (le_refl 1)
  set w11 : ℝ := 1 - x ^ 2 * w13 / 156
  have hw11 := hunit 156 w13 (by norm_num) hw13.1 hw13.2
  set w9 : ℝ := 1 - x ^ 2 * w11 / 110
  have hw9 := hunit 110 w11 (by norm_num) hw11.1 hw11.2
  set w7 : ℝ := 1 - x ^ 2 * w9 / 72
  have hw7 := hunit 72 w9 (by norm_num) hw9.1 hw9.2
  set w5 : ℝ := 1 - x ^ 2 * w7 / 42
  have hw5 := hunit 42 w7 (by norm_num) hw7.1 hw7.2
  set w3 : ℝ := 1 - x ^ 2 * w5 / 20
  have hw3 := hunit 20 w5 (by norm_num) hw5.1 hw5.2
  have hu13 : (u13 : ℝ) / S9 ≤ w13 := by
    have hle : (xsq_hi + 209) / 210 ≤ S9 := by
      rw [Nat.div_le_iff_le_mul_add_pred (by norm_num)]
      exact Nat.le_trans (Nat.add_le_add_right hxsq_le4 209) (by unfold S9; norm_num)
    have hceil : (xsq_hi : ℝ) / 210 ≤ (((xsq_hi + 209) / 210 : ℕ) : ℝ) := by
      have h := nat_ceil_div_sound xsq_hi 210 (by norm_num)
      rw [show xsq_hi + 210 - 1 = xsq_hi + 209 from Nat.add_sub_assoc (by norm_num) xsq_hi] at h
      simpa only [Nat.cast_ofNat] using h
    have ht : x ^ 2 / 210 ≤ (((xsq_hi + 209) / 210 : ℕ) : ℝ) / S9 := by
      calc x ^ 2 / 210 ≤ ((xsq_hi : ℝ) / S9) / 210 := div_le_div_of_nonneg_right hxsq_hi (by norm_num)
        _ = ((xsq_hi : ℝ) / 210) / S9 := by ring
        _ ≤ (((xsq_hi + 209) / 210 : ℕ) : ℝ) / S9 := div_le_div_of_nonneg_right hceil (le_of_lt hSpos)
    unfold u13 w13; rw [Nat.cast_sub hle, sub_div, div_self (ne_of_gt hSpos)]; linarith only [ht]
  have hu11 : w11 ≤ (u11 : ℝ) / S9 := hHi u13 156 156 w13 (by norm_num) (by norm_num) hu13
  have hu9 : (u9 : ℝ) / S9 ≤ w9 := hLo u11 110 110 w11 (by norm_num) (by norm_num) (Nat.sub_le _ _) hw11.1 hu11
  have hu7 : w7 ≤ (u7 : ℝ) / S9 := hHi u9 72 72 w9 (by norm_num) (by norm_num) hu9
  have hu5 : (u5 : ℝ) / S9 ≤ w5 := hLo u7 42 42 w7 (by norm_num) (by norm_num) (Nat.sub_le _ _) hw7.1 hu7
  have hu3 : w3 ≤ (u3 : ℝ) / S9 := hHi u5 20 20 w5 (by norm_num) (by norm_num) hu5
  have hu1 : (u1 : ℝ) / S9 ≤ 1 - x ^ 2 * w3 / 6 := hLo u3 6 6 w3 (by norm_num) (by norm_num) (Nat.sub_le _ _) hw3.1 hu3
  have hdiv := nat_div_le_real_div (x9 * u1) S9 hS0
  have hhorner : x * (1 - x ^ 2 * w3 / 6) =
      x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 -
      x ^ 11 / 39916800 + x ^ 13 / 6227020800 - x ^ 15 / 1307674368000 := by
    have e13 : w13 = 1 - x ^ 2 / 210 := by unfold w13; ring
    have e11 : w11 = 1 - x ^ 2 / 156 + x ^ 4 / 32760 := by unfold w11; rw [e13]; ring
    have e9 : w9 = 1 - x ^ 2 / 110 + x ^ 4 / 17160 - x ^ 6 / 3603600 := by unfold w9; rw [e11]; ring
    have e7 : w7 = 1 - x ^ 2 / 72 + x ^ 4 / 7920 - x ^ 6 / 1235520 + x ^ 8 / 259459200 := by unfold w7; rw [e9]; ring
    have e5 : w5 = 1 - x ^ 2 / 42 + x ^ 4 / 3024 - x ^ 6 / 332640 + x ^ 8 / 51891840 - x ^ 10 / 10897286400 := by unfold w5; rw [e7]; ring
    have e3 : w3 = 1 - x ^ 2 / 20 + x ^ 4 / 840 - x ^ 6 / 60480 + x ^ 8 / 6652800 - x ^ 10 / 1037836800 + x ^ 12 / 217945728000 := by unfold w3; rw [e5]; ring
    rw [e3]; ring
  have hdef : sinTaylorLo9 x9 = (x9 * u1) / S9 := by unfold sinTaylorLo9; simp only [letNat_eq]; rfl
  rw [hdef]
  calc (((x9 * u1) / S9 : ℕ) : ℝ) / S9
      ≤ ((x9 * u1 : ℕ) : ℝ) / S9 / S9 := div_le_div_of_nonneg_right hdiv (le_of_lt hSpos)
    _ = x * ((u1 : ℝ) / S9) := by unfold x; push_cast; ring
    _ ≤ x * (1 - x ^ 2 * w3 / 6) := mul_le_mul_of_nonneg_left hu1 hx0
    _ ≤ Real.sin x := by rw [hhorner]; exact (sin_taylor15_bounds hx0).1

lemma sinTaylor_hi_sound {x9 : ℕ} (hx2 : (x9 : ℝ) / S9 ≤ 2) :
    Real.sin ((x9 : ℝ) / S9) ≤ (sinTaylorHi9 x9 : ℝ) / S9 := by
  set x : ℝ := (x9 : ℝ) / S9
  have hx0 : 0 ≤ x := by unfold x; positivity
  have hSpos : (0 : ℝ) < (S9 : ℝ) := by unfold S9; norm_num
  have hS0 : 0 < S9 := by unfold S9; norm_num
  set xsq_lo := (x9 * x9) / S9
  set xsq_hi := (x9 * x9 + S9 - 1) / S9
  have hxsq_lo : (xsq_lo : ℝ) / S9 ≤ x ^ 2 := by
    have h1 := nat_div_le_real_div (x9 * x9) S9 hS0
    unfold xsq_lo x
    calc (((x9 * x9) / S9 : ℕ) : ℝ) / S9
        ≤ ((x9 * x9 : ℕ) : ℝ) / S9 / S9 := div_le_div_of_nonneg_right h1 (le_of_lt hSpos)
      _ = ((x9 : ℝ) / S9) ^ 2 := by push_cast; ring
  have hxsq_hi : x ^ 2 ≤ (xsq_hi : ℝ) / S9 := by
    have h1 := nat_ceil_div_sound (x9 * x9) S9 hS0
    unfold xsq_hi x
    calc ((x9 : ℝ) / S9) ^ 2
        = ((x9 * x9 : ℕ) : ℝ) / S9 / S9 := by push_cast; ring
      _ ≤ (((x9 * x9 + S9 - 1) / S9 : ℕ) : ℝ) / S9 := div_le_div_of_nonneg_right h1 (le_of_lt hSpos)
  have hxsq_le4 : xsq_hi ≤ 4 * S9 + 1 := by
    have hx9_le : x9 ≤ 2 * S9 := by
      have := (div_le_iff₀ hSpos).mp hx2; exact_mod_cast (show (x9 : ℝ) ≤ 2 * (S9 : ℝ) by linarith only [this])
    have hmul : x9 * x9 ≤ (2 * S9) * (2 * S9) := Nat.mul_le_mul hx9_le hx9_le
    unfold xsq_hi
    rw [Nat.div_le_iff_le_mul_add_pred hS0]
    have hS9_v : S9 = 1000000000 := rfl
    rw [hS9_v] at hmul ⊢
    omega
  have hLo : ∀ (u c : ℕ) (cR v : ℝ), (c : ℝ) = cR → 6 ≤ c → u ≤ S9 → 0 ≤ v → v ≤ (u : ℝ) / S9 →
      (((S9 - (xsq_hi * u + c * S9 - 1) / (c * S9) : ℕ) : ℝ) / S9) ≤ 1 - x ^ 2 * v / cR := by
    intro u c cR v hcR_eq hc hu hv huv
    subst hcR_eq
    have hle : (xsq_hi * u + c * S9 - 1) / (c * S9) ≤ S9 := by
      rw [Nat.div_le_iff_le_mul_add_pred (by positivity)]
      have h1 : xsq_hi * u ≤ (4 * S9 + 1) * S9 := Nat.mul_le_mul hxsq_le4 hu
      have h2 : (4 * S9 + 1) * S9 ≤ 5 * (S9 * S9) := by unfold S9; norm_num
      have h3 : 5 * (S9 * S9) ≤ c * (S9 * S9) := Nat.mul_le_mul_right (S9 * S9) (by omega)
      have h4 : c * (S9 * S9) = (c * S9) * S9 := by ring
      have h5 : xsq_hi * u ≤ (c * S9) * S9 := h4 ▸ le_trans h1 (le_trans h2 h3)
      rw [Nat.add_sub_assoc (Nat.mul_pos (by omega) hS0)]
      exact Nat.add_le_add_right h5 (c * S9 - 1)
    have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
    have hceil := nat_ceil_div_sound (xsq_hi * u) (c * S9) (by positivity)
    have hterm : x ^ 2 * v / (c : ℝ) ≤ (((xsq_hi * u + c * S9 - 1) / (c * S9) : ℕ) : ℝ) / S9 := by
      calc x ^ 2 * v / (c : ℝ)
          ≤ ((xsq_hi : ℝ) / S9) * ((u : ℝ) / S9) / (c : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul hxsq_hi huv hv (by positivity)) (le_of_lt hcR)
        _ = ((xsq_hi * u : ℕ) : ℝ) / ((c * S9 : ℕ) : ℝ) / S9 := by push_cast; ring
        _ ≤ (((xsq_hi * u + c * S9 - 1) / (c * S9) : ℕ) : ℝ) / S9 := div_le_div_of_nonneg_right hceil (le_of_lt hSpos)
    rw [Nat.cast_sub hle, sub_div, div_self (ne_of_gt hSpos)]; linarith only [hterm]
  have hHi : ∀ (u c : ℕ) (cR v : ℝ), (c : ℝ) = cR → 0 < c → (u : ℝ) / S9 ≤ v →
      1 - x ^ 2 * v / cR ≤ (((S9 - (xsq_lo * u) / (c * S9) : ℕ) : ℝ) / S9) := by
    intro u c cR v hcR_eq hc huv
    subst hcR_eq
    have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    have hdiv := nat_div_le_real_div (xsq_lo * u) (c * S9) (by positivity)
    have hterm : (((xsq_lo * u) / (c * S9) : ℕ) : ℝ) / S9 ≤ x ^ 2 * v / (c : ℝ) := by
      calc (((xsq_lo * u) / (c * S9) : ℕ) : ℝ) / S9
          ≤ ((xsq_lo * u : ℕ) : ℝ) / ((c * S9 : ℕ) : ℝ) / S9 := div_le_div_of_nonneg_right hdiv (le_of_lt hSpos)
        _ = ((xsq_lo : ℝ) / S9) * ((u : ℝ) / S9) / (c : ℝ) := by push_cast; ring
        _ ≤ x ^ 2 * v / (c : ℝ) := div_le_div_of_nonneg_right
            (mul_le_mul hxsq_lo huv (by positivity) (sq_nonneg x)) (le_of_lt hcR)
    by_cases hle : (xsq_lo * u) / (c * S9) ≤ S9
    · rw [Nat.cast_sub hle, sub_div, div_self (ne_of_gt hSpos)]; linarith only [hterm]
    · have hgt : (1 : ℝ) ≤ (((xsq_lo * u) / (c * S9) : ℕ) : ℝ) / S9 := by
        rw [one_le_div hSpos]; exact_mod_cast (le_of_lt (lt_of_not_ge hle))
      rw [Nat.sub_eq_zero_of_le (le_of_not_ge hle)]; simp only [Nat.cast_zero, zero_div]; linarith only [hterm, hgt]
  have hx4 : x ^ 2 ≤ 4 := by nlinarith only [hx0, hx2]
  have hunit : ∀ (c v : ℝ), 6 ≤ c → 0 ≤ v → v ≤ 1 → 0 ≤ 1 - x ^ 2 * v / c ∧ 1 - x ^ 2 * v / c ≤ 1 := by
    intro c v hc hv0 hv1
    have hxv0 : 0 ≤ x ^ 2 * v := mul_nonneg (sq_nonneg x) hv0
    have hxv4 : x ^ 2 * v ≤ 4 := by nlinarith only [hx4, hv0, hv1, sq_nonneg x]
    have hc0 : 0 < c := by linarith only [hc]
    exact ⟨by rw [sub_nonneg, div_le_one hc0]; linarith only [hc, hxv4],
      by rw [sub_le_self_iff]; exact div_nonneg hxv0 (le_of_lt hc0)⟩
  set v11 := S9 - (xsq_hi + 155) / 156
  set v9 := S9 - (xsq_lo * v11) / (110 * S9)
  set v7 := S9 - (xsq_hi * v9 + 72 * S9 - 1) / (72 * S9)
  set v5 := S9 - (xsq_lo * v7) / (42 * S9)
  set v3 := S9 - (xsq_hi * v5 + 20 * S9 - 1) / (20 * S9)
  set v1 := S9 - (xsq_lo * v3) / (6 * S9)
  set w11 : ℝ := 1 - x ^ 2 * 1 / 156
  have hw11 := hunit 156 1 (by norm_num) (by norm_num) (le_refl 1)
  set w9 : ℝ := 1 - x ^ 2 * w11 / 110
  have hw9 := hunit 110 w11 (by norm_num) hw11.1 hw11.2
  set w7 : ℝ := 1 - x ^ 2 * w9 / 72
  have hw7 := hunit 72 w9 (by norm_num) hw9.1 hw9.2
  set w5 : ℝ := 1 - x ^ 2 * w7 / 42
  have hw5 := hunit 42 w7 (by norm_num) hw7.1 hw7.2
  set w3 : ℝ := 1 - x ^ 2 * w5 / 20
  have hv11 : (v11 : ℝ) / S9 ≤ w11 := by
    have hle : (xsq_hi + 155) / 156 ≤ S9 := by
      rw [Nat.div_le_iff_le_mul_add_pred (by norm_num)]
      exact Nat.le_trans (Nat.add_le_add_right hxsq_le4 155) (by unfold S9; norm_num)
    have hceil : (xsq_hi : ℝ) / 156 ≤ (((xsq_hi + 155) / 156 : ℕ) : ℝ) := by
      have h := nat_ceil_div_sound xsq_hi 156 (by norm_num)
      rw [show xsq_hi + 156 - 1 = xsq_hi + 155 from Nat.add_sub_assoc (by norm_num) xsq_hi] at h
      simpa only [Nat.cast_ofNat] using h
    have ht : x ^ 2 / 156 ≤ (((xsq_hi + 155) / 156 : ℕ) : ℝ) / S9 := by
      calc x ^ 2 / 156 ≤ ((xsq_hi : ℝ) / S9) / 156 := div_le_div_of_nonneg_right hxsq_hi (by norm_num)
        _ = ((xsq_hi : ℝ) / 156) / S9 := by ring
        _ ≤ (((xsq_hi + 155) / 156 : ℕ) : ℝ) / S9 := div_le_div_of_nonneg_right hceil (le_of_lt hSpos)
    unfold v11 w11; rw [Nat.cast_sub hle, sub_div, div_self (ne_of_gt hSpos)]; linarith only [ht]
  have hv9 : w9 ≤ (v9 : ℝ) / S9 := hHi v11 110 110 w11 (by norm_num) (by norm_num) hv11
  have hv7 : (v7 : ℝ) / S9 ≤ w7 := hLo v9 72 72 w9 (by norm_num) (by norm_num) (Nat.sub_le _ _) hw9.1 hv9
  have hv5 : w5 ≤ (v5 : ℝ) / S9 := hHi v7 42 42 w7 (by norm_num) (by norm_num) hv7
  have hv3 : (v3 : ℝ) / S9 ≤ w3 := hLo v5 20 20 w5 (by norm_num) (by norm_num) (Nat.sub_le _ _) hw5.1 hv5
  have hv1 : 1 - x ^ 2 * w3 / 6 ≤ (v1 : ℝ) / S9 := hHi v3 6 6 w3 (by norm_num) (by norm_num) hv3
  have hhorner : x * (1 - x ^ 2 * w3 / 6) =
      x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 -
      x ^ 11 / 39916800 + x ^ 13 / 6227020800 := by
    have e11 : w11 = 1 - x ^ 2 / 156 := by unfold w11; ring
    have e9 : w9 = 1 - x ^ 2 / 110 + x ^ 4 / 17160 := by unfold w9; rw [e11]; ring
    have e7 : w7 = 1 - x ^ 2 / 72 + x ^ 4 / 7920 - x ^ 6 / 1235520 := by unfold w7; rw [e9]; ring
    have e5 : w5 = 1 - x ^ 2 / 42 + x ^ 4 / 3024 - x ^ 6 / 332640 + x ^ 8 / 51891840 := by unfold w5; rw [e7]; ring
    have e3 : w3 = 1 - x ^ 2 / 20 + x ^ 4 / 840 - x ^ 6 / 60480 + x ^ 8 / 6652800 - x ^ 10 / 1037836800 := by unfold w3; rw [e5]; ring
    rw [e3]; ring
  have hdef : sinTaylorHi9 x9 = min S9 ((x9 * v1 + S9 - 1) / S9) := by unfold sinTaylorHi9; simp only [letNat_eq]; rfl
  rw [hdef]
  have hmin : ((min S9 ((x9 * v1 + S9 - 1) / S9) : ℕ) : ℝ) / S9 =
      min (1 : ℝ) ((((x9 * v1 + S9 - 1) / S9 : ℕ) : ℝ) / S9) := by
    rcases le_total S9 ((x9 * v1 + S9 - 1) / S9) with h | h
    · rw [min_eq_left h, div_self (ne_of_gt hSpos), min_eq_left ((one_le_div hSpos).mpr (by exact_mod_cast h))]
    · rw [min_eq_right h, min_eq_right ((div_le_one hSpos).mpr (by exact_mod_cast h))]
  rw [hmin]
  refine le_min (Real.sin_le_one x) ?_
  have hceil := nat_ceil_div_sound (x9 * v1) S9 hS0
  calc Real.sin x
      ≤ x * (1 - x ^ 2 * w3 / 6) := by rw [hhorner]; exact (sin_taylor15_bounds hx0).2
    _ ≤ x * ((v1 : ℝ) / S9) := mul_le_mul_of_nonneg_left hv1 hx0
    _ = ((x9 * v1 : ℕ) : ℝ) / S9 / S9 := by unfold x; push_cast; ring
    _ ≤ (((x9 * v1 + S9 - 1) / S9 : ℕ) : ℝ) / S9 := div_le_div_of_nonneg_right hceil (le_of_lt hSpos)

/-! ### 3. O(1) Pure-`Nat` Witness Hints (`natCbrt`, `sqrtNear48`) and 2D Angular Profile Table -/

def cbrtTbl112 (i : ℕ) : ℕ :=
  if i < 56 then
    if i < 28 then
      if i < 14 then
        if i < 7 then
          if i < 3 then
            (if i < 1 then 5214 else (if i < 2 then 5317 else 5417))
          else
            (if i < 5 then (if i < 4 then 5512 else 5605) else (if i < 6 then 5695 else 5782))
        else
          if i < 10 then
            (if i < 8 then 5866 else (if i < 9 then 5948 else 6028))
          else
            (if i < 12 then (if i < 11 then 6106 else 6182) else (if i < 13 then 6256 else 6328))
      else
        if i < 21 then
          if i < 17 then
            (if i < 15 then 6399 else (if i < 16 then 6468 else 6536))
          else
            (if i < 19 then (if i < 18 then 6602 else 6667) else (if i < 20 then 6731 else 6794))
        else
          if i < 24 then
            (if i < 22 then 6855 else (if i < 23 then 6915 else 6975))
          else
            (if i < 26 then (if i < 25 then 7033 else 7091) else (if i < 27 then 7147 else 7203))
    else
      if i < 42 then
        if i < 35 then
          if i < 31 then
            (if i < 29 then 7257 else (if i < 30 then 7311 else 7365))
          else
            (if i < 33 then (if i < 32 then 7417 else 7469) else (if i < 34 then 7520 else 7570))
        else
          if i < 38 then
            (if i < 36 then 7620 else (if i < 37 then 7669 else 7717))
          else
            (if i < 40 then (if i < 39 then 7765 else 7812) else (if i < 41 then 7859 else 7905))
      else
        if i < 49 then
          if i < 45 then
            (if i < 43 then 7950 else (if i < 44 then 7995 else 8040))
          else
            (if i < 47 then (if i < 46 then 8084 else 8127) else (if i < 48 then 8171 else 8213))
        else
          if i < 52 then
            (if i < 50 then 8256 else (if i < 51 then 8297 else 8339))
          else
            (if i < 54 then (if i < 53 then 8380 else 8420) else (if i < 55 then 8460 else 8500))
  else
    if i < 84 then
      if i < 70 then
        if i < 63 then
          if i < 59 then
            (if i < 57 then 8540 else (if i < 58 then 8579 else 8618))
          else
            (if i < 61 then (if i < 60 then 8656 else 8694) else (if i < 62 then 8732 else 8769))
        else
          if i < 66 then
            (if i < 64 then 8806 else (if i < 65 then 8843 else 8879))
          else
            (if i < 68 then (if i < 67 then 8916 else 8951) else (if i < 69 then 8987 else 9022))
      else
        if i < 77 then
          if i < 73 then
            (if i < 71 then 9057 else (if i < 72 then 9092 else 9127))
          else
            (if i < 75 then (if i < 74 then 9161 else 9195) else (if i < 76 then 9229 else 9262))
        else
          if i < 80 then
            (if i < 78 then 9295 else (if i < 79 then 9328 else 9361))
          else
            (if i < 82 then (if i < 81 then 9394 else 9426) else (if i < 83 then 9458 else 9490))
    else
      if i < 98 then
        if i < 91 then
          if i < 87 then
            (if i < 85 then 9522 else (if i < 86 then 9553 else 9585))
          else
            (if i < 89 then (if i < 88 then 9616 else 9646) else (if i < 90 then 9677 else 9708))
        else
          if i < 94 then
            (if i < 92 then 9738 else (if i < 93 then 9768 else 9798))
          else
            (if i < 96 then (if i < 95 then 9828 else 9857) else (if i < 97 then 9887 else 9916))
      else
        if i < 105 then
          if i < 101 then
            (if i < 99 then 9945 else (if i < 100 then 9974 else 10002))
          else
            (if i < 103 then (if i < 102 then 10031 else 10059) else (if i < 104 then 10088 else 10116))
        else
          if i < 108 then
            (if i < 106 then 10144 else (if i < 107 then 10171 else 10199))
          else
            (if i < 110 then (if i < 109 then 10226 else 10254) else (if i < 111 then 10281 else 10308))

/-- O(1) flat pure-`Nat` cube root (ZERO loops, ZERO tuple duplication!):
binary-tree power-of-8 normalization + 112-entry lookup + 1 Newton step. -/
def cbrtInit (n : ℕ) : ℕ :=
  if n < 2 then 1
  else if n < 16 then max 1 ((cbrtTbl112 ((n * 64 - 128) / 8) + 2048) / 4096)
  else if n < 128 then max 1 ((cbrtTbl112 ((n * 8 - 128) / 8) + 1024) / 2048)
  else if n < 1024 then max 1 (cbrtTbl112 ((n - 128) / 8) / 1024)
  else if n < 8192 then max 1 ((cbrtTbl112 ((n / 8 - 128) / 8) * 2) / 1024)
  else if n < 65536 then max 1 ((cbrtTbl112 ((n / 64 - 128) / 8) * 4) / 1024)
  else if n < 524288 then max 1 ((cbrtTbl112 ((n / 512 - 128) / 8) * 8) / 1024)
  else if n < 4194304 then max 1 ((cbrtTbl112 ((n / 4096 - 128) / 8) * 16) / 1024)
  else if n < 33554432 then max 1 ((cbrtTbl112 ((n / 32768 - 128) / 8) * 32) / 1024)
  else if n < 268435456 then max 1 ((cbrtTbl112 ((n / 262144 - 128) / 8) * 64) / 1024)
  else if n < 2147483648 then max 1 ((cbrtTbl112 ((n / 2097152 - 128) / 8) * 128) / 1024)
  else if n < 17179869184 then max 1 ((cbrtTbl112 ((n / 16777216 - 128) / 8) * 256) / 1024)
  else if n < 137438953472 then max 1 ((cbrtTbl112 ((n / 134217728 - 128) / 8) * 512) / 1024)
  else if n < 1099511627776 then max 1 (cbrtTbl112 ((n / 1073741824 - 128) / 8))
  else if n < 8796093022208 then max 1 (cbrtTbl112 ((n / 8589934592 - 128) / 8) * 2)
  else if n < 70368744177664 then max 1 (cbrtTbl112 ((n / 68719476736 - 128) / 8) * 4)
  else if n < 562949953421312 then max 1 (cbrtTbl112 ((n / 549755813888 - 128) / 8) * 8)
  else if n < 4503599627370496 then max 1 (cbrtTbl112 ((n / 4398046511104 - 128) / 8) * 16)
  else if n < 36028797018963968 then max 1 (cbrtTbl112 ((n / 35184372088832 - 128) / 8) * 32)
  else if n < 288230376151711744 then max 1 (cbrtTbl112 ((n / 281474976710656 - 128) / 8) * 64)
  else max 1 (cbrtTbl112 ((n / 2251799813685248 - 128) / 8) * 128)

def natCbrt (n : ℕ) : ℕ :=
  if n == 0 then 0
  else
    letNat (cbrtInit n) fun x =>
    max1 ((2 * x + n / (x * x)) / 3)

/-- O(1) flat 6-level binary search tree finding nearest integer in `1..48` to `√n` (ZERO tuples!). -/
def sqrtNear48 (n : ℕ) : ℕ :=
  if n == 0 then 0
  else
    letNat (4 * n) fun n4 =>
    if n4 < 2401 then
      if n4 < 625 then
        if n4 < 169 then
          if n4 < 49 then (if n4 < 9 then 1 else if n4 < 25 then 2 else 3)
          else (if n4 < 81 then 4 else if n4 < 121 then 5 else 6)
        else
          if n4 < 361 then (if n4 < 225 then 7 else if n4 < 289 then 8 else 9)
          else (if n4 < 441 then 10 else if n4 < 529 then 11 else 12)
      else
        if n4 < 1369 then
          if n4 < 961 then (if n4 < 729 then 13 else if n4 < 841 then 14 else 15)
          else (if n4 < 1089 then 16 else if n4 < 1225 then 17 else 18)
        else
          if n4 < 1849 then (if n4 < 1521 then 19 else if n4 < 1681 then 20 else 21)
          else (if n4 < 2025 then 22 else if n4 < 2209 then 23 else 24)
    else
      if n4 < 5329 then
        if n4 < 3721 then
          if n4 < 3025 then (if n4 < 2601 then 25 else if n4 < 2809 then 26 else 27)
          else (if n4 < 3249 then 28 else if n4 < 3481 then 29 else 30)
        else
          if n4 < 4489 then (if n4 < 3969 then 31 else if n4 < 4225 then 32 else 33)
          else (if n4 < 4761 then 34 else if n4 < 5041 then 35 else 36)
      else
        if n4 < 7225 then
          if n4 < 6241 then (if n4 < 5625 then 37 else if n4 < 5929 then 38 else 39)
          else (if n4 < 6561 then 40 else if n4 < 6889 then 41 else 42)
        else
          if n4 < 8281 then (if n4 < 7569 then 43 else if n4 < 7921 then 44 else 45)
          else (if n4 < 8649 then 46 else if n4 < 9025 then 47 else 48)

def M2 : ℕ := 256
def K2 : ℕ := 48
def P_bin2 : ℕ := 204530772  -- ceil(PI_HI9 * 100 / (6 * 256))

/-- Bounds on `sin(k * π / 256)` for `k ≤ 256` using `sin(π - x) = sin x`. -/
def sin256Lo (k : ℕ) : ℕ :=
  let kk := min k (M2 - k)
  sinTaylorLo9 ((kk * PI_LO9) / M2)

def sin256Hi (k : ℕ) : ℕ :=
  let kk := min k (M2 - k)
  sinTaylorHi9 ((kk * PI_HI9 + M2 - 1) / M2)

lemma sin256_sound {k : ℕ} (hk : k ≤ M2) :
    (sin256Lo k : ℝ) / S9 ≤ Real.sin ((k : ℝ) * Real.pi / M2) ∧
    Real.sin ((k : ℝ) * Real.pi / M2) ≤ (sin256Hi k : ℝ) / S9 := by
  set kk := min k (M2 - k)
  have hkk_le : kk ≤ 128 := by unfold kk M2; omega
  have hsin_eq : Real.sin ((k : ℝ) * Real.pi / M2) = Real.sin ((kk : ℝ) * Real.pi / M2) := by
    unfold kk
    by_cases h : k ≤ M2 - k
    · rw [min_eq_left h]
    · rw [min_eq_right (le_of_not_ge h)]
      have hcast : ((M2 - k : ℕ) : ℝ) * Real.pi / M2 = Real.pi - (k : ℝ) * Real.pi / M2 := by
        rw [Nat.cast_sub hk]; unfold M2; ring
      rw [hcast, Real.sin_pi_sub]
  rw [hsin_eq]
  have hSpos : (0 : ℝ) < (S9 : ℝ) := by unfold S9; norm_num
  have hM2pos : (0 : ℝ) < (M2 : ℝ) := by unfold M2; norm_num
  have hlo_arg : (((kk * PI_LO9) / M2 : ℕ) : ℝ) / S9 ≤ (kk : ℝ) * Real.pi / M2 := by
    have h1 := nat_div_le_real_div (kk * PI_LO9) M2 (by unfold M2; norm_num)
    calc (((kk * PI_LO9) / M2 : ℕ) : ℝ) / S9
        ≤ ((kk * PI_LO9 : ℕ) : ℝ) / M2 / S9 := div_le_div_of_nonneg_right h1 (le_of_lt hSpos)
      _ = (kk : ℝ) * ((PI_LO9 : ℝ) / S9) / M2 := by push_cast; ring
      _ ≤ (kk : ℝ) * Real.pi / M2 := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left pi_lo9_le (by positivity)) (le_of_lt hM2pos)
  have hhi_arg : (kk : ℝ) * Real.pi / M2 ≤ (((kk * PI_HI9 + M2 - 1) / M2 : ℕ) : ℝ) / S9 := by
    have h1 := nat_ceil_div_sound (kk * PI_HI9) M2 (by unfold M2; norm_num)
    calc (kk : ℝ) * Real.pi / M2
        ≤ (kk : ℝ) * ((PI_HI9 : ℝ) / S9) / M2 := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left pi_le_hi9 (by positivity)) (le_of_lt hM2pos)
      _ = ((kk * PI_HI9 : ℕ) : ℝ) / M2 / S9 := by push_cast; ring
      _ ≤ (((kk * PI_HI9 + M2 - 1) / M2 : ℕ) : ℝ) / S9 := div_le_div_of_nonneg_right h1 (le_of_lt hSpos)
  have harg_le_half : (kk : ℝ) * Real.pi / M2 ≤ Real.pi / 2 := by
    have hkkR : (kk : ℝ) ≤ 128 := by exact_mod_cast hkk_le
    have hpi : 0 < Real.pi := Real.pi_pos
    unfold M2; nlinarith
  have hlo_le_pi : (((kk * PI_LO9) / M2 : ℕ) : ℝ) / S9 ≤ 2 :=
    le_trans hlo_arg (le_trans harg_le_half (by linarith [Real.pi_lt_four]))
  constructor
  · refine le_trans (sinTaylor_lo_sound hlo_le_pi) ?_
    exact Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos, show (0 : ℝ) ≤ (((kk * PI_LO9) / M2 : ℕ) : ℝ) / S9 by positivity])
      harg_le_half hlo_arg
  · by_cases h128 : kk = 128
    · rw [h128]
      have hval : ((128 : ℕ) : ℝ) * Real.pi / M2 = Real.pi / 2 := by unfold M2; push_cast; ring
      rw [hval, Real.sin_pi_div_two]
      have hcomp : sinTaylorHi9 ((128 * PI_HI9 + M2 - 1) / M2) = S9 := by decide +kernel
      unfold sin256Hi
      have hm : min k (M2 - k) = 128 := h128
      rw [hm, hcomp, div_self (ne_of_gt hSpos)]
    · have hkk127 : kk ≤ 127 := by omega
      have hhi_le_pi2 : (((kk * PI_HI9 + M2 - 1) / M2 : ℕ) : ℝ) / S9 ≤ Real.pi / 2 := by
        have h1 : (kk * PI_HI9 + M2 - 1) / M2 ≤ (127 * PI_HI9 + M2 - 1) / M2 :=
          Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.mul_le_mul_right PI_HI9 hkk127) M2) 1)
        have h2 : ((127 * PI_HI9 + M2 - 1) / M2 : ℕ) ≤ 1560000000 := by decide +kernel
        have h3 : ((((kk * PI_HI9 + M2 - 1) / M2 : ℕ) : ℝ)) ≤ 1560000000 := by exact_mod_cast le_trans h1 h2
        have hpi := Real.pi_gt_d20
        unfold S9; linarith
      refine le_trans ?_ (sinTaylor_hi_sound (le_trans hhi_le_pi2 (by linarith [Real.pi_lt_four])))
      exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos, show (0 : ℝ) ≤ (kk : ℝ) * Real.pi / M2 by positivity])
        hhi_le_pi2 hhi_arg

/-- Exact closed-form integrals of `cos²θ` and `sin²θ` on `[a, b]`. -/
lemma integral_cos_sq (a b : ℝ) :
    (∫ θ in a..b, (Real.cos θ) ^ 2) = (b - a) / 2 + (Real.sin (2 * b) - Real.sin (2 * a)) / 4 := by
  have hd : ∀ θ ∈ uIcc a b,
      HasDerivAt (fun θ : ℝ => θ / 2 + Real.sin (2 * θ) / 4) ((Real.cos θ) ^ 2) θ := by
    intro θ _
    have h1 := (hasDerivAt_id' θ).div_const (2 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => Real.sin (2 * t) / 4) (Real.cos (2 * θ) * 2 / 4) θ := by
      have hc := (Real.hasDerivAt_sin (2 * θ)).comp θ ((hasDerivAt_id' θ).const_mul 2)
      convert hc.div_const (4 : ℝ) using 1
      · ext t; rfl
      · ring
    have hsum := h1.fun_add h2
    convert hsum using 1
    rw [Real.cos_two_mul]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  ring

lemma integral_sin_sq (a b : ℝ) :
    (∫ θ in a..b, (Real.sin θ) ^ 2) = (b - a) / 2 - (Real.sin (2 * b) - Real.sin (2 * a)) / 4 := by
  have hsum : (∫ θ in a..b, (Real.cos θ) ^ 2) + (∫ θ in a..b, (Real.sin θ) ^ 2) = b - a := by
    rw [← intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    have h1 : (fun θ : ℝ => (Real.cos θ) ^ 2 + (Real.sin θ) ^ 2) = fun _ => (1 : ℝ) := by
      ext θ; exact Real.cos_sq_add_sin_sq θ
    rw [h1, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  linarith [integral_cos_sq a b]

/-- Precomputed `(Ck9, Sk9)` bin upper bounds for `k = 0..255`. -/
def bin2DCk (s0Lo s1Hi : ℕ) : ℕ :=
  letNat (PI_HI9 + M2 * s1Hi) fun num =>
  letNat (M2 * s0Lo) fun sub =>
  if num > sub then (num - sub + 4 * M2 - 1) / (4 * M2) else 0

def bin2DSk (s0Hi s1Lo : ℕ) : ℕ :=
  letNat (PI_HI9 + M2 * s0Hi) fun num =>
  letNat (M2 * s1Lo) fun sub =>
  if num > sub then (num - sub + 4 * M2 - 1) / (4 * M2) else 0

def buildBin2DList : ℕ → ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, _, _, acc => acc
  | k + 1, sNextLo, sNextHi, acc =>
    letNat (sin256Lo k) fun sCurLo =>
    letNat (sin256Hi k) fun sCurHi =>
    letNat (bin2DCk sCurLo sNextHi) fun ck =>
    letNat (bin2DSk sCurHi sNextLo) fun sk =>
    buildBin2DList k sCurLo sCurHi ((ck, sk) :: acc)

def bin2DList : List (ℕ × ℕ) :=
  buildBin2DList M2 (sin256Lo M2) (sin256Hi M2) []

def foldProf2D (i : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | [], al9, be9, ga9 => ((al9 + 9) / 10, (be9 + 9) / 10, (ga9 + 9) / 10)
  | (ck9, sk9) :: rest, al9, be9, ga9 =>
    letNat (max1 (natCbrt ((ck9 + (i * i * sk9) / (K2 * K2)) * 162974662))) fun akQ =>
    letNat (al9 + (P_bin2 * (akQ * akQ) + 100 * Qak * Qak - 1) / (100 * Qak * Qak)) fun al9' =>
    letNat (be9 + (2 * Qak * ck9 + 3 * akQ - 1) / (3 * akQ)) fun be9' =>
    letNat (ga9 + (2 * Qak * sk9 + 3 * akQ - 1) / (3 * akQ)) fun ga9' =>
    foldProf2D i rest al9' be9' ga9'

/-- Soundness of one 2D angular bin `[k*(π/2)/256, (k+1)*(π/2)/256]`. -/
lemma G2_bin_sound {k ck9 sk9 akQ : ℕ} (_hk : k < M2) (hak : 0 < akQ)
    (hck : (∫ θ in ((k : ℝ) * Real.pi / (2 * M2))..(((k + 1 : ℕ) : ℝ) * Real.pi / (2 * M2)),
      (Real.cos θ) ^ 2) ≤ (ck9 : ℝ) / S9)
    (hsk : (∫ θ in ((k : ℝ) * Real.pi / (2 * M2))..(((k + 1 : ℕ) : ℝ) * Real.pi / (2 * M2)),
      (Real.sin θ) ^ 2) ≤ (sk9 : ℝ) / S9)
    (c A B : ℝ) (hc : 0 < c) :
    (∫ θ in ((k : ℝ) * Real.pi / (2 * M2))..(((k + 1 : ℕ) : ℝ) * Real.pi / (2 * M2)),
      (A ^ 2 * (Real.cos θ) ^ 2 + B ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3)) ≤
    c ^ 2 * (((P_bin2 * (akQ * akQ) + 100 * Qak * Qak - 1) / (100 * Qak * Qak) : ℕ) : ℝ) / S9 +
    (((2 * Qak * ck9 + 3 * akQ - 1) / (3 * akQ) : ℕ) : ℝ) / S9 / c * A ^ 2 +
    (((2 * Qak * sk9 + 3 * akQ - 1) / (3 * akQ) : ℕ) : ℝ) / S9 / c * B ^ 2 := by
  set t0 : ℝ := (k : ℝ) * Real.pi / (2 * M2)
  set t1 : ℝ := ((k + 1 : ℕ) : ℝ) * Real.pi / (2 * M2)
  have ht01 : t0 ≤ t1 := by
    unfold t0 t1; refine div_le_div_of_nonneg_right ?_ (by unfold M2; positivity)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (le_of_lt Real.pi_pos)
  set ak : ℝ := (akQ : ℝ) / Qak
  have hak_pos : 0 < ak := by unfold ak Qak; positivity
  have hcak_pos : 0 < c * ak := mul_pos hc hak_pos
  have hpt : ∀ θ ∈ Icc t0 t1,
      (A ^ 2 * (Real.cos θ) ^ 2 + B ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3) ≤
      (c * ak) ^ 2 / 3 + (2 / (3 * (c * ak))) * (A ^ 2 * (Real.cos θ) ^ 2 + B ^ 2 * (Real.sin θ) ^ 2) :=
    fun θ _ => rpow_two_thirds_le_tangent (by positivity) hcak_pos
  have hint_lhs : IntervalIntegrable
      (fun θ => (A ^ 2 * (Real.cos θ) ^ 2 + B ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3)) volume t0 t1 := by
    have hcont : Continuous (fun θ => (A ^ 2 * (Real.cos θ) ^ 2 + B ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3)) :=
      ((by fun_prop : Continuous (fun θ => A ^ 2 * (Real.cos θ) ^ 2 + B ^ 2 * (Real.sin θ) ^ 2)).rpow_const
        fun _ => Or.inr (by norm_num))
    exact hcont.intervalIntegrable _ _
  have hint_rhs : IntervalIntegrable
      (fun θ => (c * ak) ^ 2 / 3 + (2 / (3 * (c * ak))) * (A ^ 2 * (Real.cos θ) ^ 2 + B ^ 2 * (Real.sin θ) ^ 2))
      volume t0 t1 := ((by fun_prop : Continuous _).intervalIntegrable _ _)
  have hmono := intervalIntegral.integral_mono_on ht01 hint_lhs hint_rhs hpt
  have hrhs_eval :
      (∫ θ in t0..t1, ((c * ak) ^ 2 / 3 + (2 / (3 * (c * ak))) * (A ^ 2 * (Real.cos θ) ^ 2 + B ^ 2 * (Real.sin θ) ^ 2))) =
      (t1 - t0) * ((c * ak) ^ 2 / 3) +
      (2 / (3 * (c * ak))) * A ^ 2 * (∫ θ in t0..t1, (Real.cos θ) ^ 2) +
      (2 / (3 * (c * ak))) * B ^ 2 * (∫ θ in t0..t1, (Real.sin θ) ^ 2) := by
    rw [intervalIntegral.integral_add (intervalIntegrable_const) ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  rw [hrhs_eval] at hmono
  have hdt : t1 - t0 = Real.pi / (2 * M2) := by unfold t0 t1; push_cast; ring
  have hSpos : (0 : ℝ) < (S9 : ℝ) := by unfold S9; norm_num
  -- Bound each of the 3 terms:
  have h1 : (t1 - t0) * ((c * ak) ^ 2 / 3) ≤
      c ^ 2 * (((P_bin2 * (akQ * akQ) + 100 * Qak * Qak - 1) / (100 * Qak * Qak) : ℕ) : ℝ) / S9 := by
    rw [hdt]
    have hPbin : Real.pi / (6 * M2) ≤ (P_bin2 : ℝ) / (100 * S9) := by
      have h1 := pi_le_hi9
      unfold PI_HI9 S9 at h1; unfold P_bin2 M2 S9; linarith
    have hceil := nat_ceil_div_sound (P_bin2 * (akQ * akQ)) (100 * Qak * Qak) (by unfold Qak; positivity)
    have hcore : (Real.pi / (2 * M2)) * (ak ^ 2 / 3) ≤
        (((P_bin2 * (akQ * akQ) + 100 * Qak * Qak - 1) / (100 * Qak * Qak) : ℕ) : ℝ) / S9 := by
      calc (Real.pi / (2 * M2)) * (ak ^ 2 / 3)
          = (Real.pi / (6 * M2)) * ak ^ 2 := by ring
        _ ≤ ((P_bin2 : ℝ) / (100 * S9)) * ((akQ : ℝ) / Qak) ^ 2 :=
            mul_le_mul_of_nonneg_right hPbin (sq_nonneg _)
        _ = ((P_bin2 * (akQ * akQ) : ℕ) : ℝ) / ((100 * Qak * Qak : ℕ) : ℝ) / S9 := by push_cast; ring
        _ ≤ (((P_bin2 * (akQ * akQ) + 100 * Qak * Qak - 1) / (100 * Qak * Qak) : ℕ) : ℝ) / S9 :=
            div_le_div_of_nonneg_right hceil (le_of_lt hSpos)
    have hmul := mul_le_mul_of_nonneg_left hcore (sq_nonneg c)
    convert hmul using 1 <;> ring
  have h2 : (2 / (3 * (c * ak))) * A ^ 2 * (∫ θ in t0..t1, (Real.cos θ) ^ 2) ≤
      (((2 * Qak * ck9 + 3 * akQ - 1) / (3 * akQ) : ℕ) : ℝ) / S9 / c * A ^ 2 := by
    have hceil := nat_ceil_div_sound (2 * Qak * ck9) (3 * akQ) (by positivity)
    have hcore : (2 / (3 * ak)) * (∫ θ in t0..t1, (Real.cos θ) ^ 2) ≤
        (((2 * Qak * ck9 + 3 * akQ - 1) / (3 * akQ) : ℕ) : ℝ) / S9 := by
      calc (2 / (3 * ak)) * (∫ θ in t0..t1, (Real.cos θ) ^ 2)
          ≤ (2 / (3 * ((akQ : ℝ) / Qak))) * ((ck9 : ℝ) / S9) :=
            mul_le_mul_of_nonneg_left hck (by positivity)
        _ = ((2 * Qak * ck9 : ℕ) : ℝ) / ((3 * akQ : ℕ) : ℝ) / S9 := by
            have hQne : (Qak : ℝ) ≠ 0 := by unfold Qak; norm_num
            have hakne : (akQ : ℝ) ≠ 0 := by positivity
            push_cast; field_simp
        _ ≤ (((2 * Qak * ck9 + 3 * akQ - 1) / (3 * akQ) : ℕ) : ℝ) / S9 :=
            div_le_div_of_nonneg_right hceil (le_of_lt hSpos)
    have hmul := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcore (le_of_lt hc)) (sq_nonneg A)
    have hrew : (2 / (3 * (c * ak))) * A ^ 2 * (∫ θ in t0..t1, (Real.cos θ) ^ 2) =
        ((2 / (3 * ak)) * (∫ θ in t0..t1, (Real.cos θ) ^ 2)) / c * A ^ 2 := by ring
    rw [hrew]; exact hmul
  have h3 : (2 / (3 * (c * ak))) * B ^ 2 * (∫ θ in t0..t1, (Real.sin θ) ^ 2) ≤
      (((2 * Qak * sk9 + 3 * akQ - 1) / (3 * akQ) : ℕ) : ℝ) / S9 / c * B ^ 2 := by
    have hceil := nat_ceil_div_sound (2 * Qak * sk9) (3 * akQ) (by positivity)
    have hcore : (2 / (3 * ak)) * (∫ θ in t0..t1, (Real.sin θ) ^ 2) ≤
        (((2 * Qak * sk9 + 3 * akQ - 1) / (3 * akQ) : ℕ) : ℝ) / S9 := by
      calc (2 / (3 * ak)) * (∫ θ in t0..t1, (Real.sin θ) ^ 2)
          ≤ (2 / (3 * ((akQ : ℝ) / Qak))) * ((sk9 : ℝ) / S9) :=
            mul_le_mul_of_nonneg_left hsk (by positivity)
        _ = ((2 * Qak * sk9 : ℕ) : ℝ) / ((3 * akQ : ℕ) : ℝ) / S9 := by
            have hQne : (Qak : ℝ) ≠ 0 := by unfold Qak; norm_num
            have hakne : (akQ : ℝ) ≠ 0 := by positivity
            push_cast; field_simp
        _ ≤ (((2 * Qak * sk9 + 3 * akQ - 1) / (3 * akQ) : ℕ) : ℝ) / S9 :=
            div_le_div_of_nonneg_right hceil (le_of_lt hSpos)
    have hmul := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcore (le_of_lt hc)) (sq_nonneg B)
    have hrew : (2 / (3 * (c * ak))) * B ^ 2 * (∫ θ in t0..t1, (Real.sin θ) ^ 2) =
        ((2 / (3 * ak)) * (∫ θ in t0..t1, (Real.sin θ) ^ 2)) / c * B ^ 2 := by ring
    rw [hrew]; exact hmul
  linarith

lemma bin2DCk_sound {k : ℕ} (hk : k < M2) :
    (∫ θ in ((k : ℝ) * Real.pi / (2 * M2))..(((k + 1 : ℕ) : ℝ) * Real.pi / (2 * M2)),
      (Real.cos θ) ^ 2) ≤ (bin2DCk (sin256Lo k) (sin256Hi (k + 1)) : ℝ) / S9 := by
  rw [integral_cos_sq]
  have h1 := (sin256_sound (le_of_lt hk)).1
  have h2 := (sin256_sound (Nat.succ_le_of_lt hk)).2
  have hdt : ((k + 1 : ℕ) : ℝ) * Real.pi / (2 * M2) - (k : ℝ) * Real.pi / (2 * M2) = Real.pi / (2 * M2) := by
    push_cast; ring
  have h2a : 2 * ((k : ℝ) * Real.pi / (2 * M2)) = (k : ℝ) * Real.pi / M2 := by ring
  have h2b : 2 * (((k + 1 : ℕ) : ℝ) * Real.pi / (2 * M2)) = ((k + 1 : ℕ) : ℝ) * Real.pi / M2 := by ring
  rw [hdt, h2a, h2b]
  have hSpos : (0 : ℝ) < (S9 : ℝ) := by unfold S9; norm_num
  have hM2pos : (0 : ℝ) < (M2 : ℝ) := by unfold M2; norm_num
  have hub : Real.pi / (2 * M2) / 2 + (Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi / M2) -
      Real.sin ((k : ℝ) * Real.pi / M2)) / 4 ≤
      ((PI_HI9 : ℝ) + M2 * (sin256Hi (k + 1) : ℝ) - M2 * (sin256Lo k : ℝ)) / (4 * M2) / S9 := by
    have hpi := pi_le_hi9
    have hrew : ((PI_HI9 : ℝ) + M2 * (sin256Hi (k + 1) : ℝ) - M2 * (sin256Lo k : ℝ)) / (4 * M2) / S9 =
        ((PI_HI9 : ℝ) / S9) / (4 * M2) + ((sin256Hi (k + 1) : ℝ) / S9 - (sin256Lo k : ℝ) / S9) / 4 := by
      field_simp; ring
    rw [hrew]
    have hpi2 : Real.pi / (2 * M2) / 2 ≤ ((PI_HI9 : ℝ) / S9) / (4 * M2) := by
      have : Real.pi / (2 * M2) / 2 = Real.pi / (4 * M2) := by ring
      rw [this]; exact div_le_div_of_nonneg_right hpi (by positivity)
    linarith
  refine le_trans hub ?_
  unfold bin2DCk
  simp only [letNat_eq]
  set num := PI_HI9 + M2 * sin256Hi (k + 1)
  set sub := M2 * sin256Lo k
  by_cases hgt : num > sub
  · simp only [hgt, ↓reduceIte]
    have hceil := nat_ceil_div_sound (num - sub) (4 * M2) (by unfold M2; positivity)
    have hsub : ((num - sub : ℕ) : ℝ) = (PI_HI9 : ℝ) + M2 * (sin256Hi (k + 1) : ℝ) - M2 * (sin256Lo k : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hgt)]; unfold num sub; push_cast; ring
    rw [← hsub]
    have h4 : ((4 * M2 : ℕ) : ℝ) = 4 * (M2 : ℝ) := by push_cast; ring
    rw [← h4]
    exact div_le_div_of_nonneg_right hceil (le_of_lt hSpos)
  · simp only [hgt, ↓reduceIte, Nat.cast_zero, zero_div]
    have hle : (PI_HI9 : ℝ) + M2 * (sin256Hi (k + 1) : ℝ) ≤ M2 * (sin256Lo k : ℝ) := by
      have : num ≤ sub := le_of_not_gt hgt
      unfold num sub at this; exact_mod_cast this
    have hnum_le : ((PI_HI9 : ℝ) + M2 * (sin256Hi (k + 1) : ℝ) - M2 * (sin256Lo k : ℝ)) ≤ 0 := by linarith
    exact div_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hnum_le (by positivity)) (le_of_lt hSpos)

lemma bin2DSk_sound {k : ℕ} (hk : k < M2) :
    (∫ θ in ((k : ℝ) * Real.pi / (2 * M2))..(((k + 1 : ℕ) : ℝ) * Real.pi / (2 * M2)),
      (Real.sin θ) ^ 2) ≤ (bin2DSk (sin256Hi k) (sin256Lo (k + 1)) : ℝ) / S9 := by
  rw [integral_sin_sq]
  have h1 := (sin256_sound (le_of_lt hk)).2
  have h2 := (sin256_sound (Nat.succ_le_of_lt hk)).1
  have hdt : ((k + 1 : ℕ) : ℝ) * Real.pi / (2 * M2) - (k : ℝ) * Real.pi / (2 * M2) = Real.pi / (2 * M2) := by
    push_cast; ring
  have h2a : 2 * ((k : ℝ) * Real.pi / (2 * M2)) = (k : ℝ) * Real.pi / M2 := by ring
  have h2b : 2 * (((k + 1 : ℕ) : ℝ) * Real.pi / (2 * M2)) = ((k + 1 : ℕ) : ℝ) * Real.pi / M2 := by ring
  rw [hdt, h2a, h2b]
  have hSpos : (0 : ℝ) < (S9 : ℝ) := by unfold S9; norm_num
  have hM2pos : (0 : ℝ) < (M2 : ℝ) := by unfold M2; norm_num
  have hub : Real.pi / (2 * M2) / 2 - (Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi / M2) -
      Real.sin ((k : ℝ) * Real.pi / M2)) / 4 ≤
      ((PI_HI9 : ℝ) + M2 * (sin256Hi k : ℝ) - M2 * (sin256Lo (k + 1) : ℝ)) / (4 * M2) / S9 := by
    have hpi := pi_le_hi9
    have hrew : ((PI_HI9 : ℝ) + M2 * (sin256Hi k : ℝ) - M2 * (sin256Lo (k + 1) : ℝ)) / (4 * M2) / S9 =
        ((PI_HI9 : ℝ) / S9) / (4 * M2) + ((sin256Hi k : ℝ) / S9 - (sin256Lo (k + 1) : ℝ) / S9) / 4 := by
      field_simp; ring
    rw [hrew]
    have hpi2 : Real.pi / (2 * M2) / 2 ≤ ((PI_HI9 : ℝ) / S9) / (4 * M2) := by
      have : Real.pi / (2 * M2) / 2 = Real.pi / (4 * M2) := by ring
      rw [this]; exact div_le_div_of_nonneg_right hpi (by positivity)
    linarith
  refine le_trans hub ?_
  unfold bin2DSk
  simp only [letNat_eq]
  set num := PI_HI9 + M2 * sin256Hi k
  set sub := M2 * sin256Lo (k + 1)
  by_cases hgt : num > sub
  · simp only [hgt, ↓reduceIte]
    have hceil := nat_ceil_div_sound (num - sub) (4 * M2) (by unfold M2; positivity)
    have hsub : ((num - sub : ℕ) : ℝ) = (PI_HI9 : ℝ) + M2 * (sin256Hi k : ℝ) - M2 * (sin256Lo (k + 1) : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hgt)]; unfold num sub; push_cast; ring
    rw [← hsub]
    have h4 : ((4 * M2 : ℕ) : ℝ) = 4 * (M2 : ℝ) := by push_cast; ring
    rw [← h4]
    exact div_le_div_of_nonneg_right hceil (le_of_lt hSpos)
  · simp only [hgt, ↓reduceIte, Nat.cast_zero, zero_div]
    have hle : (PI_HI9 : ℝ) + M2 * (sin256Hi k : ℝ) ≤ M2 * (sin256Lo (k + 1) : ℝ) := by
      have : num ≤ sub := le_of_not_gt hgt
      unfold num sub at this; exact_mod_cast this
    have hnum_le : ((PI_HI9 : ℝ) + M2 * (sin256Hi k : ℝ) - M2 * (sin256Lo (k + 1) : ℝ)) ≤ 0 := by linarith
    exact div_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hnum_le (by positivity)) (le_of_lt hSpos)

lemma foldProf2D_sound (i : ℕ) (c A B : ℝ) (hc : 0 < c) :
    ∀ (k0 : ℕ) (L : List (ℕ × ℕ)) (al9 be9 ga9 : ℕ),
      k0 + L.length ≤ M2 →
      (∀ (j : ℕ) (hj : j < L.length),
        (∫ θ in (((k0 + j : ℕ) : ℝ) * Real.pi / (2 * M2))..(((k0 + j + 1 : ℕ) : ℝ) * Real.pi / (2 * M2)),
          (Real.cos θ) ^ 2) ≤ ((L[j]'hj).1 : ℝ) / S9 ∧
        (∫ θ in (((k0 + j : ℕ) : ℝ) * Real.pi / (2 * M2))..(((k0 + j + 1 : ℕ) : ℝ) * Real.pi / (2 * M2)),
          (Real.sin θ) ^ 2) ≤ ((L[j]'hj).2 : ℝ) / S9) →
      (∫ θ in ((k0 : ℝ) * Real.pi / (2 * M2))..(((k0 + L.length : ℕ) : ℝ) * Real.pi / (2 * M2)),
        (A ^ 2 * (Real.cos θ) ^ 2 + B ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3)) +
        c ^ 2 * (al9 : ℝ) / S9 + (be9 : ℝ) / S9 / c * A ^ 2 + (ga9 : ℝ) / S9 / c * B ^ 2 ≤
      c ^ 2 * ((foldProf2D i L al9 be9 ga9).1 : ℝ) / S8 +
        ((foldProf2D i L al9 be9 ga9).2.1 : ℝ) / S8 / c * A ^ 2 +
        ((foldProf2D i L al9 be9 ga9).2.2 : ℝ) / S8 / c * B ^ 2 := by
  intro k0 L
  induction L generalizing k0 with
  | nil =>
    intro al9 be9 ga9 _ _
    simp only [List.length_nil, Nat.add_zero, intervalIntegral.integral_same, zero_add, foldProf2D]
    have h10 : (S9 : ℝ) = 10 * (S8 : ℝ) := by unfold S9 S8; norm_num
    have hS8 : (0 : ℝ) < (S8 : ℝ) := by unfold S8; norm_num
    have hce : ∀ n : ℕ, (n : ℝ) / S9 ≤ (((n + 9) / 10 : ℕ) : ℝ) / S8 := fun n => by
      have h := nat_ceil_div_sound n 10 (by norm_num)
      rw [h10]
      calc (n : ℝ) / (10 * (S8 : ℝ)) = ((n : ℝ) / 10) / S8 := by ring
        _ ≤ (((n + 9) / 10 : ℕ) : ℝ) / S8 := div_le_div_of_nonneg_right (by simpa using h) (le_of_lt hS8)
    have ha := mul_le_mul_of_nonneg_left (hce al9) (sq_nonneg c)
    have hb := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hce be9) (le_of_lt hc)) (sq_nonneg A)
    have hg := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hce ga9) (le_of_lt hc)) (sq_nonneg B)
    linarith [show c ^ 2 * (al9 : ℝ) / S9 = c ^ 2 * ((al9 : ℝ) / S9) by ring,
      show c ^ 2 * (((al9 + 9) / 10 : ℕ) : ℝ) / S8 = c ^ 2 * ((((al9 + 9) / 10 : ℕ) : ℝ) / S8) by ring]
  | cons hd tl ih =>
    rcases hd with ⟨ck9, sk9⟩
    intro al9 be9 ga9 hlen hbins
    simp only [List.length_cons] at hlen
    simp only [List.length_cons, foldProf2D, letNat_eq]
    have hk0 : k0 < M2 := by omega
    have hbin0 := hbins 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at hbin0
    set v9 := ck9 + (i * i * sk9) / (K2 * K2)
    set akQ := max1 (natCbrt (v9 * 162974662))
    have hak : 0 < akQ := max1_pos _
    have hG0 := G2_bin_sound hk0 hak hbin0.1 hbin0.2 c A B hc
    have hih := ih (k0 + 1)
      (al9 + (P_bin2 * (akQ * akQ) + 100 * Qak * Qak - 1) / (100 * Qak * Qak))
      (be9 + (2 * Qak * ck9 + 3 * akQ - 1) / (3 * akQ))
      (ga9 + (2 * Qak * sk9 + 3 * akQ - 1) / (3 * akQ))
      (by omega)
      (fun j hj => by
        have h := hbins (j + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at h
        have e1 : k0 + 1 + j = k0 + (j + 1) := by omega
        have e2 : k0 + 1 + j + 1 = k0 + (j + 1) + 1 := by omega
        simpa only [e1, e2] using h)
    have hcont : Continuous (fun θ : ℝ => (A ^ 2 * (Real.cos θ) ^ 2 + B ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3)) :=
      ((by fun_prop : Continuous (fun θ : ℝ => A ^ 2 * (Real.cos θ) ^ 2 + B ^ 2 * (Real.sin θ) ^ 2)).rpow_const
        fun _ => Or.inr (by norm_num))
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (a := (k0 : ℝ) * Real.pi / (2 * M2))
      (b := ((k0 + 1 : ℕ) : ℝ) * Real.pi / (2 * M2))
      (c := ((k0 + (tl.length + 1) : ℕ) : ℝ) * Real.pi / (2 * M2))
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
    have hlen_eq : k0 + 1 + tl.length = k0 + (tl.length + 1) := by omega
    rw [hlen_eq] at hih
    push_cast at hG0 hsplit hih ⊢
    have hadd_al : c ^ 2 * ((al9 : ℝ) + (((P_bin2 * (akQ * akQ) + 100 * Qak * Qak - 1) / (100 * Qak * Qak) : ℕ) : ℝ)) / S9 =
        c ^ 2 * (al9 : ℝ) / S9 +
        c ^ 2 * (((P_bin2 * (akQ * akQ) + 100 * Qak * Qak - 1) / (100 * Qak * Qak) : ℕ) : ℝ) / S9 := by ring
    have hadd_be : ((be9 : ℝ) + (((2 * Qak * ck9 + 3 * akQ - 1) / (3 * akQ) : ℕ) : ℝ)) / S9 / c * A ^ 2 =
        (be9 : ℝ) / S9 / c * A ^ 2 +
        (((2 * Qak * ck9 + 3 * akQ - 1) / (3 * akQ) : ℕ) : ℝ) / S9 / c * A ^ 2 := by ring
    have hadd_ga : ((ga9 : ℝ) + (((2 * Qak * sk9 + 3 * akQ - 1) / (3 * akQ) : ℕ) : ℝ)) / S9 / c * B ^ 2 =
        (ga9 : ℝ) / S9 / c * B ^ 2 +
        (((2 * Qak * sk9 + 3 * akQ - 1) / (3 * akQ) : ℕ) : ℝ) / S9 / c * B ^ 2 := by ring
    dsimp only [v9, akQ] at hG0 hih hadd_al hadd_be hadd_ga
    linarith only [hG0, hih, hsplit, hadd_al, hadd_be, hadd_ga]

lemma buildBin2DList_spec :
    ∀ (k : ℕ) (acc : List (ℕ × ℕ)),
      k ≤ M2 →
      acc.length = M2 - k →
      (∀ (j : ℕ) (hj : j < acc.length),
        (∫ θ in (((k + j : ℕ) : ℝ) * Real.pi / (2 * M2))..(((k + j + 1 : ℕ) : ℝ) * Real.pi / (2 * M2)),
          (Real.cos θ) ^ 2) ≤ ((acc[j]'hj).1 : ℝ) / S9 ∧
        (∫ θ in (((k + j : ℕ) : ℝ) * Real.pi / (2 * M2))..(((k + j + 1 : ℕ) : ℝ) * Real.pi / (2 * M2)),
          (Real.sin θ) ^ 2) ≤ ((acc[j]'hj).2 : ℝ) / S9) →
      let res := buildBin2DList k (sin256Lo k) (sin256Hi k) acc
      res.length = M2 ∧
      ∀ (j : ℕ) (hj : j < res.length),
        (∫ θ in ((j : ℝ) * Real.pi / (2 * M2))..(((j + 1 : ℕ) : ℝ) * Real.pi / (2 * M2)),
          (Real.cos θ) ^ 2) ≤ ((res[j]'hj).1 : ℝ) / S9 ∧
        (∫ θ in ((j : ℝ) * Real.pi / (2 * M2))..(((j + 1 : ℕ) : ℝ) * Real.pi / (2 * M2)),
          (Real.sin θ) ^ 2) ≤ ((res[j]'hj).2 : ℝ) / S9 := by
  intro k
  induction k with
  | zero =>
    intro acc _ hlen hacc
    simpa [buildBin2DList] using And.intro hlen hacc
  | succ m ih =>
    intro acc hm hlen hacc
    simp only [buildBin2DList, letNat_eq]
    refine ih ((bin2DCk (sin256Lo m) (sin256Hi (m + 1)), bin2DSk (sin256Hi m) (sin256Lo (m + 1))) :: acc)
      (by omega) (by simp; omega) ?_
    intro j hj
    cases j with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero]
      exact ⟨bin2DCk_sound (by omega), bin2DSk_sound (by omega)⟩
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h := hacc j' (by simp at hj; omega)
      have e1 : m + (j' + 1) = m + 1 + j' := by omega
      have e2 : m + (j' + 1) + 1 = m + 1 + j' + 1 := by omega
      simpa only [e1, e2] using h

/-- Soundness of `foldProf2D i bin2DList 0 0 0` for every `i : ℕ`, `c > 0`, `A, B : ℝ`. -/
theorem G2_le_buildProf2D (i : ℕ) (c A B : ℝ) (hc : 0 < c) :
    (∫ θ in (0 : ℝ)..(Real.pi / 2), (A ^ 2 * (Real.cos θ) ^ 2 + B ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3)) ≤
    c ^ 2 * ((foldProf2D i bin2DList 0 0 0).1 : ℝ) / S8 +
    ((foldProf2D i bin2DList 0 0 0).2.1 : ℝ) / S8 / c * A ^ 2 +
    ((foldProf2D i bin2DList 0 0 0).2.2 : ℝ) / S8 / c * B ^ 2 := by
  have hspec := buildBin2DList_spec M2 [] (le_refl _) (by simp) (by intro j hj; simp at hj)
  unfold bin2DList
  have hlen : (buildBin2DList M2 (sin256Lo M2) (sin256Hi M2) []).length = M2 := hspec.1
  have h := foldProf2D_sound i c A B hc 0 (buildBin2DList M2 (sin256Lo M2) (sin256Hi M2) []) 0 0 0 (by rw [hlen]; omega)
    (fun j hj => by simpa only [Nat.zero_add] using hspec.2 j hj)
  rw [hlen] at h
  have h0 : ((0 : ℕ) : ℝ) * Real.pi / (2 * M2) = 0 := by simp
  have h1 : ((0 + M2 : ℕ) : ℝ) * Real.pi / (2 * M2) = Real.pi / 2 := by
    unfold M2; norm_num; ring
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, add_zero] at h
  rw [h1] at h
  exact h

/-- Pre-verified 49-entry 2D angular profile table (`O(1)` lookup inside `decide +kernel`). -/
def prof2DTbl (i : ℕ) : ℕ × ℕ × ℕ :=
  if i < 24 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          (if i < 1 then (30358681, 60716128, 162581751) else (if i < 2 then (30379929, 60697350, 141035544) else (30438388, 60649056, 130477610)))
        else
          (if i < 4 then (30529804, 60577470, 123127867) else (if i < 5 then (30651351, 60486602, 117340820) else (30800806, 60379493, 112513523)))
      else
        if i < 9 then
          (if i < 7 then (30976342, 60258544, 108350173) else (if i < 8 then (31176523, 60125630, 104678017) else (31399975, 59982416, 101388599)))
        else
          (if i < 10 then (31645540, 59830285, 98407027) else (if i < 11 then (31912171, 59670417, 95679874) else (32198978, 59503796, 93166937)))
    else
      if i < 18 then
        if i < 15 then
          (if i < 13 then (32505002, 59331411, 90837741) else (if i < 14 then (32829555, 59153980, 88667564) else (33171828, 58972202, 86637934)))
        else
          (if i < 16 then (33531262, 58786661, 84731770) else (if i < 17 then (33907188, 58597920, 82936153) else (34299001, 58406510, 81239756)))
      else
        if i < 21 then
          (if i < 19 then (34706245, 58212770, 79633114) else (if i < 20 then (35128361, 58017149, 78108027) else (35564922, 57819942, 76657444)))
        else
          (if i < 22 then (36015477, 57621482, 75275080) else (if i < 23 then (36479586, 57422043, 73955646) else (36956909, 57221832, 72694262)))
  else
    if i < 36 then
      if i < 30 then
        if i < 27 then
          (if i < 25 then (37447073, 57021111, 71486509) else (if i < 26 then (37949669, 56820093, 70328762) else (38464499, 56618842, 69217516)))
        else
          (if i < 28 then (38991108, 56417690, 68149595) else (if i < 29 then (39529254, 56216673, 67122370) else (40078634, 56015954, 66133260)))
      else
        if i < 33 then
          (if i < 31 then (40639108, 55815604, 65179731) else (if i < 32 then (41210235, 55615790, 64260000) else (41791887, 55416571, 63371912)))
        else
          (if i < 34 then (42383818, 55218028, 62513750) else (if i < 35 then (42985835, 55020262, 61683767) else (43597636, 54823335, 60880648)))
    else
      if i < 42 then
        if i < 39 then
          (if i < 37 then (44219428, 54627305, 60102258) else (if i < 38 then (44850245, 54432260, 59348655) else (45490149, 54238159, 58618267)))
        else
          (if i < 40 then (46139032, 54045156, 57909660) else (if i < 41 then (46796907, 53853194, 57221656) else (47463488, 53662336, 56553425)))
      else
        if i < 45 then
          (if i < 43 then (48138628, 53472633, 55904015) else (if i < 44 then (48822184, 53284092, 55272585) else (49513983, 53096770, 54658335)))
        else
          (if i < 47 then (if i < 46 then (50213883, 52910626, 54060582) else (50921470, 52725740, 53478856)) else (if i < 48 then (51636877, 52542094, 52912217) else (52359885, 52359908, 52359908)))

def checkProf2DRange (bins : List (ℕ × ℕ)) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    match foldProf2D (lo + k) bins 0 0 0, prof2DTbl (lo + k) with
    | (a, b, g), (ta, tb, tg) => (a ≤ ta && b ≤ tb && g ≤ tg) && checkProf2DRange bins lo k

lemma checkProf2DRange_0_forced : forcePairList bin2DList [] (fun bins => checkProf2DRange bins 0 13) = true := by
  decide +kernel

lemma checkProf2DRange_1_forced : forcePairList bin2DList [] (fun bins => checkProf2DRange bins 13 12) = true := by
  decide +kernel

lemma checkProf2DRange_2_forced : forcePairList bin2DList [] (fun bins => checkProf2DRange bins 25 12) = true := by
  decide +kernel

lemma checkProf2DRange_3_forced : forcePairList bin2DList [] (fun bins => checkProf2DRange bins 37 12) = true := by
  decide +kernel

lemma checkProf2DRange_sound (bins : List (ℕ × ℕ)) (lo n : ℕ) (h : checkProf2DRange bins lo n = true) :
    ∀ j, lo ≤ j → j < lo + n →
      let p := foldProf2D j bins 0 0 0
      let t := prof2DTbl j
      p.1 ≤ t.1 ∧ p.2.1 ≤ t.2.1 ∧ p.2.2 ≤ t.2.2 := by
  induction n with
  | zero => intro j h1 h2; omega
  | succ m ih =>
    intro j h1 h2
    unfold checkProf2DRange at h
    rcases hp : foldProf2D (lo + m) bins 0 0 0 with ⟨a, b, g⟩
    rcases ht : prof2DTbl (lo + m) with ⟨ta, tb, tg⟩
    rw [hp, ht] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hjm : j = lo + m
    · subst hjm; simp only [hp, ht]; exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩
    · exact ih h.2 j h1 (by omega)

lemma forcePairList_nil_eq {α : Type*} (L : List (ℕ × ℕ)) (k : List (ℕ × ℕ) → α) :
    forcePairList L [] k = k L := by
  simpa using forcePairList_eq L [] k

lemma prof2DTbl_ge_build (i : ℕ) (hi : i < 49) :
    let p := foldProf2D i bin2DList 0 0 0
    let t := prof2DTbl i
    p.1 ≤ t.1 ∧ p.2.1 ≤ t.2.1 ∧ p.2.2 ≤ t.2.2 := by
  by_cases h0 : i < 13
  · exact checkProf2DRange_sound bin2DList 0 13
      ((forcePairList_nil_eq bin2DList (fun bins => checkProf2DRange bins 0 13)).symm.trans checkProf2DRange_0_forced)
      i (by omega) (by omega)
  · by_cases h1 : i < 25
    · exact checkProf2DRange_sound bin2DList 13 12
        ((forcePairList_nil_eq bin2DList (fun bins => checkProf2DRange bins 13 12)).symm.trans checkProf2DRange_1_forced)
        i (by omega) (by omega)
    · by_cases h2 : i < 37
      · exact checkProf2DRange_sound bin2DList 25 12
          ((forcePairList_nil_eq bin2DList (fun bins => checkProf2DRange bins 25 12)).symm.trans checkProf2DRange_2_forced)
          i (by omega) (by omega)
      · exact checkProf2DRange_sound bin2DList 37 12
          ((forcePairList_nil_eq bin2DList (fun bins => checkProf2DRange bins 37 12)).symm.trans checkProf2DRange_3_forced)
          i (by omega) (by omega)

/-- Symmetry of the 2D angular integral under swapping `A` and `B` (`θ ↦ π/2 - θ`). -/
lemma G2_symm (A B : ℝ) :
    (∫ θ in (0 : ℝ)..(Real.pi / 2), (A ^ 2 * (Real.cos θ) ^ 2 + B ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3)) =
    (∫ θ in (0 : ℝ)..(Real.pi / 2), (B ^ 2 * (Real.cos θ) ^ 2 + A ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3)) := by
  have h := intervalIntegral.integral_comp_sub_left
    (f := fun θ : ℝ => (A ^ 2 * (Real.cos θ) ^ 2 + B ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3))
    (Real.pi / 2) (a := (0 : ℝ)) (b := Real.pi / 2)
  simp only [sub_self, sub_zero] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  ring_nf

/-- Master 2D profile inequality using `O(1)` `prof2DTbl` (with optional `swap`). -/
theorem G2_le_prof2DTbl (i : ℕ) (hi : i < 49) (sw : Bool) (c A B : ℝ) (hc : 0 < c) :
    let t := prof2DTbl i
    let be := if sw then t.2.2 else t.2.1
    let ga := if sw then t.2.1 else t.2.2
    (∫ θ in (0 : ℝ)..(Real.pi / 2), (A ^ 2 * (Real.cos θ) ^ 2 + B ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3)) ≤
      c ^ 2 * (t.1 : ℝ) / S8 + (be : ℝ) / S8 / c * A ^ 2 + (ga : ℝ) / S8 / c * B ^ 2 := by
  rcases prof2DTbl_ge_build i hi with ⟨h1, h2, h3⟩
  have hS8 : (0 : ℝ) < (S8 : ℝ) := by unfold S8; norm_num
  have h1R : ((foldProf2D i bin2DList 0 0 0).1 : ℝ) ≤ ((prof2DTbl i).1 : ℝ) := by exact_mod_cast h1
  have h2R : ((foldProf2D i bin2DList 0 0 0).2.1 : ℝ) ≤ ((prof2DTbl i).2.1 : ℝ) := by exact_mod_cast h2
  have h3R : ((foldProf2D i bin2DList 0 0 0).2.2 : ℝ) ≤ ((prof2DTbl i).2.2 : ℝ) := by exact_mod_cast h3
  cases sw
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hG := G2_le_buildProf2D i c A B hc
    have ha : c ^ 2 * ((foldProf2D i bin2DList 0 0 0).1 : ℝ) / S8 ≤ c ^ 2 * ((prof2DTbl i).1 : ℝ) / S8 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1R (sq_nonneg c)) (le_of_lt hS8)
    have hb : ((foldProf2D i bin2DList 0 0 0).2.1 : ℝ) / S8 / c * A ^ 2 ≤ ((prof2DTbl i).2.1 : ℝ) / S8 / c * A ^ 2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h2R (le_of_lt hS8)) (le_of_lt hc)) (sq_nonneg A)
    have hg : ((foldProf2D i bin2DList 0 0 0).2.2 : ℝ) / S8 / c * B ^ 2 ≤ ((prof2DTbl i).2.2 : ℝ) / S8 / c * B ^ 2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h3R (le_of_lt hS8)) (le_of_lt hc)) (sq_nonneg B)
    linarith
  · simp only [↓reduceIte]
    rw [G2_symm A B]
    have hG := G2_le_buildProf2D i c B A hc
    have ha : c ^ 2 * ((foldProf2D i bin2DList 0 0 0).1 : ℝ) / S8 ≤ c ^ 2 * ((prof2DTbl i).1 : ℝ) / S8 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1R (sq_nonneg c)) (le_of_lt hS8)
    have hb : ((foldProf2D i bin2DList 0 0 0).2.1 : ℝ) / S8 / c * B ^ 2 ≤ ((prof2DTbl i).2.1 : ℝ) / S8 / c * B ^ 2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h2R (le_of_lt hS8)) (le_of_lt hc)) (sq_nonneg B)
    have hg : ((foldProf2D i bin2DList 0 0 0).2.2 : ℝ) / S8 / c * A ^ 2 ≤ ((prof2DTbl i).2.2 : ℝ) / S8 / c * A ^ 2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h3R (le_of_lt hS8)) (le_of_lt hc)) (sq_nonneg A)
    linarith

/-! ### 4. Generic Panel Evaluator (`evalOne`, `evalPanel2D`) and Linear-Exp Block Soundness -/

def evalOne (al8 be8 ga8 M0_9 IA_8 IB_8 : ℕ) : ℕ :=
  letNat (be8 * IA_8 + ga8 * IB_8) fun q16 =>
  letNat ((al8 * M0_9 + S8 - 1) / S8) fun alM0_9 =>
  letNat (max1 (2 * alM0_9)) fun denom =>
  letNat (q16 / denom) fun ratio =>
  letNat (max1 (if ratio < 10000000000 then natCbrt (ratio * 100000000)
    else 10 * natCbrt ((ratio / 1000) * 100000000))) fun cS =>
  letNat ((cS * cS + CS - 1) / CS) fun c2_5 =>
  letNat ((c2_5 * alM0_9 + CS - 1) / CS) fun t1_9 =>
  letNat ((q16 + cS * 100 - 1) / (cS * 100)) fun t2_9 =>
  t1_9 + t2_9

lemma evalOne_sound (al8 be8 ga8 M0_9 IA_8 IB_8 : ℕ) {M0 IA IB : ℝ}
    (hM0 : 0 ≤ M0) (_hIA : 0 ≤ IA) (_hIB : 0 ≤ IB)
    (hM0_le : M0 ≤ (M0_9 : ℝ) / S9) (hIA_le : IA ≤ (IA_8 : ℝ) / S8) (hIB_le : IB ≤ (IB_8 : ℝ) / S8) :
    ∃ c : ℝ, 0 < c ∧
      c ^ 2 * ((al8 : ℝ) / S8) * M0 + ((be8 : ℝ) / S8) / c * IA + ((ga8 : ℝ) / S8) / c * IB ≤
      (evalOne al8 be8 ga8 M0_9 IA_8 IB_8 : ℝ) / S9 := by
  unfold evalOne
  simp only [letNat_eq]
  set q16 := be8 * IA_8 + ga8 * IB_8
  set alM0_9 := (al8 * M0_9 + S8 - 1) / S8
  set denom := max1 (2 * alM0_9)
  set ratio := q16 / denom
  set cS := max1 (if ratio < 10000000000 then natCbrt (ratio * 100000000)
    else 10 * natCbrt ((ratio / 1000) * 100000000))
  set c2_5 := (cS * cS + CS - 1) / CS
  set t1_9 := (c2_5 * alM0_9 + CS - 1) / CS
  set t2_9 := (q16 + cS * 100 - 1) / (cS * 100)
  have hcS_pos : 0 < cS := max1_pos _
  have hCS_pos : 0 < CS := by unfold CS; norm_num
  have hS8_pos : (0 : ℝ) < (S8 : ℝ) := by unfold S8; norm_num
  have hS9_pos : (0 : ℝ) < (S9 : ℝ) := by unfold S9; norm_num
  refine ⟨(cS : ℝ) / CS, by positivity, ?_⟩
  have h1 : ((cS : ℝ) / CS) ^ 2 * ((al8 : ℝ) / S8) * M0 ≤ (t1_9 : ℝ) / S9 := by
    have halM0 : ((al8 : ℝ) / S8) * M0 ≤ (alM0_9 : ℝ) / S9 := by
      have hceil := nat_ceil_div_sound (al8 * M0_9) S8 (by unfold S8; norm_num)
      calc ((al8 : ℝ) / S8) * M0
          ≤ ((al8 : ℝ) / S8) * ((M0_9 : ℝ) / S9) := mul_le_mul_of_nonneg_left hM0_le (by positivity)
        _ = ((al8 * M0_9 : ℕ) : ℝ) / S8 / S9 := by push_cast; ring
        _ ≤ (alM0_9 : ℝ) / S9 := div_le_div_of_nonneg_right hceil (le_of_lt hS9_pos)
    have hc2 : ((cS : ℝ) / CS) ^ 2 ≤ (c2_5 : ℝ) / CS := by
      have hceil := nat_ceil_div_sound (cS * cS) CS hCS_pos
      calc ((cS : ℝ) / CS) ^ 2 = ((cS * cS : ℕ) : ℝ) / CS / CS := by push_cast; ring
        _ ≤ (c2_5 : ℝ) / CS := div_le_div_of_nonneg_right hceil (by unfold CS; norm_num)
    have ht1 := nat_ceil_div_sound (c2_5 * alM0_9) CS hCS_pos
    calc ((cS : ℝ) / CS) ^ 2 * ((al8 : ℝ) / S8) * M0
        = ((cS : ℝ) / CS) ^ 2 * (((al8 : ℝ) / S8) * M0) := by ring
      _ ≤ ((c2_5 : ℝ) / CS) * ((alM0_9 : ℝ) / S9) :=
          mul_le_mul hc2 halM0 (by positivity) (by positivity)
      _ = ((c2_5 * alM0_9 : ℕ) : ℝ) / CS / S9 := by push_cast; ring
      _ ≤ (t1_9 : ℝ) / S9 := div_le_div_of_nonneg_right ht1 (le_of_lt hS9_pos)
  have h2 : ((be8 : ℝ) / S8) / ((cS : ℝ) / CS) * IA + ((ga8 : ℝ) / S8) / ((cS : ℝ) / CS) * IB ≤ (t2_9 : ℝ) / S9 := by
    have hq : ((be8 : ℝ) / S8) * IA + ((ga8 : ℝ) / S8) * IB ≤ (q16 : ℝ) / ((S8 : ℝ) * S8) := by
      have hb := mul_le_mul_of_nonneg_left hIA_le (by positivity : (0 : ℝ) ≤ (be8 : ℝ) / S8)
      have hg := mul_le_mul_of_nonneg_left hIB_le (by positivity : (0 : ℝ) ≤ (ga8 : ℝ) / S8)
      unfold q16; push_cast; linarith [show ((be8 : ℝ) / S8) * ((IA_8 : ℝ) / S8) + ((ga8 : ℝ) / S8) * ((IB_8 : ℝ) / S8) =
        ((be8 : ℝ) * (IA_8 : ℝ) + (ga8 : ℝ) * (IB_8 : ℝ)) / ((S8 : ℝ) * S8) by ring]
    have ht2 := nat_ceil_div_sound q16 (cS * 100) (by positivity)
    have hdiv := div_le_div_of_nonneg_right hq (by positivity : (0 : ℝ) ≤ (cS : ℝ) / CS)
    have hrew : (q16 : ℝ) / ((S8 : ℝ) * S8) / ((cS : ℝ) / CS) = ((q16 : ℝ) / ((cS * 100 : ℕ) : ℝ)) / S9 := by
      unfold S8 S9 CS; push_cast; field_simp; ring
    have hrewL : ((be8 : ℝ) / S8) / ((cS : ℝ) / CS) * IA + ((ga8 : ℝ) / S8) / ((cS : ℝ) / CS) * IB =
        (((be8 : ℝ) / S8) * IA + ((ga8 : ℝ) / S8) * IB) / ((cS : ℝ) / CS) := by ring
    rw [hrewL]
    exact le_trans hdiv (by rw [hrew]; exact div_le_div_of_nonneg_right ht2 (le_of_lt hS9_pos))
  rw [Nat.cast_add, add_div]; linarith

def evalPanel2D (M0_9 IA_8 IB_8 : ℕ) : ℕ :=
  let swap : Bool := Nat.blt IA_8 IB_8
  letNat (if !swap then (if IA_8 > 0 then (IB_8 * (K2 * K2)) / IA_8 else 0)
          else (if IB_8 > 0 then (IA_8 * (K2 * K2)) / IB_8 else 0)) fun r_sq =>
  letNat (min K2 (sqrtNear48 r_sq)) fun idx =>
  match prof2DTbl idx with
  | (al8, be8, ga8) =>
    if swap then evalOne al8 ga8 be8 M0_9 IA_8 IB_8
    else evalOne al8 be8 ga8 M0_9 IA_8 IB_8

lemma evalPanel2D_sound (M0_9 IA_8 IB_8 : ℕ) {M0 IA IB : ℝ}
    (hM0 : 0 ≤ M0) (hIA : 0 ≤ IA) (hIB : 0 ≤ IB)
    (hM0_le : M0 ≤ (M0_9 : ℝ) / S9) (hIA_le : IA ≤ (IA_8 : ℝ) / S8) (hIB_le : IB ≤ (IB_8 : ℝ) / S8) :
    ∃ i < 49, ∃ sw : Bool, ∃ c : ℝ, 0 < c ∧
      (let t := prof2DTbl i
       let be := if sw then t.2.2 else t.2.1
       let ga := if sw then t.2.1 else t.2.2
       c ^ 2 * ((t.1 : ℝ) / S8) * M0 + ((be : ℝ) / S8) / c * IA + ((ga : ℝ) / S8) / c * IB) ≤
      (evalPanel2D M0_9 IA_8 IB_8 : ℝ) / S9 := by
  unfold evalPanel2D
  simp only [letNat_eq]
  set swap : Bool := Nat.blt IA_8 IB_8
  set r_sq := if !swap then (if IA_8 > 0 then (IB_8 * (K2 * K2)) / IA_8 else 0)
              else (if IB_8 > 0 then (IA_8 * (K2 * K2)) / IB_8 else 0)
  set idx := min K2 (sqrtNear48 r_sq)
  have hidx : idx < 49 := by unfold idx K2; omega
  rcases hp : prof2DTbl idx with ⟨al8, be8, ga8⟩
  cases hsw : swap
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rcases evalOne_sound al8 be8 ga8 M0_9 IA_8 IB_8 hM0 hIA hIB hM0_le hIA_le hIB_le with ⟨c, hc, hbd⟩
    exact ⟨idx, hidx, false, c, hc, by simpa [hp] using hbd⟩
  · simp only [↓reduceIte]
    rcases evalOne_sound al8 ga8 be8 M0_9 IA_8 IB_8 hM0 hIA hIB hM0_le hIA_le hIB_le with ⟨c, hc, hbd⟩
    exact ⟨idx, hidx, true, c, hc, by simpa [hp] using hbd⟩

/-- Pure `Nat` quadratic panel moment upper bound (zero `Int`, strict `letNat` for fast kernel reduction). -/
def quadPanelHi8Nat (a0Pos a0Neg : ℕ) (a1Neg : Bool) (a1Mag D M0_12 M1_lo12 M1_hi12 M2_12 : ℕ) : ℕ :=
  let a0Ge : Bool := Nat.ble a0Neg a0Pos
  letNat (if a0Ge then a0Pos - a0Neg else a0Neg - a0Pos) fun a0Mag =>
  let sameSign : Bool := a0Ge == !a1Neg
  letNat (a0Mag * a0Mag * M0_12 + a1Mag * a1Mag * M2_12) fun pos =>
  letNat (2 * a0Mag * a1Mag) fun cross =>
  letNat (if sameSign then pos + cross * M1_hi12 else pos - cross * M1_lo12) fun num =>
  letNat (D * D * 10000) fun den =>
  (num + den - 1) / den

lemma quadPanelHi8Nat_sound (a0Pos a0Neg : ℕ) (a1Neg : Bool) (a1Mag D M0_12 M1_lo12 M1_hi12 M2_12 : ℕ)
    {M0 M1 M2r : ℝ} (hD : 0 < D)
    (hM0 : M0 ≤ (M0_12 : ℝ) / 1000000000000)
    (hM1_lo : (M1_lo12 : ℝ) / 1000000000000 ≤ M1)
    (hM1_hi : M1 ≤ (M1_hi12 : ℝ) / 1000000000000)
    (hM2 : M2r ≤ (M2_12 : ℝ) / 1000000000000)
    (hnn : 0 ≤ (((a0Pos : ℝ) - (a0Neg : ℝ)) / D) ^ 2 * M0 +
      2 * (((a0Pos : ℝ) - (a0Neg : ℝ)) / D) * ((if a1Neg then -(a1Mag : ℝ) else (a1Mag : ℝ)) / D) * M1 +
      ((if a1Neg then -(a1Mag : ℝ) else (a1Mag : ℝ)) / D) ^ 2 * M2r) :
    (((a0Pos : ℝ) - (a0Neg : ℝ)) / D) ^ 2 * M0 +
      2 * (((a0Pos : ℝ) - (a0Neg : ℝ)) / D) * ((if a1Neg then -(a1Mag : ℝ) else (a1Mag : ℝ)) / D) * M1 +
      ((if a1Neg then -(a1Mag : ℝ) else (a1Mag : ℝ)) / D) ^ 2 * M2r ≤
    (quadPanelHi8Nat a0Pos a0Neg a1Neg a1Mag D M0_12 M1_lo12 M1_hi12 M2_12 : ℝ) / S8 := by
  unfold quadPanelHi8Nat
  simp only [letNat_eq]
  set a0Ge : Bool := Nat.ble a0Neg a0Pos
  set a0Mag := if a0Ge then a0Pos - a0Neg else a0Neg - a0Pos
  set sameSign : Bool := a0Ge == !a1Neg
  set pos := a0Mag * a0Mag * M0_12 + a1Mag * a1Mag * M2_12
  set cross := 2 * a0Mag * a1Mag
  set num := if sameSign then pos + cross * M1_hi12 else pos - cross * M1_lo12
  set den := D * D * 10000
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hden_pos : 0 < den := by unfold den; positivity
  have hS8_pos : (0 : ℝ) < (S8 : ℝ) := by unfold S8; norm_num
  have ha0_sq : ((a0Pos : ℝ) - (a0Neg : ℝ)) ^ 2 = (a0Mag : ℝ) ^ 2 := by
    by_cases h : a0Neg ≤ a0Pos
    · have hge : a0Ge = true := Nat.ble_eq.mpr h
      simp only [hge, ↓reduceIte, a0Mag]; rw [Nat.cast_sub h]
    · have hge : a0Ge = false := by
        cases hc : a0Ge
        · rfl
        · exfalso; exact h (Nat.ble_eq.mp hc)
      simp only [hge, Bool.false_eq_true, ↓reduceIte, a0Mag]
      rw [Nat.cast_sub (le_of_not_ge h)]; ring
  have ha1_sq : (if a1Neg then -(a1Mag : ℝ) else (a1Mag : ℝ)) ^ 2 = (a1Mag : ℝ) ^ 2 := by
    cases a1Neg <;> simp
  have hprod_eq : 2 * ((a0Pos : ℝ) - (a0Neg : ℝ)) * (if a1Neg then -(a1Mag : ℝ) else (a1Mag : ℝ)) =
      if sameSign then (cross : ℝ) else -(cross : ℝ) := by
    by_cases h : a0Neg ≤ a0Pos
    · have hge : a0Ge = true := Nat.ble_eq.mpr h
      have hmag : (a0Mag : ℝ) = (a0Pos : ℝ) - (a0Neg : ℝ) := by
        simp only [hge, ↓reduceIte, a0Mag]; exact Nat.cast_sub h
      cases a1Neg
      · simp only [hge, Bool.not_false, beq_self_eq_true, ↓reduceIte, sameSign, cross]
        push_cast; rw [hmag]
      · simp only [hge, Bool.not_true, Bool.true_beq, Bool.false_eq_true, ↓reduceIte, sameSign, cross]
        push_cast; rw [hmag]; ring
    · have hge : a0Ge = false := by
        cases hc : a0Ge
        · rfl
        · exfalso; exact h (Nat.ble_eq.mp hc)
      have hmag : (a0Mag : ℝ) = (a0Neg : ℝ) - (a0Pos : ℝ) := by
        simp only [hge, Bool.false_eq_true, ↓reduceIte, a0Mag]; exact Nat.cast_sub (le_of_not_ge h)
      cases a1Neg <;> simp only [hge, Bool.not_false, Bool.not_true, beq_self_eq_true,
        Bool.false_beq, ↓reduceIte, Bool.false_eq_true, sameSign, cross] <;>
        (push_cast; rw [hmag]; ring)
  have hsum : (((a0Pos : ℝ) - (a0Neg : ℝ)) / D) ^ 2 * M0 +
      2 * (((a0Pos : ℝ) - (a0Neg : ℝ)) / D) * ((if a1Neg then -(a1Mag : ℝ) else (a1Mag : ℝ)) / D) * M1 +
      ((if a1Neg then -(a1Mag : ℝ) else (a1Mag : ℝ)) / D) ^ 2 * M2r ≤
      (num : ℝ) / ((D : ℝ) ^ 2 * 1000000000000) := by
    have h0 : (((a0Pos : ℝ) - (a0Neg : ℝ)) / D) ^ 2 * M0 ≤
        ((a0Mag * a0Mag * M0_12 : ℕ) : ℝ) / ((D : ℝ) ^ 2 * 1000000000000) := by
      rw [div_pow, ha0_sq]
      have := mul_le_mul_of_nonneg_left hM0 (div_nonneg (sq_nonneg (a0Mag : ℝ)) (sq_nonneg (D : ℝ)))
      convert this using 1; push_cast; ring
    have h2 : ((if a1Neg then -(a1Mag : ℝ) else (a1Mag : ℝ)) / D) ^ 2 * M2r ≤
        ((a1Mag * a1Mag * M2_12 : ℕ) : ℝ) / ((D : ℝ) ^ 2 * 1000000000000) := by
      rw [div_pow, ha1_sq]
      have := mul_le_mul_of_nonneg_left hM2 (div_nonneg (sq_nonneg (a1Mag : ℝ)) (sq_nonneg (D : ℝ)))
      convert this using 1; push_cast; ring
    have hcross_rew : 2 * (((a0Pos : ℝ) - (a0Neg : ℝ)) / D) * ((if a1Neg then -(a1Mag : ℝ) else (a1Mag : ℝ)) / D) * M1 =
        (2 * ((a0Pos : ℝ) - (a0Neg : ℝ)) * (if a1Neg then -(a1Mag : ℝ) else (a1Mag : ℝ))) * M1 / (D : ℝ) ^ 2 := by ring
    have hD12_pos : (0 : ℝ) < (D : ℝ) ^ 2 * 1000000000000 := by positivity
    cases hs : sameSign
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hprod_eq ⊢
      have h1 : 2 * (((a0Pos : ℝ) - (a0Neg : ℝ)) / D) * ((if a1Neg then -(a1Mag : ℝ) else (a1Mag : ℝ)) / D) * M1 ≤
          -((cross * M1_lo12 : ℕ) : ℝ) / ((D : ℝ) ^ 2 * 1000000000000) := by
        rw [hcross_rew, hprod_eq]
        have hm := mul_le_mul_of_nonpos_left hM1_lo (neg_nonpos.mpr (Nat.cast_nonneg cross))
        have hd := div_le_div_of_nonneg_right hm (sq_nonneg (D : ℝ))
        convert hd using 1; push_cast; ring
      have hcomb : (((a0Pos : ℝ) - (a0Neg : ℝ)) / D) ^ 2 * M0 +
          2 * (((a0Pos : ℝ) - (a0Neg : ℝ)) / D) * ((if a1Neg then -(a1Mag : ℝ) else (a1Mag : ℝ)) / D) * M1 +
          ((if a1Neg then -(a1Mag : ℝ) else (a1Mag : ℝ)) / D) ^ 2 * M2r ≤
          ((pos : ℝ) - ((cross * M1_lo12 : ℕ) : ℝ)) / ((D : ℝ) ^ 2 * 1000000000000) := by
        have hrew : ((a0Mag * a0Mag * M0_12 : ℕ) : ℝ) / ((D : ℝ) ^ 2 * 1000000000000) +
            (-((cross * M1_lo12 : ℕ) : ℝ) / ((D : ℝ) ^ 2 * 1000000000000)) +
            ((a1Mag * a1Mag * M2_12 : ℕ) : ℝ) / ((D : ℝ) ^ 2 * 1000000000000) =
            ((pos : ℝ) - ((cross * M1_lo12 : ℕ) : ℝ)) / ((D : ℝ) ^ 2 * 1000000000000) := by
          unfold pos; push_cast; ring
        linarith only [h0, h1, h2, hrew]
      have hle_pos : cross * M1_lo12 ≤ pos := by
        have hdiv_nn : (0 : ℝ) ≤ ((pos : ℝ) - ((cross * M1_lo12 : ℕ) : ℝ)) / ((D : ℝ) ^ 2 * 1000000000000) :=
          le_trans hnn hcomb
        have hnum_nn : (0 : ℝ) ≤ (pos : ℝ) - ((cross * M1_lo12 : ℕ) : ℝ) := by
          by_contra hlt; push Not at hlt; linarith [div_neg_of_neg_of_pos hlt hD12_pos]
        exact_mod_cast (show ((cross * M1_lo12 : ℕ) : ℝ) ≤ (pos : ℝ) by linarith only [hnum_nn])
      have hnum_cast : (num : ℝ) = (pos : ℝ) - ((cross * M1_lo12 : ℕ) : ℝ) := by
        simp only [num, hs, Bool.false_eq_true, ↓reduceIte]
        exact Nat.cast_sub hle_pos
      rw [hnum_cast]; exact hcomb
    · simp only [hs, ↓reduceIte] at hprod_eq ⊢
      have h1 : 2 * (((a0Pos : ℝ) - (a0Neg : ℝ)) / D) * ((if a1Neg then -(a1Mag : ℝ) else (a1Mag : ℝ)) / D) * M1 ≤
          ((cross * M1_hi12 : ℕ) : ℝ) / ((D : ℝ) ^ 2 * 1000000000000) := by
        rw [hcross_rew, hprod_eq]
        have hm := mul_le_mul_of_nonneg_left hM1_hi (by positivity : (0 : ℝ) ≤ (cross : ℝ))
        have hd := div_le_div_of_nonneg_right hm (sq_nonneg (D : ℝ))
        convert hd using 1; push_cast; ring
      have hnum_cast : (num : ℝ) = (pos : ℝ) + ((cross * M1_hi12 : ℕ) : ℝ) := by
        simp only [num, hs, ↓reduceIte]; push_cast; rfl
      have hrew : ((a0Mag * a0Mag * M0_12 : ℕ) : ℝ) / ((D : ℝ) ^ 2 * 1000000000000) +
          ((cross * M1_hi12 : ℕ) : ℝ) / ((D : ℝ) ^ 2 * 1000000000000) +
          ((a1Mag * a1Mag * M2_12 : ℕ) : ℝ) / ((D : ℝ) ^ 2 * 1000000000000) =
          ((pos : ℝ) + ((cross * M1_hi12 : ℕ) : ℝ)) / ((D : ℝ) ^ 2 * 1000000000000) := by
        unfold pos; push_cast; ring
      rw [hnum_cast]; linarith only [h0, h1, h2, hrew]
  refine le_trans hsum ?_
  have hceil := nat_ceil_div_sound num den hden_pos
  have hrew : (num : ℝ) / ((D : ℝ) ^ 2 * 1000000000000) = ((num : ℝ) / (den : ℝ)) / S8 := by
    unfold den S8; push_cast; ring
  rw [hrew]
  exact div_le_div_of_nonneg_right hceil (le_of_lt hS8_pos)

/-- Pure `Nat` 2D linear-exponential block sum on `[uA, uA + N * h]`. -/
def linExpBlock2D (a0P0 a0N0 da0P da0N : ℕ) (a1Neg : Bool) (a1Mag : ℕ)
    (b0P0 b0N0 db0P db0N : ℕ) (b1Neg : Bool) (b1Mag D : ℕ)
    (M0_9 M0_12 M1_lo12 M1_hi12 M2_12 : ℕ)
    (gNum uAn hn gUden : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | k + 1, j, acc =>
    letNat (quadPanelHi8Nat (a0P0 + j * da0P) (a0N0 + j * da0N) a1Neg a1Mag D M0_12 M1_lo12 M1_hi12 M2_12) fun IA_8 =>
    letNat (quadPanelHi8Nat (b0P0 + j * db0P) (b0N0 + j * db0N) b1Neg b1Mag D M0_12 M1_lo12 M1_hi12 M2_12) fun IB_8 =>
    letNat (evalPanel2D M0_9 IA_8 IB_8) fun p9 =>
    letNat ((gNum * (uAn + j * hn) * S9) / gUden) fun q9 =>
    letNat (expNegHi9 q9) fun e9 =>
    letNat (acc + (e9 * p9 + S9 - 1) / S9) fun acc' =>
    linExpBlock2D a0P0 a0N0 da0P da0N a1Neg a1Mag b0P0 b0N0 db0P db0N b1Neg b1Mag D
      M0_9 M0_12 M1_lo12 M1_hi12 M2_12 gNum uAn hn gUden k (j + 1) acc'

/-- Master soundness lemma for one pure-`Nat` linear-exponential 2D block! -/
lemma linExpBlock2D_sound (a0P0 a0N0 da0P da0N : ℕ) (a1Neg : Bool) (a1Mag : ℕ)
    (b0P0 b0N0 db0P db0N : ℕ) (b1Neg : Bool) (b1Mag D : ℕ)
    (M0_9 M0_12 M1_lo12 M1_hi12 M2_12 : ℕ)
    (gNum uAn hn gUden : ℕ) (gam uA h : ℝ)
    (hD : 0 < D) (hh : 0 ≤ h) (hgam : 0 ≤ gam)
    (Afn Bfn : ℝ → ℝ)
    (hA : ∀ (j : ℕ) (s : ℝ), Afn (uA + (j : ℝ) * h + s) =
      (((a0P0 + j * da0P : ℕ) : ℝ) - ((a0N0 + j * da0N : ℕ) : ℝ)) / D +
      ((if a1Neg then -(a1Mag : ℝ) else (a1Mag : ℝ)) / D) * s)
    (hB : ∀ (j : ℕ) (s : ℝ), Bfn (uA + (j : ℝ) * h + s) =
      (((b0P0 + j * db0P : ℕ) : ℝ) - ((b0N0 + j * db0N : ℕ) : ℝ)) / D +
      ((if b1Neg then -(b1Mag : ℝ) else (b1Mag : ℝ)) / D) * s)
    (hq : ∀ j : ℕ, (((gNum * (uAn + j * hn) * S9) / gUden : ℕ) : ℝ) / S9 ≤ gam * (uA + (j : ℝ) * h))
    (hM0_9 : expMom 0 gam h ≤ (M0_9 : ℝ) / S9)
    (hM0_12 : expMom 0 gam h ≤ (M0_12 : ℝ) / 1000000000000)
    (hM1_lo : (M1_lo12 : ℝ) / 1000000000000 ≤ expMom 1 gam h)
    (hM1_hi : expMom 1 gam h ≤ (M1_hi12 : ℝ) / 1000000000000)
    (hM2_12 : expMom 2 gam h ≤ (M2_12 : ℝ) / 1000000000000) :
    ∀ (N j acc : ℕ),
      (∫ u in (uA + (j : ℝ) * h)..(uA + ((j + N : ℕ) : ℝ) * h),
        Real.exp (-gam * u) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
          ((Afn u) ^ 2 * (Real.cos θ) ^ 2 + (Bfn u) ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3)) +
      (acc : ℝ) / S9 ≤
      (linExpBlock2D a0P0 a0N0 da0P da0N a1Neg a1Mag b0P0 b0N0 db0P db0N b1Neg b1Mag D
        M0_9 M0_12 M1_lo12 M1_hi12 M2_12 gNum uAn hn gUden N j acc : ℝ) / S9 := by
  have hAf_cont : Continuous Afn := by
    have h0 := hA 0
    have heq : Afn = fun u => (((a0P0 : ℝ) - (a0N0 : ℝ)) / D) + ((if a1Neg then -(a1Mag : ℝ) else (a1Mag : ℝ)) / D) * (u - uA) := by
      ext u; have := h0 (u - uA); simp at this; rw [this]
    rw [heq]; fun_prop
  have hBf_cont : Continuous Bfn := by
    have h0 := hB 0
    have heq : Bfn = fun u => (((b0P0 : ℝ) - (b0N0 : ℝ)) / D) + ((if b1Neg then -(b1Mag : ℝ) else (b1Mag : ℝ)) / D) * (u - uA) := by
      ext u; have := h0 (u - uA); simp at this; rw [this]
    rw [heq]; fun_prop
  have hF_cont : Continuous (fun u : ℝ => Real.exp (-gam * u) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
      ((Afn u) ^ 2 * (Real.cos θ) ^ 2 + (Bfn u) ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3)) := by
    refine (by fun_prop : Continuous _).mul ?_
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (f := fun u θ => ((Afn u) ^ 2 * (Real.cos θ) ^ 2 + (Bfn u) ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3)) ?_ 0 (Real.pi / 2)
    exact (((hAf_cont.comp continuous_fst).pow 2 |>.mul ((Real.continuous_cos.comp continuous_snd).pow 2)).add
      ((hBf_cont.comp continuous_fst).pow 2 |>.mul ((Real.continuous_sin.comp continuous_snd).pow 2))).rpow_const
      fun _ => Or.inr (by norm_num)
  have hS9pos : (0 : ℝ) < (S9 : ℝ) := by unfold S9; norm_num
  have hS90 : 0 < S9 := by unfold S9; norm_num
  intro N
  induction N with
  | zero => intro j acc; simp [linExpBlock2D]
  | succ k ih =>
    intro j acc
    simp only [linExpBlock2D, letNat_eq]
    set u0 : ℝ := uA + (j : ℝ) * h
    set u1 : ℝ := uA + ((j + 1 : ℕ) : ℝ) * h
    set uEnd : ℝ := uA + ((j + (k + 1) : ℕ) : ℝ) * h
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (a := u0) (b := u1) (c := uEnd) (hF_cont.intervalIntegrable _ _) (hF_cont.intervalIntegrable _ _)
    have hu1_eq : u1 = u0 + h := by unfold u0 u1; push_cast; ring
    set IA_8 := quadPanelHi8Nat (a0P0 + j * da0P) (a0N0 + j * da0N) a1Neg a1Mag D M0_12 M1_lo12 M1_hi12 M2_12
    set IB_8 := quadPanelHi8Nat (b0P0 + j * db0P) (b0N0 + j * db0N) b1Neg b1Mag D M0_12 M1_lo12 M1_hi12 M2_12
    set p9 := evalPanel2D M0_9 IA_8 IB_8
    set q9 := (gNum * (uAn + j * hn) * S9) / gUden
    set e9 := expNegHi9 q9
    set term9 := (e9 * p9 + S9 - 1) / S9
    have hM0_nn : 0 ≤ expMom 0 gam h := by
      rw [← integral_pow_mul_expPoly4 0 gam h]
      exact intervalIntegral.integral_nonneg hh fun s _ => by simp [le_of_lt (expPoly4_pos _)]
    set a0R : ℝ := (((a0P0 + j * da0P : ℕ) : ℝ) - ((a0N0 + j * da0N : ℕ) : ℝ)) / D
    set a1R : ℝ := (if a1Neg then -(a1Mag : ℝ) else (a1Mag : ℝ)) / D
    set b0R : ℝ := (((b0P0 + j * db0P : ℕ) : ℝ) - ((b0N0 + j * db0N : ℕ) : ℝ)) / D
    set b1R : ℝ := (if b1Neg then -(b1Mag : ℝ) else (b1Mag : ℝ)) / D
    set IA : ℝ := a0R ^ 2 * expMom 0 gam h + 2 * a0R * a1R * expMom 1 gam h + a1R ^ 2 * expMom 2 gam h
    set IB : ℝ := b0R ^ 2 * expMom 0 gam h + 2 * b0R * b1R * expMom 1 gam h + b1R ^ 2 * expMom 2 gam h
    have hIA_eq : (∫ s in (0 : ℝ)..h, (Afn (u0 + s)) ^ 2 * expPoly4 (gam * s)) = IA := by
      have h1 : ∀ s, (Afn (u0 + s)) ^ 2 * expPoly4 (gam * s) =
          a0R ^ 2 * (s ^ 0 * expPoly4 (gam * s)) + 2 * a0R * a1R * (s ^ 1 * expPoly4 (gam * s)) +
          a1R ^ 2 * (s ^ 2 * expPoly4 (gam * s)) := fun s => by rw [hA j s]; unfold a0R a1R; ring
      simp_rw [h1]
      rw [intervalIntegral.integral_add ((by unfold expPoly4; fun_prop : Continuous _).intervalIntegrable _ _)
        ((by unfold expPoly4; fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_add ((by unfold expPoly4; fun_prop : Continuous _).intervalIntegrable _ _)
        ((by unfold expPoly4; fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_pow_mul_expPoly4 0, integral_pow_mul_expPoly4 1, integral_pow_mul_expPoly4 2]
    have hIB_eq : (∫ s in (0 : ℝ)..h, (Bfn (u0 + s)) ^ 2 * expPoly4 (gam * s)) = IB := by
      have h1 : ∀ s, (Bfn (u0 + s)) ^ 2 * expPoly4 (gam * s) =
          b0R ^ 2 * (s ^ 0 * expPoly4 (gam * s)) + 2 * b0R * b1R * (s ^ 1 * expPoly4 (gam * s)) +
          b1R ^ 2 * (s ^ 2 * expPoly4 (gam * s)) := fun s => by rw [hB j s]; unfold b0R b1R; ring
      simp_rw [h1]
      rw [intervalIntegral.integral_add ((by unfold expPoly4; fun_prop : Continuous _).intervalIntegrable _ _)
        ((by unfold expPoly4; fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_add ((by unfold expPoly4; fun_prop : Continuous _).intervalIntegrable _ _)
        ((by unfold expPoly4; fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_pow_mul_expPoly4 0, integral_pow_mul_expPoly4 1, integral_pow_mul_expPoly4 2]
    have hIA_nn : 0 ≤ IA := by
      rw [← hIA_eq]; exact intervalIntegral.integral_nonneg hh fun s _ => mul_nonneg (sq_nonneg _) (le_of_lt (expPoly4_pos _))
    have hIB_nn : 0 ≤ IB := by
      rw [← hIB_eq]; exact intervalIntegral.integral_nonneg hh fun s _ => mul_nonneg (sq_nonneg _) (le_of_lt (expPoly4_pos _))
    have hIA_le : IA ≤ (IA_8 : ℝ) / S8 := quadPanelHi8Nat_sound _ _ _ _ _ _ _ _ _ hD hM0_12 hM1_lo hM1_hi hM2_12 hIA_nn
    have hIB_le : IB ≤ (IB_8 : ℝ) / S8 := quadPanelHi8Nat_sound _ _ _ _ _ _ _ _ _ hD hM0_12 hM1_lo hM1_hi hM2_12 hIB_nn
    rcases evalPanel2D_sound M0_9 IA_8 IB_8 hM0_nn hIA_nn hIB_nn hM0_9 hIA_le hIB_le with
      ⟨idx, hidx, sw, c, hc, hpanel_eval⟩
    have hpanel :
        (∫ u in u0..u1, Real.exp (-gam * u) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
          ((Afn u) ^ 2 * (Real.cos θ) ^ 2 + (Bfn u) ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3)) ≤
        (term9 : ℝ) / S9 := by
      have hshift := intervalIntegral.integral_comp_add_left
        (f := fun u => Real.exp (-gam * u) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
          ((Afn u) ^ 2 * (Real.cos θ) ^ 2 + (Bfn u) ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3))
        u0 (a := (0 : ℝ)) (b := h)
      rw [add_zero] at hshift
      rw [hu1_eq, ← hshift]
      set t := prof2DTbl idx
      set be := if sw then t.2.2 else t.2.1
      set ga := if sw then t.2.1 else t.2.2
      have hpt : ∀ s ∈ Icc (0 : ℝ) h,
          Real.exp (-gam * (u0 + s)) * (∫ θ in (0 : ℝ)..(Real.pi / 2),
            ((Afn (u0 + s)) ^ 2 * (Real.cos θ) ^ 2 + (Bfn (u0 + s)) ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3)) ≤
          Real.exp (-gam * u0) * (expPoly4 (gam * s) *
            (c ^ 2 * ((t.1 : ℝ) / S8) + ((be : ℝ) / S8) / c * (Afn (u0 + s)) ^ 2 +
             ((ga : ℝ) / S8) / c * (Bfn (u0 + s)) ^ 2)) := by
        intro s hs
        have hexp_split : Real.exp (-gam * (u0 + s)) = Real.exp (-gam * u0) * Real.exp (-(gam * s)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp_split, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (Real.exp_pos _))
        have hG := G2_le_prof2DTbl idx hidx sw c (Afn (u0 + s)) (Bfn (u0 + s)) hc
        have hG_nn : 0 ≤ ∫ θ in (0 : ℝ)..(Real.pi / 2),
            ((Afn (u0 + s)) ^ 2 * (Real.cos θ) ^ 2 + (Bfn (u0 + s)) ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3) :=
          intervalIntegral.integral_nonneg (by positivity) fun θ _ => Real.rpow_nonneg (by positivity) _
        have he4 : Real.exp (-(gam * s)) ≤ expPoly4 (gam * s) := exp_neg_le_expPoly4 (mul_nonneg hgam hs.1)
        refine mul_le_mul he4 ?_ hG_nn (le_of_lt (expPoly4_pos _))
        simpa only [t, be, ga, mul_div_assoc] using hG
      have hmono := intervalIntegral.integral_mono_on hh
        ((hF_cont.comp (continuous_const.add continuous_id)).intervalIntegrable (μ := volume) _ _)
        ((show Continuous (fun s => Real.exp (-gam * u0) * (expPoly4 (gam * s) *
            (c ^ 2 * ((t.1 : ℝ) / S8) + ((be : ℝ) / S8) / c * (Afn (u0 + s)) ^ 2 +
             ((ga : ℝ) / S8) / c * (Bfn (u0 + s)) ^ 2))) from
          continuous_const.mul ((by unfold expPoly4; fun_prop : Continuous (fun s => expPoly4 (gam * s))).mul
            ((continuous_const.add (continuous_const.mul ((hAf_cont.comp (continuous_const.add continuous_id)).pow 2))).add
              (continuous_const.mul ((hBf_cont.comp (continuous_const.add continuous_id)).pow 2))))).intervalIntegrable (μ := volume) _ _)
        hpt
      have heval_rhs :
          (∫ s in (0 : ℝ)..h, Real.exp (-gam * u0) * (expPoly4 (gam * s) *
            (c ^ 2 * ((t.1 : ℝ) / S8) + ((be : ℝ) / S8) / c * (Afn (u0 + s)) ^ 2 +
             ((ga : ℝ) / S8) / c * (Bfn (u0 + s)) ^ 2))) =
          Real.exp (-gam * u0) *
            (c ^ 2 * ((t.1 : ℝ) / S8) * expMom 0 gam h +
             ((be : ℝ) / S8) / c * IA + ((ga : ℝ) / S8) / c * IB) := by
        rw [intervalIntegral.integral_const_mul]
        congr 1
        have hrew : ∀ s, expPoly4 (gam * s) *
            (c ^ 2 * ((t.1 : ℝ) / S8) + ((be : ℝ) / S8) / c * (Afn (u0 + s)) ^ 2 +
             ((ga : ℝ) / S8) / c * (Bfn (u0 + s)) ^ 2) =
            (c ^ 2 * ((t.1 : ℝ) / S8)) * (s ^ 0 * expPoly4 (gam * s)) +
            (((be : ℝ) / S8) / c) * ((Afn (u0 + s)) ^ 2 * expPoly4 (gam * s)) +
            (((ga : ℝ) / S8) / c) * ((Bfn (u0 + s)) ^ 2 * expPoly4 (gam * s)) := fun s => by ring
        simp_rw [hrew]
        have hi0 : IntervalIntegrable (fun s => (c ^ 2 * ((t.1 : ℝ) / S8)) * (s ^ 0 * expPoly4 (gam * s))) volume 0 h :=
          (by unfold expPoly4; fun_prop : Continuous _).intervalIntegrable _ _
        have hi1 : IntervalIntegrable (fun s => (((be : ℝ) / S8) / c) * ((Afn (u0 + s)) ^ 2 * expPoly4 (gam * s))) volume 0 h :=
          (continuous_const.mul (((hAf_cont.comp (continuous_const.add continuous_id)).pow 2).mul
            (by unfold expPoly4; fun_prop : Continuous _))).intervalIntegrable _ _
        have hi2 : IntervalIntegrable (fun s => (((ga : ℝ) / S8) / c) * ((Bfn (u0 + s)) ^ 2 * expPoly4 (gam * s))) volume 0 h :=
          (continuous_const.mul (((hBf_cont.comp (continuous_const.add continuous_id)).pow 2).mul
            (by unfold expPoly4; fun_prop : Continuous _))).intervalIntegrable _ _
        rw [intervalIntegral.integral_add (hi0.add hi1) hi2, intervalIntegral.integral_add hi0 hi1,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          integral_pow_mul_expPoly4 0, hIA_eq, hIB_eq]
      rw [heval_rhs] at hmono
      have he9 : Real.exp (-gam * u0) ≤ (e9 : ℝ) / S9 := by
        have : -gam * u0 = -(gam * u0) := by ring
        rw [this]; exact exp_neg_le_expNegHi9 (hq j)
      have hmul := mul_le_mul he9 hpanel_eval (by positivity) (by positivity)
      have hceil := nat_ceil_div_sound (e9 * p9) S9 hS90
      have hfin : ((e9 : ℝ) / S9) * ((p9 : ℝ) / S9) ≤ (term9 : ℝ) / S9 := by
        calc ((e9 : ℝ) / S9) * ((p9 : ℝ) / S9)
            = ((e9 * p9 : ℕ) : ℝ) / S9 / S9 := by push_cast; ring
          _ ≤ (term9 : ℝ) / S9 := div_le_div_of_nonneg_right hceil (le_of_lt hS9pos)
      exact le_trans hmono (le_trans hmul hfin)
    have hih := ih (j + 1) (acc + term9)
    have hadd_eq : j + 1 + k = j + (k + 1) := by omega
    rw [hadd_eq] at hih
    have hacc_split : ((acc + term9 : ℕ) : ℝ) / S9 = (acc : ℝ) / S9 + (term9 : ℝ) / S9 := by
      rw [Nat.cast_add, add_div]
    rw [hacc_split] at hih
    rw [← hsplit]
    linarith

/-- Closed-form exponential-quadratic tail integral:
`∫_U^∞ exp(-γ u) u² du = exp(-γ U) * (U² / γ + 2 U / γ² + 2 / γ³)` for `γ > 0`. -/
lemma integral_Ioi_exp_neg_mul_sq {gam U : ℝ} (hgam : 0 < gam) :
    IntegrableOn (fun u : ℝ => Real.exp (-gam * u) * u ^ 2) (Ioi U) volume ∧
    (∫ u in Ioi U, Real.exp (-gam * u) * u ^ 2) =
      Real.exp (-gam * U) * (U ^ 2 / gam + 2 * U / gam ^ 2 + 2 / gam ^ 3) := by
  set F : ℝ → ℝ := fun u => -Real.exp (-gam * u) * (u ^ 2 / gam + 2 * u / gam ^ 2 + 2 / gam ^ 3)
  have hd : ∀ u ∈ Ici U, HasDerivAt F (Real.exp (-gam * u) * u ^ 2) u := by
    intro u _
    have h1 := (((hasDerivAt_id' u).const_mul (-gam)).exp).fun_neg
    have h2 := ((((hasDerivAt_id' u).fun_pow 2).div_const gam).fun_add
      (((hasDerivAt_id' u).const_mul 2).div_const (gam ^ 2))).fun_add (hasDerivAt_const u (2 / gam ^ 3))
    convert h1.fun_mul h2 using 1
    have hne : gam ≠ 0 := ne_of_gt hgam
    field_simp; ring
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => (gam * u) ^ 2 * Real.exp (-(gam * u))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp (tendsto_id.const_mul_atTop hgam)
    have h2 : Tendsto (fun u : ℝ => (gam * u) ^ 1 * Real.exp (-(gam * u))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.const_mul_atTop hgam)
    have h3 : Tendsto (fun u : ℝ => Real.exp (-(gam * u))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hgam))
    have hrew : F = fun u =>
        -(1 / gam ^ 3) * ((gam * u) ^ 2 * Real.exp (-(gam * u))) -
        (2 / gam ^ 3) * ((gam * u) ^ 1 * Real.exp (-(gam * u))) -
        (2 / gam ^ 3) * Real.exp (-(gam * u)) := by
      ext u; unfold F
      have hne : gam ≠ 0 := ne_of_gt hgam
      have he : -gam * u = -(gam * u) := by ring
      rw [he]; field_simp; ring
    rw [hrew]
    have hlim' := ((h1.const_mul (-(1 / gam ^ 3))).sub (h2.const_mul (2 / gam ^ 3))).sub (h3.const_mul (2 / gam ^ 3))
    have hzero : -(1 / gam ^ 3) * 0 - 2 / gam ^ 3 * 0 - 2 / gam ^ 3 * 0 = (0 : ℝ) := by ring
    rw [hzero] at hlim'
    exact hlim'
  have hint : IntegrableOn (fun u : ℝ => Real.exp (-gam * u) * u ^ 2) (Ioi U) volume :=
    integrableOn_Ioi_deriv_of_nonneg ((by unfold F; fun_prop : Continuous F).continuousOn U (by simp))
      (fun u hu => hd u (le_of_lt hu)) (fun u _ => mul_nonneg (le_of_lt (Real.exp_pos _)) (sq_nonneg u)) hlim
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim
  exact ⟨hint, by simp only [zero_sub, F, neg_mul, neg_neg] at hval; simpa only [neg_mul] using hval⟩

/-- Generic exponential tail bound for `(A(u)² cos²θ + B(u)² sin²θ)^(2/3)` on `(U, ∞)`
whenever `U ≥ 1` and `A(u)² + B(u)² ≤ Ksq * u²` for all `u > U`. -/
lemma tail2D_le_of_sq_bound {gam U Ksq : ℝ} (hgam : 0 < gam) (hU : 1 ≤ U) (hKsq : 0 ≤ Ksq)
    {Afn Bfn : ℝ → ℝ} (hAf : Continuous Afn) (hBf : Continuous Bfn)
    (hAB : ∀ u > U, (Afn u) ^ 2 + (Bfn u) ^ 2 ≤ Ksq * u ^ 2) :
    IntegrableOn (fun u : ℝ => Real.exp (-gam * u) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
      ((Afn u) ^ 2 * (Real.cos θ) ^ 2 + (Bfn u) ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3)) (Ioi U) volume ∧
    (∫ u in Ioi U, Real.exp (-gam * u) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
      ((Afn u) ^ 2 * (Real.cos θ) ^ 2 + (Bfn u) ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3)) ≤
      (Real.pi / 2) * (Ksq ^ ((2 : ℝ) / 3)) *
      Real.exp (-gam * U) * (U ^ 2 / gam + 2 * U / gam ^ 2 + 2 / gam ^ 3) := by
  have hpt : ∀ u ∈ Ioi U,
      Real.exp (-gam * u) * (∫ θ in (0 : ℝ)..(Real.pi / 2),
        ((Afn u) ^ 2 * (Real.cos θ) ^ 2 + (Bfn u) ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3)) ≤
      ((Real.pi / 2) * Ksq ^ ((2 : ℝ) / 3)) * (Real.exp (-gam * u) * u ^ 2) := by
    intro u hu
    have hu1 : 1 ≤ u := le_trans hU (le_of_lt hu)
    have hu0 : 0 ≤ u := by linarith
    have hin : ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2),
        ((Afn u) ^ 2 * (Real.cos θ) ^ 2 + (Bfn u) ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3) ≤
        Ksq ^ ((2 : ℝ) / 3) * u ^ 2 := by
      intro θ _
      have h1 : (Afn u) ^ 2 * (Real.cos θ) ^ 2 + (Bfn u) ^ 2 * (Real.sin θ) ^ 2 ≤ Ksq * u ^ 2 := by
        have hc1 : (Real.cos θ) ^ 2 ≤ 1 := Real.cos_sq_le_one θ
        have hs1 : (Real.sin θ) ^ 2 ≤ 1 := Real.sin_sq_le_one θ
        nlinarith [sq_nonneg (Afn u), sq_nonneg (Bfn u), hAB u hu]
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 2 / 3)
      rw [Real.mul_rpow hKsq (sq_nonneg u)] at h2
      have hu43 : (u ^ 2) ^ ((2 : ℝ) / 3) ≤ u ^ 2 := by
        have hsq1 : 1 ≤ u ^ 2 := by nlinarith
        calc (u ^ 2) ^ ((2 : ℝ) / 3) ≤ (u ^ 2) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hsq1 (by norm_num)
          _ = u ^ 2 := Real.rpow_one _
      exact le_trans h2 (mul_le_mul_of_nonneg_left hu43 (Real.rpow_nonneg hKsq _))
    have hcont_th : Continuous (fun θ : ℝ => ((Afn u) ^ 2 * (Real.cos θ) ^ 2 + (Bfn u) ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3)) :=
      ((by fun_prop : Continuous _).rpow_const fun _ => Or.inr (by norm_num))
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (by positivity : (0 : ℝ) ≤ Real.pi / 2)
      (hcont_th.intervalIntegrable _ _) intervalIntegrable_const hin
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono (le_of_lt (Real.exp_pos (-gam * u)))
    linarith [show Real.exp (-gam * u) * (Real.pi / 2 * (Ksq ^ ((2 : ℝ) / 3) * u ^ 2)) =
      (Real.pi / 2 * Ksq ^ ((2 : ℝ) / 3)) * (Real.exp (-gam * u) * u ^ 2) by ring]
  rcases integral_Ioi_exp_neg_mul_sq (U := U) hgam with ⟨hint_sq, hval_sq⟩
  have hcont_u : Continuous (fun u : ℝ => Real.exp (-gam * u) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
      ((Afn u) ^ 2 * (Real.cos θ) ^ 2 + (Bfn u) ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3)) := by
    refine (by fun_prop : Continuous _).mul ?_
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (f := fun u θ => ((Afn u) ^ 2 * (Real.cos θ) ^ 2 + (Bfn u) ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3)) ?_ 0 (Real.pi / 2)
    exact (((hAf.comp continuous_fst).pow 2 |>.mul ((Real.continuous_cos.comp continuous_snd).pow 2)).add
      ((hBf.comp continuous_fst).pow 2 |>.mul ((Real.continuous_sin.comp continuous_snd).pow 2))).rpow_const
      fun _ => Or.inr (by norm_num)
  have hint_lhs : IntegrableOn (fun u : ℝ => Real.exp (-gam * u) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
      ((Afn u) ^ 2 * (Real.cos θ) ^ 2 + (Bfn u) ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3)) (Ioi U) volume := by
    refine (hint_sq.const_mul ((Real.pi / 2) * Ksq ^ ((2 : ℝ) / 3))).mono' hcont_u.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_
    have hnn : 0 ≤ Real.exp (-gam * u) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        ((Afn u) ^ 2 * (Real.cos θ) ^ 2 + (Bfn u) ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3) :=
      mul_nonneg (le_of_lt (Real.exp_pos _)) (intervalIntegral.integral_nonneg (by positivity) fun _ _ => Real.rpow_nonneg (by positivity) _)
    rw [Real.norm_of_nonneg hnn]; exact hpt u hu
  refine ⟨hint_lhs, ?_⟩
  have hmono := setIntegral_mono_on hint_lhs (hint_sq.const_mul _) measurableSet_Ioi hpt
  rw [integral_const_mul, hval_sq] at hmono
  linarith [show Real.pi / 2 * Ksq ^ ((2 : ℝ) / 3) * (Real.exp (-gam * U) * (U ^ 2 / gam + 2 * U / gam ^ 2 + 2 / gam ^ 3)) =
    Real.pi / 2 * Ksq ^ ((2 : ℝ) / 3) * Real.exp (-gam * U) * (U ^ 2 / gam + 2 * U / gam ^ 2 + 2 / gam ^ 3) by ring]

end GlenStokesIceLaw.NumCert
