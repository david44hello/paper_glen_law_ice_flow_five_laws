-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import GlenStokesIceLaw.Proofs.NumCert_2D_Core

@[expose] public section

/-!
# Kernel-Certified 3D Axisymmetric Rumple Trial Integral Enclosure (Law 2B)

Proves the non-elementary 3D hemispherical basal-rumple trial integral upper bound in
Theorem 2 Claim 2 directly inside Lean's kernel (`decide +kernel`, zero custom axioms,
pure kernel reduction):
- `law2_rumple_opt_lt`:
  `∫_0^∞ ∫_0^{π/2} rumpleOptIntegrandU 1.667 u θ dθ du < 18.230`.

Substituting `t = cos θ ∈ [0, 1]` eliminates all trigonometric functions from the 3D angular
integral, yielding exact rational polynomial moments on each of `M3 = 256` uniform bins.
-/

open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace GlenStokesIceLaw.NumCert

def M3 : ℕ := 256
def K3 : ℕ := 48

/-- Build one 3D angular profile `(al8, be8, ga8)` (in scale `S8`) by folding `M3 = 256` exact
polynomial bins on `t ∈ [0, 1]`. -/
def buildProf3DLoop (An Bn : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, al9, be9, ga9 => ((al9 + 9) / 10, (be9 + 9) / 10, (ga9 + 9) / 10)
  | k + 1, al9, be9, ga9 =>
    letNat (3 * k * k + 3 * k + 1) fun num2 =>
    letNat (3 * M3 * M3 - num2) fun num0 =>
    letNat (max1 (natCbrt ((3 * An * An * num2 + 4 * Bn * Bn * num0) * 551895))) fun akQ =>
    letNat (al9 + (akQ * akQ + 30 * M3 - 1) / (30 * M3)) fun al9' =>
    letNat (be9 + (num2 * 1562500000000 + 1572864 * akQ - 1) / (1572864 * akQ)) fun be9' =>
    letNat (ga9 + (num0 * 3125000000000 + 2359296 * akQ - 1) / (2359296 * akQ)) fun ga9' =>
    buildProf3DLoop An Bn k al9' be9' ga9'

def buildProf3D (idx : ℕ) : ℕ × ℕ × ℕ :=
  letNat (if idx ≤ K3 then K3 else idx - (K3 + 1)) fun An =>
  letNat (if idx ≤ K3 then idx else K3) fun Bn =>
  buildProf3DLoop An Bn M3 0 0 0

/-- Exact polynomial change-of-variables identity for the 3D angular integral:
`∫_0^{π/2} sin θ ((3/4) A² cos²θ + B² sin²θ)^(2/3) dθ = ∫_0^1 ((3/4) A² t² + B² (1 - t²))^(2/3) dt`. -/
lemma G3_eq_poly_integral (A B : ℝ) :
    (∫ θ in (0 : ℝ)..(Real.pi / 2),
      Real.sin θ * ((3 / 4 : ℝ) * A ^ 2 * (Real.cos θ) ^ 2 + B ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3)) =
    ∫ t in (0 : ℝ)..1, ((3 / 4 : ℝ) * A ^ 2 * t ^ 2 + B ^ 2 * (1 - t ^ 2)) ^ ((2 : ℝ) / 3) := by
  have h1 : ∀ θ, Real.sin θ * ((3 / 4 : ℝ) * A ^ 2 * (Real.cos θ) ^ 2 + B ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3) =
      -((fun t : ℝ => ((3 / 4 : ℝ) * A ^ 2 * t ^ 2 + B ^ 2 * (1 - t ^ 2)) ^ ((2 : ℝ) / 3)) (Real.cos θ) * (-Real.sin θ)) := by
    intro θ
    have hs : (Real.sin θ) ^ 2 = 1 - (Real.cos θ) ^ 2 := Real.sin_sq θ
    rw [hs]; ring
  simp_rw [h1, intervalIntegral.integral_neg]
  have hcont : Continuous (fun t : ℝ => ((3 / 4 : ℝ) * A ^ 2 * t ^ 2 + B ^ 2 * (1 - t ^ 2)) ^ ((2 : ℝ) / 3)) :=
    ((by fun_prop : Continuous _).rpow_const fun _ => Or.inr (by norm_num))
  have hcov := intervalIntegral.integral_comp_mul_deriv (a := (0 : ℝ)) (b := Real.pi / 2)
    (f := Real.cos) (f' := fun θ => -Real.sin θ)
    (g := fun t : ℝ => ((3 / 4 : ℝ) * A ^ 2 * t ^ 2 + B ^ 2 * (1 - t ^ 2)) ^ ((2 : ℝ) / 3))
    (fun θ _ => Real.hasDerivAt_cos θ)
    (by fun_prop : Continuous (fun θ => -Real.sin θ)).continuousOn
    hcont
  rw [Real.cos_zero, Real.cos_pi_div_two] at hcov
  dsimp only [Function.comp_def] at hcov
  rw [hcov, intervalIntegral.integral_symm, neg_neg]

/-- Soundness of one 3D polynomial bin `[k/256, (k+1)/256]`. -/
lemma G3_bin_sound {k akQ : ℕ} (hk : k < M3) (hak : 0 < akQ) (c A B : ℝ) (hc : 0 < c) :
    let num2 := 3 * k * k + 3 * k + 1
    let num0 := 3 * M3 * M3 - num2
    (∫ t in ((k : ℝ) / M3)..(((k + 1 : ℕ) : ℝ) / M3),
      ((3 / 4 : ℝ) * A ^ 2 * t ^ 2 + B ^ 2 * (1 - t ^ 2)) ^ ((2 : ℝ) / 3)) ≤
    c ^ 2 * (((akQ * akQ + 30 * M3 - 1) / (30 * M3) : ℕ) : ℝ) / S9 +
    (((num2 * 1562500000000 + 1572864 * akQ - 1) / (1572864 * akQ) : ℕ) : ℝ) / S9 / c * A ^ 2 +
    (((num0 * 3125000000000 + 2359296 * akQ - 1) / (2359296 * akQ) : ℕ) : ℝ) / S9 / c * B ^ 2 := by
  intro num2 num0
  set t0 : ℝ := (k : ℝ) / M3
  set t1 : ℝ := ((k + 1 : ℕ) : ℝ) / M3
  have ht01 : t0 ≤ t1 := by
    unfold t0 t1; exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (by unfold M3; norm_num)
  have ht1_le1 : t1 ≤ 1 := by
    unfold t1; rw [div_le_one (by unfold M3; norm_num)]; exact_mod_cast Nat.succ_le_of_lt hk
  set ak : ℝ := (akQ : ℝ) / Qak
  have hak_pos : 0 < ak := by unfold ak Qak; positivity
  have hcak_pos : 0 < c * ak := mul_pos hc hak_pos
  have hpt : ∀ t ∈ Icc t0 t1,
      ((3 / 4 : ℝ) * A ^ 2 * t ^ 2 + B ^ 2 * (1 - t ^ 2)) ^ ((2 : ℝ) / 3) ≤
      (c * ak) ^ 2 / 3 + (2 / (3 * (c * ak))) * ((3 / 4 : ℝ) * A ^ 2 * t ^ 2 + B ^ 2 * (1 - t ^ 2)) := by
    intro t ht
    have hnn : 0 ≤ (3 / 4 : ℝ) * A ^ 2 * t ^ 2 + B ^ 2 * (1 - t ^ 2) := by
      have ht2 : t ^ 2 ≤ 1 := by
        have h0 : 0 ≤ t := le_trans (by unfold t0; positivity) ht.1
        have h1 : t ≤ 1 := le_trans ht.2 ht1_le1
        nlinarith
      nlinarith [sq_nonneg A, sq_nonneg B, sq_nonneg t]
    exact rpow_two_thirds_le_tangent hnn hcak_pos
  have hcont_lhs : Continuous (fun t : ℝ => ((3 / 4 : ℝ) * A ^ 2 * t ^ 2 + B ^ 2 * (1 - t ^ 2)) ^ ((2 : ℝ) / 3)) :=
    ((by fun_prop : Continuous _).rpow_const fun _ => Or.inr (by norm_num))
  have hmono := intervalIntegral.integral_mono_on (μ := volume) ht01 (hcont_lhs.intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _) hpt
  have hI2 : (∫ t in t0..t1, t ^ 2) = (num2 : ℝ) / (3 * (M3 : ℝ) ^ 3) := by
    rw [integral_pow]; unfold t0 t1 num2; push_cast; ring
  have hI0 : (∫ t in t0..t1, (1 - t ^ 2)) = (num0 : ℝ) / (3 * (M3 : ℝ) ^ 3) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul, mul_one, hI2]
    have hnum_le : num2 ≤ 3 * M3 * M3 := by
      have hk' : k ≤ 255 := by unfold M3 at hk; omega
      have hkk : 3 * k * k ≤ 3 * 255 * 255 := by
        rw [Nat.mul_assoc, Nat.mul_assoc]
        exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul hk' hk')
      unfold num2 M3; omega
    have hsub : (num0 : ℝ) = 3 * (M3 : ℝ) * (M3 : ℝ) - (num2 : ℝ) := by
      unfold num0; rw [Nat.cast_sub hnum_le]; push_cast; ring
    rw [hsub]; unfold t0 t1 M3; push_cast; ring
  have hrhs_eval :
      (∫ t in t0..t1, ((c * ak) ^ 2 / 3 + (2 / (3 * (c * ak))) * ((3 / 4 : ℝ) * A ^ 2 * t ^ 2 + B ^ 2 * (1 - t ^ 2)))) =
      (1 / (M3 : ℝ)) * ((c * ak) ^ 2 / 3) +
      (2 / (3 * (c * ak))) * ((3 / 4 : ℝ) * A ^ 2) * ((num2 : ℝ) / (3 * (M3 : ℝ) ^ 3)) +
      (2 / (3 * (c * ak))) * B ^ 2 * ((num0 : ℝ) / (3 * (M3 : ℝ) ^ 3)) := by
    rw [intervalIntegral.integral_add intervalIntegrable_const ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hI2, hI0]
    have hdt : t1 - t0 = 1 / (M3 : ℝ) := by unfold t0 t1; push_cast; ring
    rw [hdt]; ring
  rw [hrhs_eval] at hmono
  have hS9pos : (0 : ℝ) < (S9 : ℝ) := by unfold S9; norm_num
  have h1 : (1 / (M3 : ℝ)) * ((c * ak) ^ 2 / 3) ≤
      c ^ 2 * (((akQ * akQ + 30 * M3 - 1) / (30 * M3) : ℕ) : ℝ) / S9 := by
    have hceil := nat_ceil_div_sound (akQ * akQ) (30 * M3) (by unfold M3; norm_num)
    have hcore : (1 / (M3 : ℝ)) * (ak ^ 2 / 3) ≤ (((akQ * akQ + 30 * M3 - 1) / (30 * M3) : ℕ) : ℝ) / S9 := by
      calc (1 / (M3 : ℝ)) * (ak ^ 2 / 3)
          = ((akQ * akQ : ℕ) : ℝ) / ((30 * M3 : ℕ) : ℝ) / S9 := by unfold ak Qak S9 M3; push_cast; ring
        _ ≤ (((akQ * akQ + 30 * M3 - 1) / (30 * M3) : ℕ) : ℝ) / S9 :=
            div_le_div_of_nonneg_right hceil (le_of_lt hS9pos)
    have hmul := mul_le_mul_of_nonneg_left hcore (sq_nonneg c)
    convert hmul using 1 <;> ring
  have h2 : (2 / (3 * (c * ak))) * ((3 / 4 : ℝ) * A ^ 2) * ((num2 : ℝ) / (3 * (M3 : ℝ) ^ 3)) ≤
      (((num2 * 1562500000000 + 1572864 * akQ - 1) / (1572864 * akQ) : ℕ) : ℝ) / S9 / c * A ^ 2 := by
    have hceil := nat_ceil_div_sound (num2 * 1562500000000) (1572864 * akQ) (by positivity)
    have hcore : (2 / (3 * ak)) * (3 / 4 : ℝ) * ((num2 : ℝ) / (3 * (M3 : ℝ) ^ 3)) ≤
        (((num2 * 1562500000000 + 1572864 * akQ - 1) / (1572864 * akQ) : ℕ) : ℝ) / S9 := by
      calc (2 / (3 * ak)) * (3 / 4 : ℝ) * ((num2 : ℝ) / (3 * (M3 : ℝ) ^ 3))
          = ((num2 * 1562500000000 : ℕ) : ℝ) / ((1572864 * akQ : ℕ) : ℝ) / S9 := by
            have hakne : (akQ : ℝ) ≠ 0 := by positivity
            unfold ak Qak M3 S9; push_cast; field_simp; ring
        _ ≤ (((num2 * 1562500000000 + 1572864 * akQ - 1) / (1572864 * akQ) : ℕ) : ℝ) / S9 :=
            div_le_div_of_nonneg_right hceil (le_of_lt hS9pos)
    have hmul := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcore (le_of_lt hc)) (sq_nonneg A)
    have hrew : (2 / (3 * (c * ak))) * ((3 / 4 : ℝ) * A ^ 2) * ((num2 : ℝ) / (3 * (M3 : ℝ) ^ 3)) =
        ((2 / (3 * ak)) * (3 / 4 : ℝ) * ((num2 : ℝ) / (3 * (M3 : ℝ) ^ 3))) / c * A ^ 2 := by ring
    rw [hrew]; exact hmul
  have h3 : (2 / (3 * (c * ak))) * B ^ 2 * ((num0 : ℝ) / (3 * (M3 : ℝ) ^ 3)) ≤
      (((num0 * 3125000000000 + 2359296 * akQ - 1) / (2359296 * akQ) : ℕ) : ℝ) / S9 / c * B ^ 2 := by
    have hceil := nat_ceil_div_sound (num0 * 3125000000000) (2359296 * akQ) (by positivity)
    have hcore : (2 / (3 * ak)) * ((num0 : ℝ) / (3 * (M3 : ℝ) ^ 3)) ≤
        (((num0 * 3125000000000 + 2359296 * akQ - 1) / (2359296 * akQ) : ℕ) : ℝ) / S9 := by
      calc (2 / (3 * ak)) * ((num0 : ℝ) / (3 * (M3 : ℝ) ^ 3))
          = ((num0 * 3125000000000 : ℕ) : ℝ) / ((2359296 * akQ : ℕ) : ℝ) / S9 := by
            have hakne : (akQ : ℝ) ≠ 0 := by positivity
            unfold ak Qak M3 S9; push_cast; field_simp; ring
        _ ≤ (((num0 * 3125000000000 + 2359296 * akQ - 1) / (2359296 * akQ) : ℕ) : ℝ) / S9 :=
            div_le_div_of_nonneg_right hceil (le_of_lt hS9pos)
    have hmul := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcore (le_of_lt hc)) (sq_nonneg B)
    have hrew : (2 / (3 * (c * ak))) * B ^ 2 * ((num0 : ℝ) / (3 * (M3 : ℝ) ^ 3)) =
        ((2 / (3 * ak)) * ((num0 : ℝ) / (3 * (M3 : ℝ) ^ 3))) / c * B ^ 2 := by ring
    rw [hrew]; exact hmul
  linarith

lemma buildProf3DLoop_sound (An Bn : ℕ) (c A B : ℝ) (hc : 0 < c) :
    ∀ (k al9 be9 ga9 : ℕ), k ≤ M3 →
      (∫ t in (0 : ℝ)..((k : ℝ) / M3), ((3 / 4 : ℝ) * A ^ 2 * t ^ 2 + B ^ 2 * (1 - t ^ 2)) ^ ((2 : ℝ) / 3)) +
        c ^ 2 * (al9 : ℝ) / S9 + (be9 : ℝ) / S9 / c * A ^ 2 + (ga9 : ℝ) / S9 / c * B ^ 2 ≤
      c ^ 2 * ((buildProf3DLoop An Bn k al9 be9 ga9).1 : ℝ) / S8 +
        ((buildProf3DLoop An Bn k al9 be9 ga9).2.1 : ℝ) / S8 / c * A ^ 2 +
        ((buildProf3DLoop An Bn k al9 be9 ga9).2.2 : ℝ) / S8 / c * B ^ 2 := by
  intro k
  induction k with
  | zero =>
    intro al9 be9 ga9 _
    simp only [Nat.cast_zero, zero_div, intervalIntegral.integral_same, zero_add, buildProf3DLoop]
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
  | succ m ih =>
    intro al9 be9 ga9 hm
    simp only [buildProf3DLoop, letNat_eq]
    set num2 := 3 * m * m + 3 * m + 1
    set num0 := 3 * M3 * M3 - num2
    set w := 3 * An * An * num2 + 4 * Bn * Bn * num0
    set akQ := max1 (natCbrt (w * 551895))
    set alB := (akQ * akQ + 30 * M3 - 1) / (30 * M3)
    set beB := (num2 * 1562500000000 + 1572864 * akQ - 1) / (1572864 * akQ)
    set gaB := (num0 * 3125000000000 + 2359296 * akQ - 1) / (2359296 * akQ)
    have hbin := G3_bin_sound (k := m) (akQ := akQ) (by omega) (max1_pos _) c A B hc
    have hih := ih (al9 + alB) (be9 + beB) (ga9 + gaB) (by omega)
    have hcont : Continuous (fun t : ℝ => ((3 / 4 : ℝ) * A ^ 2 * t ^ 2 + B ^ 2 * (1 - t ^ 2)) ^ ((2 : ℝ) / 3)) :=
      ((by fun_prop : Continuous _).rpow_const fun _ => Or.inr (by norm_num))
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (a := (0 : ℝ)) (b := (m : ℝ) / M3) (c := ((m + 1 : ℕ) : ℝ) / M3)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
    push_cast at hih
    have hadd_al : c ^ 2 * ((al9 : ℝ) + (alB : ℝ)) / S9 = c ^ 2 * (al9 : ℝ) / S9 + c ^ 2 * (alB : ℝ) / S9 := by ring
    have hadd_be : ((be9 : ℝ) + (beB : ℝ)) / S9 / c * A ^ 2 = (be9 : ℝ) / S9 / c * A ^ 2 + (beB : ℝ) / S9 / c * A ^ 2 := by ring
    have hadd_ga : ((ga9 : ℝ) + (gaB : ℝ)) / S9 / c * B ^ 2 = (ga9 : ℝ) / S9 / c * B ^ 2 + (gaB : ℝ) / S9 / c * B ^ 2 := by ring
    linarith

theorem G3_le_buildProf3D (idx : ℕ) (c A B : ℝ) (hc : 0 < c) :
    (∫ θ in (0 : ℝ)..(Real.pi / 2),
      Real.sin θ * ((3 / 4 : ℝ) * A ^ 2 * (Real.cos θ) ^ 2 + B ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3)) ≤
    c ^ 2 * ((buildProf3D idx).1 : ℝ) / S8 +
    ((buildProf3D idx).2.1 : ℝ) / S8 / c * A ^ 2 +
    ((buildProf3D idx).2.2 : ℝ) / S8 / c * B ^ 2 := by
  rw [G3_eq_poly_integral]
  unfold buildProf3D
  simp only [letNat_eq]
  have h := buildProf3DLoop_sound (if idx ≤ K3 then K3 else idx - (K3 + 1)) (if idx ≤ K3 then idx else K3)
    c A B hc M3 0 0 0 (le_refl _)
  have h1 : ((M3 : ℝ) / (M3 : ℝ)) = 1 := div_self (by unfold M3; norm_num)
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, add_zero] at h
  rw [h1] at h
  exact h

/-- Pre-verified 97-entry 3D angular profile table (`O(1)` lookup inside `decide +kernel`). -/
def prof3DTbl (i : ℕ) : ℕ × ℕ × ℕ :=
  if i < 48 then
    if i < 24 then
      if i < 12 then
        if i < 6 then
          if i < 3 then
            (if i < 1 then (11792717, 23585230, 170234191) else (if i < 2 then (11814135, 23566716, 141270845) else (11872300, 23520254, 129105660)))
          else
            (if i < 4 then (11962310, 23452937, 120691627) else (if i < 5 then (12080944, 23369221, 114103099) else (12225717, 23272367, 108639610)))
        else
          if i < 9 then
            (if i < 7 then (12394670, 23164827, 103954919) else (if i < 8 then (12586147, 23048581, 99847290) else (12798705, 22925247, 96189121)))
          else
            (if i < 10 then (13031078, 22796174, 92892172) else (if i < 11 then (13282156, 22662460, 89893964) else (13550999, 22525002, 87146634)))
      else
        if i < 18 then
          if i < 15 then
            (if i < 13 then (13836664, 22384630, 84614093) else (if i < 14 then (14138376, 22242005, 82267238) else (14455331, 22097685, 80083942)))
          else
            (if i < 16 then (14786971, 21952126, 78044054) else (if i < 17 then (15132606, 21805796, 76132076) else (15491713, 21659022, 74334581)))
        else
          if i < 21 then
            (if i < 19 then (15863737, 21512128, 72640368) else (if i < 20 then (16248204, 21365362, 71039762) else (16644694, 21218933, 69524207)))
          else
            (if i < 22 then (17052739, 21073085, 68086383) else (if i < 23 then (17472003, 20927934, 66719811) else (17902062, 20783660, 65418898)))
    else
      if i < 36 then
        if i < 30 then
          if i < 27 then
            (if i < 25 then (18342614, 20640367, 64178480) else (if i < 26 then (18793351, 20498136, 62994086) else (19253909, 20357089, 61861780)))
          else
            (if i < 28 then (19724088, 20217276, 60777709) else (if i < 29 then (20203521, 20078779, 59738845) else (20692022, 19941636, 58742049)))
        else
          if i < 33 then
            (if i < 31 then (21189323, 19805899, 57784671) else (if i < 32 then (21695216, 19671590, 56864230) else (22209465, 19538743, 55978510)))
          else
            (if i < 34 then (22731890, 19407378, 55125394) else (if i < 35 then (23262316, 19277501, 54302984) else (23800568, 19149132, 53509501)))
      else
        if i < 42 then
          if i < 39 then
            (if i < 37 then (24346890, 19022294, 52742577) else (if i < 38 then (24900191, 18897007, 52002389) else (25460432, 18773235, 51287304)))
          else
            (if i < 40 then (26027775, 18650958, 50595514) else (if i < 41 then (26602194, 18530172, 49925646) else (27183590, 18410770, 49276706)))
        else
          if i < 45 then
            (if i < 43 then (27770232, 18293543, 48648712) else (if i < 44 then (28365110, 18177016, 48038513) else (28966149, 18062161, 47446515)))
          else
            (if i < 46 then (29573531, 17948762, 46871760) else (if i < 47 then (30186925, 17836814, 46313688) else (30806259, 17726287, 45771516)))
  else
    if i < 72 then
      if i < 60 then
        if i < 54 then
          if i < 51 then
            (if i < 49 then (31431549, 17617166, 45244409) else (if i < 50 then (24639791, 27469972, 49278427) else (24643752, 27410691, 49274479)))
          else
            (if i < 52 then (24655586, 27252450, 49262814) else (if i < 53 then (24675250, 27033174, 49243760) else (24702513, 26782097, 49217846)))
        else
          if i < 57 then
            (if i < 55 then (24737202, 26515315, 49185515) else (if i < 56 then (24779149, 26241245, 49147178) else (24828279, 25964082, 49103140)))
          else
            (if i < 58 then (24884288, 25686633, 49053916) else (if i < 59 then (24947131, 25410299, 48999746) else (25016591, 25136326, 48941028)))
      else
        if i < 66 then
          if i < 63 then
            (if i < 61 then (25092553, 24865302, 48878041) else (if i < 62 then (25174827, 24597801, 48811130) else (25263336, 24334155, 48740507)))
          else
            (if i < 64 then (25357875, 24074658, 48666500) else (if i < 65 then (25458340, 23819482, 48589326) else (25564604, 23568706, 48509217)))
        else
          if i < 69 then
            (if i < 67 then (25676544, 23322371, 48426390) else (if i < 68 then (25794013, 23080587, 48341064) else (25916915, 22843286, 48253413)))
          else
            (if i < 70 then (26045123, 22610435, 48163637) else (if i < 71 then (26178579, 22382029, 48071845) else (26317115, 22157995, 47978260)))
    else
      if i < 84 then
        if i < 78 then
          if i < 75 then
            (if i < 73 then (26460660, 21938299, 47882989) else (if i < 74 then (26609094, 21722841, 47786201) else (26762323, 21511603, 47688006)))
          else
            (if i < 76 then (26920301, 21304441, 47588495) else (if i < 77 then (27082897, 21101305, 47487815) else (27249978, 20902124, 47386115)))
        else
          if i < 81 then
            (if i < 79 then (27421582, 20706733, 47283394) else (if i < 80 then (27597487, 20515168, 47179848) else (27777700, 20327252, 47075508)))
          else
            (if i < 82 then (27962145, 20142927, 46970448) else (if i < 83 then (28150741, 19962109, 46864747) else (28343379, 19784737, 46758507)))
      else
        if i < 90 then
          if i < 87 then
            (if i < 85 then (28539999, 19610685, 46651805) else (if i < 86 then (28740607, 19439863, 46544635) else (28945022, 19272260, 46437138)))
          else
            (if i < 88 then (29153247, 19107734, 46329336) else (if i < 89 then (29365257, 18946214, 46221243) else (29580886, 18787666, 46112988)))
        else
          if i < 93 then
            (if i < 91 then (29800196, 18631943, 46004546) else (if i < 92 then (30022970, 18479113, 45896022) else (30249271, 18329008, 45787404)))
          else
            (if i < 95 then (if i < 94 then (30479042, 18181549, 45678746) else (30712214, 18036706, 45570073)) else (if i < 96 then (30948722, 17894405, 45461435) else (31188520, 17754582, 45352865)))

def checkProf3DRange (lo : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    match buildProf3D (lo + k), prof3DTbl (lo + k) with
    | (a, b, g), (ta, tb, tg) => (a ≤ ta && b ≤ tb && g ≤ tg) && checkProf3DRange lo k

lemma checkProf3DRange_0 : checkProf3DRange 0 25 = true := by decide +kernel
lemma checkProf3DRange_1 : checkProf3DRange 25 25 = true := by decide +kernel
lemma checkProf3DRange_2 : checkProf3DRange 50 25 = true := by decide +kernel
lemma checkProf3DRange_3 : checkProf3DRange 75 22 = true := by decide +kernel

lemma checkProf3DRange_sound (lo n : ℕ) (h : checkProf3DRange lo n = true) :
    ∀ j, lo ≤ j → j < lo + n →
      let p := buildProf3D j
      let t := prof3DTbl j
      p.1 ≤ t.1 ∧ p.2.1 ≤ t.2.1 ∧ p.2.2 ≤ t.2.2 := by
  induction n with
  | zero => intro j h1 h2; omega
  | succ m ih =>
    intro j h1 h2
    unfold checkProf3DRange at h
    rcases hp : buildProf3D (lo + m) with ⟨a, b, g⟩
    rcases ht : prof3DTbl (lo + m) with ⟨ta, tb, tg⟩
    rw [hp, ht] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hjm : j = lo + m
    · subst hjm; simp only [hp, ht]; exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩
    · exact ih h.2 j h1 (by omega)

lemma prof3DTbl_ge_build (i : ℕ) (hi : i < 97) :
    let p := buildProf3D i
    let t := prof3DTbl i
    p.1 ≤ t.1 ∧ p.2.1 ≤ t.2.1 ∧ p.2.2 ≤ t.2.2 := by
  by_cases h0 : i < 25
  · exact checkProf3DRange_sound 0 25 checkProf3DRange_0 i (by omega) (by omega)
  · by_cases h1 : i < 50
    · exact checkProf3DRange_sound 25 25 checkProf3DRange_1 i (by omega) (by omega)
    · by_cases h2 : i < 75
      · exact checkProf3DRange_sound 50 25 checkProf3DRange_2 i (by omega) (by omega)
      · exact checkProf3DRange_sound 75 22 checkProf3DRange_3 i (by omega) (by omega)

theorem G3_le_prof3DTbl (i : ℕ) (hi : i < 97) (c A B : ℝ) (hc : 0 < c) :
    let t := prof3DTbl i
    (∫ θ in (0 : ℝ)..(Real.pi / 2),
      Real.sin θ * ((3 / 4 : ℝ) * A ^ 2 * (Real.cos θ) ^ 2 + B ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3)) ≤
    c ^ 2 * (t.1 : ℝ) / S8 + (t.2.1 : ℝ) / S8 / c * A ^ 2 + (t.2.2 : ℝ) / S8 / c * B ^ 2 := by
  rcases prof3DTbl_ge_build i hi with ⟨h1, h2, h3⟩
  have hS8 : (0 : ℝ) < (S8 : ℝ) := by unfold S8; norm_num
  have h1R : ((buildProf3D i).1 : ℝ) ≤ ((prof3DTbl i).1 : ℝ) := by exact_mod_cast h1
  have h2R : ((buildProf3D i).2.1 : ℝ) ≤ ((prof3DTbl i).2.1 : ℝ) := by exact_mod_cast h2
  have h3R : ((buildProf3D i).2.2 : ℝ) ≤ ((prof3DTbl i).2.2 : ℝ) := by exact_mod_cast h3
  have hG := G3_le_buildProf3D i c A B hc
  have ha : c ^ 2 * ((buildProf3D i).1 : ℝ) / S8 ≤ c ^ 2 * ((prof3DTbl i).1 : ℝ) / S8 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1R (sq_nonneg c)) (le_of_lt hS8)
  have hb : ((buildProf3D i).2.1 : ℝ) / S8 / c * A ^ 2 ≤ ((prof3DTbl i).2.1 : ℝ) / S8 / c * A ^ 2 :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h2R (le_of_lt hS8)) (le_of_lt hc)) (sq_nonneg A)
  have hg : ((buildProf3D i).2.2 : ℝ) / S8 / c * B ^ 2 ≤ ((prof3DTbl i).2.2 : ℝ) / S8 / c * B ^ 2 :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h3R (le_of_lt hS8)) (le_of_lt hc)) (sq_nonneg B)
  linarith

def evalPanel3D (M0_9 IA_8 IB_8 : ℕ) : ℕ :=
  letNat (
    if IA_8 ≥ IB_8 then
      letNat (if IA_8 > 0 then (IB_8 * (K3 * K3)) / IA_8 else 0) fun r_sq =>
      min K3 (sqrtNear48 r_sq)
    else
      letNat (if IB_8 > 0 then (IA_8 * (K3 * K3)) / IB_8 else 0) fun r_sq =>
      letNat (sqrtNear48 r_sq) fun j =>
      if j ≥ K3 then K3 else K3 + 1 + j) fun idx =>
  match prof3DTbl idx with
  | (al8, be8, ga8) => evalOne al8 be8 ga8 M0_9 IA_8 IB_8

lemma evalPanel3D_sound (M0_9 IA_8 IB_8 : ℕ) {M0 IA IB : ℝ}
    (hM0 : 0 ≤ M0) (hIA : 0 ≤ IA) (hIB : 0 ≤ IB)
    (hM0_le : M0 ≤ (M0_9 : ℝ) / S9) (hIA_le : IA ≤ (IA_8 : ℝ) / S8) (hIB_le : IB ≤ (IB_8 : ℝ) / S8) :
    ∃ i < 97, ∃ c : ℝ, 0 < c ∧
      (let t := prof3DTbl i
       c ^ 2 * ((t.1 : ℝ) / S8) * M0 + ((t.2.1 : ℝ) / S8) / c * IA + ((t.2.2 : ℝ) / S8) / c * IB) ≤
      (evalPanel3D M0_9 IA_8 IB_8 : ℝ) / S9 := by
  unfold evalPanel3D
  simp only [letNat_eq]
  set idx : ℕ :=
    if IA_8 ≥ IB_8 then
      let r_sq := if IA_8 > 0 then (IB_8 * (K3 * K3)) / IA_8 else 0
      min K3 (sqrtNear48 r_sq)
    else
      let r_sq := if IB_8 > 0 then (IA_8 * (K3 * K3)) / IB_8 else 0
      let j := sqrtNear48 r_sq
      if j ≥ K3 then K3 else K3 + 1 + j
  have hlt : idx < 97 := by unfold idx K3; dsimp only; split_ifs <;> omega
  rcases hp : prof3DTbl idx with ⟨al8, be8, ga8⟩
  rcases evalOne_sound al8 be8 ga8 M0_9 IA_8 IB_8 hM0 hIA hIB hM0_le hIA_le hIB_le with ⟨c, hc, hbd⟩
  exact ⟨idx, hlt, c, hc, by simpa [hp] using hbd⟩

def linExpBlock3D (a0P0 a0N0 da0P da0N : ℕ) (a1Neg : Bool) (a1Mag : ℕ)
    (b0P0 b0N0 db0P db0N : ℕ) (b1Neg : Bool) (b1Mag D : ℕ)
    (M0_9 M0_12 M1_lo12 M1_hi12 M2_12 : ℕ)
    (gNum uAn hn gUden : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | k + 1, j, acc =>
    letNat (quadPanelHi8Nat (a0P0 + j * da0P) (a0N0 + j * da0N) a1Neg a1Mag D M0_12 M1_lo12 M1_hi12 M2_12) fun IA_8 =>
    letNat (quadPanelHi8Nat (b0P0 + j * db0P) (b0N0 + j * db0N) b1Neg b1Mag D M0_12 M1_lo12 M1_hi12 M2_12) fun IB_8 =>
    letNat (evalPanel3D M0_9 IA_8 IB_8) fun p9 =>
    letNat ((gNum * (uAn + j * hn) * S9) / gUden) fun q9 =>
    letNat (expNegHi9 q9) fun e9 =>
    letNat (acc + (e9 * p9 + S9 - 1) / S9) fun acc' =>
    linExpBlock3D a0P0 a0N0 da0P da0N a1Neg a1Mag b0P0 b0N0 db0P db0N b1Neg b1Mag D
      M0_9 M0_12 M1_lo12 M1_hi12 M2_12 gNum uAn hn gUden k (j + 1) acc'

lemma linExpBlock3D_sound (a0P0 a0N0 da0P da0N : ℕ) (a1Neg : Bool) (a1Mag : ℕ)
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
          Real.sin θ * ((3 / 4 : ℝ) * (Afn u) ^ 2 * (Real.cos θ) ^ 2 + (Bfn u) ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3)) +
      (acc : ℝ) / S9 ≤
      (linExpBlock3D a0P0 a0N0 da0P da0N a1Neg a1Mag b0P0 b0N0 db0P db0N b1Neg b1Mag D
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
      Real.sin θ * ((3 / 4 : ℝ) * (Afn u) ^ 2 * (Real.cos θ) ^ 2 + (Bfn u) ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3)) := by
    refine (by fun_prop : Continuous _).mul ?_
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (f := fun u θ => Real.sin θ * ((3 / 4 : ℝ) * (Afn u) ^ 2 * (Real.cos θ) ^ 2 + (Bfn u) ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3)) ?_ 0 (Real.pi / 2)
    refine (Real.continuous_sin.comp continuous_snd).mul ?_
    exact (((continuous_const.mul ((hAf_cont.comp continuous_fst).pow 2)).mul ((Real.continuous_cos.comp continuous_snd).pow 2)).add
      (((hBf_cont.comp continuous_fst).pow 2).mul ((Real.continuous_sin.comp continuous_snd).pow 2))).rpow_const
      fun _ => Or.inr (by norm_num)
  have hS9pos : (0 : ℝ) < (S9 : ℝ) := by unfold S9; norm_num
  have hS90 : 0 < S9 := by unfold S9; norm_num
  intro N
  induction N with
  | zero => intro j acc; simp [linExpBlock3D]
  | succ k ih =>
    intro j acc
    simp only [linExpBlock3D, letNat_eq]
    set u0 : ℝ := uA + (j : ℝ) * h
    set u1 : ℝ := uA + ((j + 1 : ℕ) : ℝ) * h
    set uEnd : ℝ := uA + ((j + (k + 1) : ℕ) : ℝ) * h
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (a := u0) (b := u1) (c := uEnd) (hF_cont.intervalIntegrable _ _) (hF_cont.intervalIntegrable _ _)
    have hu1_eq : u1 = u0 + h := by unfold u0 u1; push_cast; ring
    set IA_8 := quadPanelHi8Nat (a0P0 + j * da0P) (a0N0 + j * da0N) a1Neg a1Mag D M0_12 M1_lo12 M1_hi12 M2_12
    set IB_8 := quadPanelHi8Nat (b0P0 + j * db0P) (b0N0 + j * db0N) b1Neg b1Mag D M0_12 M1_lo12 M1_hi12 M2_12
    set p9 := evalPanel3D M0_9 IA_8 IB_8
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
    rcases evalPanel3D_sound M0_9 IA_8 IB_8 hM0_nn hIA_nn hIB_nn hM0_9 hIA_le hIB_le with
      ⟨idx, hidx, c, hc, hpanel_eval⟩
    have hpanel :
        (∫ u in u0..u1, Real.exp (-gam * u) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
          Real.sin θ * ((3 / 4 : ℝ) * (Afn u) ^ 2 * (Real.cos θ) ^ 2 + (Bfn u) ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3)) ≤
        (term9 : ℝ) / S9 := by
      have hshift := intervalIntegral.integral_comp_add_left
        (f := fun u => Real.exp (-gam * u) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
          Real.sin θ * ((3 / 4 : ℝ) * (Afn u) ^ 2 * (Real.cos θ) ^ 2 + (Bfn u) ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3))
        u0 (a := (0 : ℝ)) (b := h)
      rw [add_zero] at hshift
      rw [hu1_eq, ← hshift]
      set t := prof3DTbl idx
      have hpt : ∀ s ∈ Icc (0 : ℝ) h,
          Real.exp (-gam * (u0 + s)) * (∫ θ in (0 : ℝ)..(Real.pi / 2),
            Real.sin θ * ((3 / 4 : ℝ) * (Afn (u0 + s)) ^ 2 * (Real.cos θ) ^ 2 +
              (Bfn (u0 + s)) ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3)) ≤
          Real.exp (-gam * u0) * (expPoly4 (gam * s) *
            (c ^ 2 * ((t.1 : ℝ) / S8) + ((t.2.1 : ℝ) / S8) / c * (Afn (u0 + s)) ^ 2 +
             ((t.2.2 : ℝ) / S8) / c * (Bfn (u0 + s)) ^ 2)) := by
        intro s hs
        have hexp_split : Real.exp (-gam * (u0 + s)) = Real.exp (-gam * u0) * Real.exp (-(gam * s)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp_split, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (Real.exp_pos _))
        have hG := G3_le_prof3DTbl idx hidx c (Afn (u0 + s)) (Bfn (u0 + s)) hc
        have hG_nn : 0 ≤ ∫ θ in (0 : ℝ)..(Real.pi / 2),
            Real.sin θ * ((3 / 4 : ℝ) * (Afn (u0 + s)) ^ 2 * (Real.cos θ) ^ 2 +
              (Bfn (u0 + s)) ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3) :=
          intervalIntegral.integral_nonneg (by positivity) fun θ hθ =>
            mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (le_trans hθ.2 (by linarith [Real.pi_pos])))
              (Real.rpow_nonneg (by positivity) _)
        have he4 : Real.exp (-(gam * s)) ≤ expPoly4 (gam * s) := exp_neg_le_expPoly4 (mul_nonneg hgam hs.1)
        refine mul_le_mul he4 ?_ hG_nn (le_of_lt (expPoly4_pos _))
        simpa only [t, mul_div_assoc] using hG
      have hmono := intervalIntegral.integral_mono_on (μ := volume) hh
        ((hF_cont.comp (continuous_const.add continuous_id)).intervalIntegrable (μ := volume) _ _)
        ((show Continuous (fun s => Real.exp (-gam * u0) * (expPoly4 (gam * s) *
            (c ^ 2 * ((t.1 : ℝ) / S8) + ((t.2.1 : ℝ) / S8) / c * (Afn (u0 + s)) ^ 2 +
             ((t.2.2 : ℝ) / S8) / c * (Bfn (u0 + s)) ^ 2))) from
          continuous_const.mul ((by unfold expPoly4; fun_prop : Continuous (fun s => expPoly4 (gam * s))).mul
            ((continuous_const.add (continuous_const.mul ((hAf_cont.comp (continuous_const.add continuous_id)).pow 2))).add
              (continuous_const.mul ((hBf_cont.comp (continuous_const.add continuous_id)).pow 2))))).intervalIntegrable (μ := volume) _ _)
        hpt
      have heval_rhs :
          (∫ s in (0 : ℝ)..h, Real.exp (-gam * u0) * (expPoly4 (gam * s) *
            (c ^ 2 * ((t.1 : ℝ) / S8) + ((t.2.1 : ℝ) / S8) / c * (Afn (u0 + s)) ^ 2 +
             ((t.2.2 : ℝ) / S8) / c * (Bfn (u0 + s)) ^ 2))) =
          Real.exp (-gam * u0) *
            (c ^ 2 * ((t.1 : ℝ) / S8) * expMom 0 gam h +
             ((t.2.1 : ℝ) / S8) / c * IA + ((t.2.2 : ℝ) / S8) / c * IB) := by
        rw [intervalIntegral.integral_const_mul]
        congr 1
        have hrew : ∀ s, expPoly4 (gam * s) *
            (c ^ 2 * ((t.1 : ℝ) / S8) + ((t.2.1 : ℝ) / S8) / c * (Afn (u0 + s)) ^ 2 +
             ((t.2.2 : ℝ) / S8) / c * (Bfn (u0 + s)) ^ 2) =
            (c ^ 2 * ((t.1 : ℝ) / S8)) * (s ^ 0 * expPoly4 (gam * s)) +
            (((t.2.1 : ℝ) / S8) / c) * ((Afn (u0 + s)) ^ 2 * expPoly4 (gam * s)) +
            (((t.2.2 : ℝ) / S8) / c) * ((Bfn (u0 + s)) ^ 2 * expPoly4 (gam * s)) := fun s => by ring
        simp_rw [hrew]
        have hi0 : IntervalIntegrable (fun s => (c ^ 2 * ((t.1 : ℝ) / S8)) * (s ^ 0 * expPoly4 (gam * s))) volume 0 h :=
          (by unfold expPoly4; fun_prop : Continuous _).intervalIntegrable _ _
        have hi1 : IntervalIntegrable (fun s => (((t.2.1 : ℝ) / S8) / c) * ((Afn (u0 + s)) ^ 2 * expPoly4 (gam * s))) volume 0 h :=
          (continuous_const.mul (((hAf_cont.comp (continuous_const.add continuous_id)).pow 2).mul
            (by unfold expPoly4; fun_prop : Continuous _))).intervalIntegrable _ _
        have hi2 : IntervalIntegrable (fun s => (((t.2.2 : ℝ) / S8) / c) * ((Bfn (u0 + s)) ^ 2 * expPoly4 (gam * s))) volume 0 h :=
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

lemma rumpleOptTot9_cert :
    4000 * PI_HI9 * ((linExpBlock3D
      0 0 0 53787556000 true 32272533600000
      8068133400000 0 0 35862852963 true 21517711777800 2400000000000
      1662199 1662198744 1383925 1383926 1538
      2417 0 1 450000 600 0 0 +
      linExpBlock3D
      0 5378755600000 0 53787556000 true 5378755600000
      1344688900000 3586285296300 0 35862852963 true 3586285296300 400000000000
      9840584 9840583742 48938648 48938649 325380
      2417 100 1 75000 600 0 0) + 1000) < 18230 * S9 * S9 := by
  decide +kernel

private lemma strip_zero_acc3D {a b a' b' : ℝ} {f : ℝ → ℝ} {tot : ℕ}
    (ha : a = a') (hb : b = b')
    (h : (∫ x in a..b, f x) + ((0 : ℕ) : ℝ) / S9 ≤ (tot : ℝ) / S9) :
    (∫ x in a'..b', f x) ≤ (tot : ℝ) / S9 := by
  rw [ha, hb, Nat.cast_zero, zero_div, add_zero] at h
  exact h

private lemma combine_rumpleOpt {I1 I2 It : ℝ} {b1 b2 : ℕ}
    (h1 : I1 ≤ (b1 : ℝ) / S9) (h2 : I2 ≤ (b2 : ℝ) / S9) (ht : It ≤ 1000 / (S9 : ℝ))
    (hnn : 0 ≤ I1 + I2 + It)
    (hcert : 4000 * PI_HI9 * ((b1 + b2) + 1000) < 18230 * S9 * S9) :
    (4 * Real.pi) * (I1 + I2 + It) < (18230 : ℝ) / 1000 := by
  have hsum_le : I1 + I2 + It ≤ (((b1 : ℝ) + (b2 : ℝ)) + 1000) / (S9 : ℝ) := by
    have hS9pos : (0 : ℝ) < (S9 : ℝ) := by unfold S9; norm_num
    linarith [show (b1 : ℝ) / (S9 : ℝ) + (b2 : ℝ) / (S9 : ℝ) + 1000 / (S9 : ℝ) =
      (((b1 : ℝ) + (b2 : ℝ)) + 1000) / (S9 : ℝ) by ring]
  have h4pi : 4 * Real.pi ≤ 4 * ((PI_HI9 : ℝ) / S9) := mul_le_mul_of_nonneg_left pi_le_hi9 (by norm_num)
  have hmul := mul_le_mul h4pi hsum_le hnn (by unfold PI_HI9 S9; positivity)
  have hcertR : (4000 : ℝ) * (PI_HI9 : ℝ) * (((b1 : ℝ) + (b2 : ℝ)) + 1000) < 18230 * (S9 : ℝ) * (S9 : ℝ) := by
    exact_mod_cast hcert
  have hfin : (4 * ((PI_HI9 : ℝ) / S9)) * ((((b1 : ℝ) + (b2 : ℝ)) + 1000) / (S9 : ℝ)) < 18230 / 1000 := by
    have hS9pos : (0 : ℝ) < (S9 : ℝ) := by unfold S9; norm_num
    rw [show (4 * ((PI_HI9 : ℝ) / S9)) * ((((b1 : ℝ) + (b2 : ℝ)) + 1000) / S9) =
        (4 * (PI_HI9 : ℝ) * (((b1 : ℝ) + (b2 : ℝ)) + 1000)) / ((S9 : ℝ) * (S9 : ℝ)) by ring]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  exact lt_of_le_of_lt hmul hfin

/-- Kernel-certified proof of Theorem 2 Claim 2 optimized `n = 3` hemispherical rumple upper bound:
`C_{3,+}(3) ≤ ∫_0^∞ ∫_0^{π/2} rumpleOptIntegrandU 1.667 u θ dθ du < 18.230`. -/
theorem law2_rumple_opt_lt :
    (∫ u in Ioi (0 : ℝ), ∫ θ in (0 : ℝ)..(Real.pi / 2),
      rumpleOptIntegrandU (1667 / 1000) u θ) < (18230 : ℝ) / 1000 := by
  set gam : ℝ := 2417 / 750
  set Afn : ℝ → ℝ := fun u => -(13446889 / 1000000 : ℝ) * u
  set Bfn : ℝ → ℝ := fun u => (13446889 / 4000000 : ℝ) - (35862852963 / 4000000000 : ℝ) * u
  set G : ℝ → ℝ := fun u => Real.exp (-gam * u) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
    Real.sin θ * ((3 / 4 : ℝ) * (Afn u) ^ 2 * (Real.cos θ) ^ 2 + (Bfn u) ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3)
  have hrew : ∀ u, (∫ θ in (0 : ℝ)..(Real.pi / 2), rumpleOptIntegrandU (1667 / 1000) u θ) =
      (4 * Real.pi) * G u := by
    intro u; dsimp only [rumpleOptIntegrandU, G, gam, Afn, Bfn]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hg : -(1 + 4 / 3 * (1667 / 1000 : ℝ)) * u = -(2417 / 750) * u := by ring
    have hA : (2 - (1667 / 1000 : ℝ) * (1667 / 1000 + 2) * u) - 2 * (1 + (1667 / 1000 + 2) * u) =
        -(13446889 / 1000000) * u := by ring
    have hB : (1 / 2 : ℝ) * (-(1 / 2) * (-2 * (1667 / 1000 + 1) - 1667 / 1000 * (1667 / 1000 + 2) +
        1667 / 1000 * (1667 / 1000 + 1) * (1667 / 1000 + 2) * u) +
        (2 - 1667 / 1000 * (1667 / 1000 + 2) * u) - (1 + (1667 / 1000 + 2) * u)) =
        13446889 / 4000000 - 35862852963 / 4000000000 * u := by ring
    rw [hg, hA, hB]; ring
  simp_rw [hrew, integral_const_mul]
  -- Tail: (7, ∞)
  have hG_cont : Continuous G := by
    unfold G
    refine (by fun_prop : Continuous _).mul ?_
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (f := fun u θ => Real.sin θ * ((3 / 4 : ℝ) * (Afn u) ^ 2 * (Real.cos θ) ^ 2 + (Bfn u) ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3)) ?_ 0 (Real.pi / 2)
    refine (Real.continuous_sin.comp continuous_snd).mul ?_
    exact (((continuous_const.mul ((by unfold Afn; fun_prop : Continuous _).pow 2)).mul ((Real.continuous_cos.comp continuous_snd).pow 2)).add
      (((by unfold Bfn; fun_prop : Continuous _).pow 2).mul ((Real.continuous_sin.comp continuous_snd).pow 2))).rpow_const
      fun _ => Or.inr (by norm_num)
  rcases integral_Ioi_exp_neg_mul_sq (gam := gam) (U := 7) (by unfold gam; norm_num) with ⟨hint_sq, hval_sq⟩
  have htail_pt : ∀ u ∈ Ioi (7 : ℝ), G u ≤ (40 : ℝ) * (Real.exp (-gam * u) * u ^ 2) := by
    intro u hu
    have hu7 : 7 < u := hu
    have hAB : (3 / 4 : ℝ) * (Afn u) ^ 2 + (Bfn u) ^ 2 ≤ 225 * u ^ 2 := by
      unfold Afn Bfn; nlinarith
    have h225 : (225 : ℝ) ^ ((2 : ℝ) / 3) ≤ 40 := by
      have h3 : ((225 : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) ≤ 40 ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h3
    have hin : ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2),
        Real.sin θ * ((3 / 4 : ℝ) * (Afn u) ^ 2 * (Real.cos θ) ^ 2 + (Bfn u) ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3) ≤
        Real.sin θ * (40 * u ^ 2) := by
      intro θ hθ
      have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (le_trans hθ.2 (by linarith [Real.pi_pos]))
      refine mul_le_mul_of_nonneg_left ?_ hsin_nn
      have h1 : (3 / 4 : ℝ) * (Afn u) ^ 2 * (Real.cos θ) ^ 2 + (Bfn u) ^ 2 * (Real.sin θ) ^ 2 ≤ 225 * u ^ 2 := by
        have hc1 := Real.cos_sq_le_one θ; have hs1 := Real.sin_sq_le_one θ
        nlinarith [sq_nonneg (Afn u), sq_nonneg (Bfn u)]
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 2 / 3)
      rw [Real.mul_rpow (by norm_num) (sq_nonneg u)] at h2
      have hu43 : (u ^ 2) ^ ((2 : ℝ) / 3) ≤ u ^ 2 := by
        have hsq1 : 1 ≤ u ^ 2 := by nlinarith
        calc (u ^ 2) ^ ((2 : ℝ) / 3) ≤ (u ^ 2) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hsq1 (by norm_num)
          _ = u ^ 2 := Real.rpow_one _
      exact le_trans h2 (mul_le_mul h225 hu43 (Real.rpow_nonneg (sq_nonneg u) _) (by norm_num))
    have hcont_th : Continuous (fun θ : ℝ => Real.sin θ * ((3 / 4 : ℝ) * (Afn u) ^ 2 * (Real.cos θ) ^ 2 +
        (Bfn u) ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3)) :=
      Real.continuous_sin.mul ((by fun_prop : Continuous _).rpow_const fun _ => Or.inr (by norm_num))
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (by positivity : (0 : ℝ) ≤ Real.pi / 2)
      (hcont_th.intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _) hin
    rw [intervalIntegral.integral_mul_const, integral_sin, Real.cos_zero, Real.cos_pi_div_two] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono (le_of_lt (Real.exp_pos (-gam * u)))
    unfold G; linarith [show Real.exp (-gam * u) * ((1 - 0) * (40 * u ^ 2)) = 40 * (Real.exp (-gam * u) * u ^ 2) by ring]
  have hint_tail : IntegrableOn G (Ioi (7 : ℝ)) volume := by
    refine (hint_sq.const_mul 40).mono' hG_cont.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_
    have hnn : 0 ≤ G u := mul_nonneg (le_of_lt (Real.exp_pos _))
      (intervalIntegral.integral_nonneg (by positivity) fun θ hθ =>
        mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (le_trans hθ.2 (by linarith [Real.pi_pos])))
          (Real.rpow_nonneg (by positivity) _))
    rw [Real.norm_of_nonneg hnn]; exact htail_pt u hu
  have htail_num : (∫ u in Ioi (7 : ℝ), G u) ≤ 1000 / (S9 : ℝ) := by
    have hmono := setIntegral_mono_on hint_tail (hint_sq.const_mul 40) measurableSet_Ioi htail_pt
    rw [integral_const_mul, hval_sq] at hmono
    have heU : Real.exp (-gam * 7) ≤ (1 : ℝ) / S9 := by
      have h1 : -gam * 7 ≤ -(22 : ℝ) := by unfold gam; norm_num
      have h2 := le_trans (Real.exp_le_exp.mpr h1) (exp_neg_nat_le_expNegIntHi9 22)
      simpa [expNegIntHi9] using h2
    have hpoly : (7 : ℝ) ^ 2 / gam + 2 * 7 / gam ^ 2 + 2 / gam ^ 3 ≤ 25 := by unfold gam; norm_num
    have h2 := mul_le_mul heU hpoly (by unfold gam; positivity) (by unfold S9; positivity)
    have hS9pos : (0 : ℝ) < (S9 : ℝ) := by unfold S9; norm_num
    linarith [show (40 : ℝ) * ((1 : ℝ) / (S9 : ℝ) * 25) = 1000 / (S9 : ℝ) by ring]
  have hu_split : (∫ u in Ioi (0 : ℝ), G u) =
      (∫ u in (0 : ℝ)..1, G u) + (∫ u in (1 : ℝ)..7, G u) + (∫ u in Ioi (7 : ℝ), G u) := by
    have hu1 : Ioi (0 : ℝ) = Ioc (0 : ℝ) 7 ∪ Ioi (7 : ℝ) := (Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
    have hu2 : Ioc (0 : ℝ) 7 = Ioc (0 : ℝ) 1 ∪ Ioc (1 : ℝ) 7 := (Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)).symm
    rw [hu1, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hG_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self) hint_tail,
      hu2, setIntegral_union (Ioc_disjoint_Ioc_of_le (le_refl _)) measurableSet_Ioc
      (hG_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (hG_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self),
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 7)]
  rw [hu_split]
  have hG_nn : 0 ≤ (∫ u in (0 : ℝ)..1, G u) + (∫ u in (1 : ℝ)..7, G u) + (∫ u in Ioi (7 : ℝ), G u) := by
    rw [← hu_split]
    exact setIntegral_nonneg measurableSet_Ioi fun u _ => mul_nonneg (le_of_lt (Real.exp_pos _))
      (intervalIntegral.integral_nonneg (by positivity) fun θ hθ =>
        mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (le_trans hθ.2 (by linarith [Real.pi_pos])))
          (Real.rpow_nonneg (by positivity) _))
  -- Block 1: [0, 1]
  have hb1 := linExpBlock3D_sound
    0 0 0 53787556000 true 32272533600000
    8068133400000 0 0 35862852963 true 21517711777800 2400000000000
    1662199 1662198744 1383925 1383926 1538
    2417 0 1 450000 gam 0 (1 / 600)
    (by norm_num) (by norm_num) (by unfold gam; norm_num) Afn Bfn
    (fun j s => by unfold Afn; simp; ring)
    (fun j s => by unfold Bfn; simp; ring)
    (fun j => by
      have h1 := nat_div_le_real_div (2417 * (0 + j * 1) * S9) 450000 (by norm_num)
      have hS9 : (0 : ℝ) < (S9 : ℝ) := by unfold S9; norm_num
      calc (((2417 * (0 + j * 1) * S9) / 450000 : ℕ) : ℝ) / S9
          ≤ ((2417 * (0 + j * 1) * S9 : ℕ) : ℝ) / 450000 / S9 := div_le_div_of_nonneg_right h1 (le_of_lt hS9)
        _ = gam * (0 + (j : ℝ) * (1 / 600)) := by unfold gam S9; push_cast; ring)
    (by unfold expMom gam S9; norm_num) (by unfold expMom gam; norm_num)
    (by unfold expMom gam; norm_num) (by unfold expMom gam; norm_num) (by unfold expMom gam; norm_num)
    600 0 0
  -- Block 2: [1, 7]
  have hb2 := linExpBlock3D_sound
    0 5378755600000 0 53787556000 true 5378755600000
    1344688900000 3586285296300 0 35862852963 true 3586285296300 400000000000
    9840584 9840583742 48938648 48938649 325380
    2417 100 1 75000 gam 1 (1 / 100)
    (by norm_num) (by norm_num) (by unfold gam; norm_num) Afn Bfn
    (fun j s => by unfold Afn; simp; ring)
    (fun j s => by unfold Bfn; simp; ring)
    (fun j => by
      have h1 := nat_div_le_real_div (2417 * (100 + j * 1) * S9) 75000 (by norm_num)
      have hS9 : (0 : ℝ) < (S9 : ℝ) := by unfold S9; norm_num
      calc (((2417 * (100 + j * 1) * S9) / 75000 : ℕ) : ℝ) / S9
          ≤ ((2417 * (100 + j * 1) * S9 : ℕ) : ℝ) / 75000 / S9 := div_le_div_of_nonneg_right h1 (le_of_lt hS9)
        _ = gam * (1 + (j : ℝ) * (1 / 100)) := by unfold gam S9; push_cast; ring)
    (by unfold expMom gam S9; norm_num) (by unfold expMom gam; norm_num)
    (by unfold expMom gam; norm_num) (by unfold expMom gam; norm_num) (by unfold expMom gam; norm_num)
    600 0 0
  exact combine_rumpleOpt
    (strip_zero_acc3D (by norm_num) (by norm_num) hb1)
    (strip_zero_acc3D (by norm_num) (by norm_num) hb2)
    htail_num hG_nn rumpleOptTot9_cert

end GlenStokesIceLaw.NumCert
