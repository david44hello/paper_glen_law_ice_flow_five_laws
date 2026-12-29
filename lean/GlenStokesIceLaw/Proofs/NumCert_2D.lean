-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import GlenStokesIceLaw.Proofs.NumCert_2D_Core

@[expose] public section

/-!
# Kernel-Certified 2D Trial Integral Certificates (Laws 2A and 5)

Proves all five non-elementary 2D trial integral upper bounds in Theorems 2 and 5 directly
inside Lean's kernel (`decide +kernel`, zero custom axioms, pure kernel reduction), building
on the pure-`Nat` arithmetic, trigonometric, profile-table, and block-panel engine in
`NumCert_2D_Core.lean`:
1. `law2_rise_opt_lt` (`< 15.997`)
2. `law2_rise_elem_lt` (`< 18.220`)
3. `law2_rise_hermite2_lt` (`< 40.68`)
4. `law2_rise_hermite3_lt` (`< 27.436`)
5. `law5_sliding_opt_lt` (`< 1.1741`)
-/

open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace GlenStokesIceLaw.NumCert

/-! ### 5. Certified Theorem 2A-1: `riseOptIntegrandU (880 / 1000) < 15.997` -/

-- a = 880/1000 = 22/25, gam = 46/25, c = (47/25)^2 = 2209/625
-- A(u) = -(2209/625) u, B(u) = (2209/1250) - (103823/31250) u
-- Block 1: [0, 3/2], N=400, h=3/800. Common denom D1 = 25000000:
--   a0_0 = 0, da0 = -2209 * 3 * 50 = -331350, a1 = -2209 * 40000 = -88360000
--   b0_0 = 2209 * 20000 = 44180000, db0 = -103823 * 3 = -311469, b1 = -103823 * 800 = -83058400
-- Block 2: [3/2, 23/2], N=500, h=1/50. Common denom D2 = 1562500:
--   u0 = 3/2 + j/50 = (75 + j)/50
--   A(u0) = -(2209/625) * (75+j)/50 = (-2209*50*(75+j)) / 1562500 = (-8283750 - 110450*j) / 1562500
--   a1 = -2209 * 2500 = -5522500
--   B(u0) = (2209/1250) - (103823/31250)*(75+j)/50 = (2209*1250 - 103823*(75+j)) / 1562500
--         = (-5025475 - 103823*j) / 1562500, b1 = -103823 * 50 = -5191150
lemma riseOptTot9_cert :
    8 * (linExpBlock2D 0 0 0 331350 true 88360000 44180000 0 0 311469 true 83058400 25000000
          3737093 3737092205 6998989 6998990 17488 46 0 3 20000 400 0 0 +
         linExpBlock2D 0 8283750 0 110450 true 5522500 0 5025475 0 103823 true 5191150 1562500
          19636473 19636472909 195160385 195160386 2594140 46 75 1 1250 500 0 0) +
      100000 < 15997 * 1000000 := by
  decide +kernel

private lemma strip_zero_acc {a b a' b' : ℝ} {f : ℝ → ℝ} {tot : ℕ}
    (ha : a = a') (hb : b = b')
    (h : (∫ x in a..b, f x) + ((0 : ℕ) : ℝ) / S9 ≤ (tot : ℝ) / S9) :
    (∫ x in a'..b', f x) ≤ (tot : ℝ) / S9 := by
  rw [ha, hb, Nat.cast_zero, zero_div, add_zero] at h
  exact h

private lemma combine_riseOpt {I1 I2 It : ℝ} {b1 b2 : ℕ}
    (h1 : I1 ≤ (b1 : ℝ) / S9) (h2 : I2 ≤ (b2 : ℝ) / S9) (ht : It ≤ 10000 / (S9 : ℝ))
    (hcert : 8 * (b1 + b2) + 100000 < 15997 * 1000000) :
    8 * (I1 + I2 + It) < (15997 : ℝ) / 1000 := by
  have hcertR : (8 : ℝ) * ((b1 : ℝ) + (b2 : ℝ)) + 100000 < 15997 * 1000000 := by exact_mod_cast hcert
  have hS9v : (S9 : ℝ) = 1000000000 := by unfold S9; norm_num
  rw [hS9v] at h1 h2 ht
  linarith

/-- Kernel-certified proof of Theorem 2 Claim 1 optimized `n = 3` piercing ice-rise upper bound:
`c_+^∞(3) ≤ ∫_0^∞ ∫_0^{π/2} riseOptIntegrandU 0.880 u θ dθ du < 15.997`. -/
theorem law2_rise_opt_lt :
    (∫ u in Ioi (0 : ℝ), ∫ θ in (0 : ℝ)..(Real.pi / 2),
      riseOptIntegrandU (880 / 1000) u θ) < (15997 : ℝ) / 1000 := by
  set gam : ℝ := 46 / 25
  set Afn : ℝ → ℝ := fun u => -(2209 / 625 : ℝ) * u
  set Bfn : ℝ → ℝ := fun u => (2209 / 1250 : ℝ) - (103823 / 31250 : ℝ) * u
  set G : ℝ → ℝ := fun u => Real.exp (-gam * u) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
    ((Afn u) ^ 2 * (Real.cos θ) ^ 2 + (Bfn u) ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3)
  have hrew : ∀ u, (∫ θ in (0 : ℝ)..(Real.pi / 2), riseOptIntegrandU (880 / 1000) u θ) = 8 * G u := by
    intro u; dsimp only [riseOptIntegrandU, G, gam, Afn, Bfn]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hg : -((2 : ℝ) / 3 + 4 / 3 * (880 / 1000)) * u = -(46 / 25) * u := by ring
    have hA : -((880 / 1000 + 1 : ℝ) ^ 2) * u = -(2209 / 625) * u := by ring
    have hB : 1 / 2 * (880 / 1000 + 1 : ℝ) ^ 2 * (1 - (880 / 1000 + 1) * u) = 2209 / 1250 - 103823 / 31250 * u := by ring
    rw [hg, hA, hB]; ring
  simp_rw [hrew, integral_const_mul]
  -- Tail: (23/2, ∞)
  have htail := tail2D_le_of_sq_bound (gam := gam) (U := 23 / 2) (Ksq := 24) (Afn := Afn) (Bfn := Bfn)
    (by unfold gam; norm_num) (by norm_num) (by norm_num)
    (by unfold Afn; fun_prop) (by unfold Bfn; fun_prop)
    (fun u hu => by unfold Afn Bfn; nlinarith)
  have htail_num : (∫ u in Ioi (23 / 2 : ℝ), G u) ≤ 10000 / (S9 : ℝ) := by
    refine le_trans htail.2 ?_
    have hK23 : (24 : ℝ) ^ ((2 : ℝ) / 3) ≤ 9 := by
      have h3 : ((24 : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) ≤ 9 ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h3
    have heU : Real.exp (-gam * (23 / 2 : ℝ)) ≤ (1 : ℝ) / S9 := by
      have h1 : -gam * (23 / 2 : ℝ) ≤ -(21 : ℝ) := by unfold gam; norm_num
      have h2 := le_trans (Real.exp_le_exp.mpr h1) (exp_neg_nat_le_expNegIntHi9 21)
      simpa [expNegIntHi9] using h2
    have hpi : Real.pi / 2 ≤ 2 := by linarith [Real.pi_lt_four]
    have hpoly : (23 / 2 : ℝ) ^ 2 / gam + 2 * (23 / 2 : ℝ) / gam ^ 2 + 2 / gam ^ 3 ≤ 100 := by
      unfold gam; norm_num
    have h1 : (Real.pi / 2) * (24 : ℝ) ^ ((2 : ℝ) / 3) ≤ 18 := by
      nlinarith [Real.pi_pos, Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 24) ((2 : ℝ) / 3)]
    have h2 : Real.exp (-gam * (23 / 2 : ℝ)) * ((23 / 2 : ℝ) ^ 2 / gam + 2 * (23 / 2 : ℝ) / gam ^ 2 + 2 / gam ^ 3) ≤
        100 / (S9 : ℝ) := by
      have := mul_le_mul heU hpoly (by unfold gam; positivity) (by unfold S9; positivity)
      linarith [show (1 : ℝ) / (S9 : ℝ) * 100 = 100 / (S9 : ℝ) by ring]
    have h3 := mul_le_mul h1 h2 (by unfold gam; positivity) (by norm_num)
    have hrew : Real.pi / 2 * (24 : ℝ) ^ ((2 : ℝ) / 3) * Real.exp (-gam * (23 / 2 : ℝ)) *
        ((23 / 2 : ℝ) ^ 2 / gam + 2 * (23 / 2 : ℝ) / gam ^ 2 + 2 / gam ^ 3) =
        (Real.pi / 2 * (24 : ℝ) ^ ((2 : ℝ) / 3)) *
        (Real.exp (-gam * (23 / 2 : ℝ)) * ((23 / 2 : ℝ) ^ 2 / gam + 2 * (23 / 2 : ℝ) / gam ^ 2 + 2 / gam ^ 3)) := by ring
    rw [hrew]
    have hS9pos : (0 : ℝ) < (S9 : ℝ) := by unfold S9; norm_num
    linarith [show (18 : ℝ) * (100 / (S9 : ℝ)) = 1800 / (S9 : ℝ) by ring,
      show (1800 : ℝ) / (S9 : ℝ) ≤ 10000 / (S9 : ℝ) by exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hS9pos)]
  -- Split `Ioi 0 = Ioc 0 (3/2) ∪ Ioc (3/2) (23/2) ∪ Ioi (23/2)`:
  have hG_cont : Continuous G := by
    unfold G
    refine (by fun_prop : Continuous _).mul ?_
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (f := fun u θ => ((Afn u) ^ 2 * (Real.cos θ) ^ 2 + (Bfn u) ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3)) ?_ 0 (Real.pi / 2)
    exact (((by unfold Afn; fun_prop : Continuous _).pow 2 |>.mul ((Real.continuous_cos.comp continuous_snd).pow 2)).add
      ((by unfold Bfn; fun_prop : Continuous _).pow 2 |>.mul ((Real.continuous_sin.comp continuous_snd).pow 2))).rpow_const
      fun _ => Or.inr (by norm_num)
  have hu_split : (∫ u in Ioi (0 : ℝ), G u) =
      (∫ u in (0 : ℝ)..(3 / 2 : ℝ), G u) + (∫ u in (3 / 2 : ℝ)..(23 / 2 : ℝ), G u) + (∫ u in Ioi (23 / 2 : ℝ), G u) := by
    have hu1 : Ioi (0 : ℝ) = Ioc (0 : ℝ) (23 / 2) ∪ Ioi (23 / 2 : ℝ) := (Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
    have hu2 : Ioc (0 : ℝ) (23 / 2) = Ioc (0 : ℝ) (3 / 2) ∪ Ioc (3 / 2 : ℝ) (23 / 2) :=
      (Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)).symm
    rw [hu1, setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi
      (hG_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self) htail.1,
      hu2, setIntegral_union (Ioc_disjoint_Ioc_of_le (le_refl _)) measurableSet_Ioc
      (hG_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (hG_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self),
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 3 / 2),
      ← intervalIntegral.integral_of_le (by norm_num : (3 / 2 : ℝ) ≤ 23 / 2)]
  rw [hu_split]
  -- Block 1: [0, 3/2]
  have hb1 := linExpBlock2D_sound 0 0 0 331350 true 88360000 44180000 0 0 311469 true 83058400 25000000
    3737093 3737092205 6998989 6998990 17488 46 0 3 20000 gam 0 (3 / 800)
    (by norm_num) (by norm_num) (by unfold gam; norm_num) Afn Bfn
    (fun j s => by unfold Afn; simp; ring)
    (fun j s => by unfold Bfn; simp; ring)
    (fun j => by
      have h1 := nat_div_le_real_div (46 * (0 + j * 3) * S9) 20000 (by norm_num)
      have hS9 : (0 : ℝ) < (S9 : ℝ) := by unfold S9; norm_num
      calc (((46 * (0 + j * 3) * S9) / 20000 : ℕ) : ℝ) / S9
          ≤ ((46 * (0 + j * 3) * S9 : ℕ) : ℝ) / 20000 / S9 := div_le_div_of_nonneg_right h1 (le_of_lt hS9)
        _ = gam * (0 + (j : ℝ) * (3 / 800)) := by unfold gam S9; push_cast; ring)
    (by unfold expMom gam S9; norm_num) (by unfold expMom gam; norm_num)
    (by unfold expMom gam; norm_num) (by unfold expMom gam; norm_num) (by unfold expMom gam; norm_num)
    400 0 0
  -- Block 2: [3/2, 23/2]
  have hb2 := linExpBlock2D_sound 0 8283750 0 110450 true 5522500 0 5025475 0 103823 true 5191150 1562500
    19636473 19636472909 195160385 195160386 2594140 46 75 1 1250 gam (3 / 2) (1 / 50)
    (by norm_num) (by norm_num) (by unfold gam; norm_num) Afn Bfn
    (fun j s => by unfold Afn; simp; ring)
    (fun j s => by unfold Bfn; simp; ring)
    (fun j => by
      have h1 := nat_div_le_real_div (46 * (75 + j * 1) * S9) 1250 (by norm_num)
      have hS9 : (0 : ℝ) < (S9 : ℝ) := by unfold S9; norm_num
      calc (((46 * (75 + j * 1) * S9) / 1250 : ℕ) : ℝ) / S9
          ≤ ((46 * (75 + j * 1) * S9 : ℕ) : ℝ) / 1250 / S9 := div_le_div_of_nonneg_right h1 (le_of_lt hS9)
        _ = gam * (3 / 2 + (j : ℝ) * (1 / 50)) := by unfold gam S9; push_cast; ring)
    (by unfold expMom gam S9; norm_num) (by unfold expMom gam; norm_num)
    (by unfold expMom gam; norm_num) (by unfold expMom gam; norm_num) (by unfold expMom gam; norm_num)
    500 0 0
  exact combine_riseOpt
    (strip_zero_acc (by norm_num) (by norm_num) hb1)
    (strip_zero_acc (by norm_num) (by norm_num) hb2)
    htail_num riseOptTot9_cert

/-! ### 6. Certified Theorem 2A-2: `riseElemIntegrandT < 18.220` -/

-- Elementary trial: t ∈ [0, 1], N = 300, h = 1/300.
-- M0 = (t1^2 - t0^2)/2 = (2 j + 1) / (2 * 300^2) = (2 j + 1) / 180000
-- I5 = (t1^5 - t0^5)/5 = ((j+1)^5 - j^5) / (5 * 300^5)
-- I8 = (t1^8 - t0^8)/8 = ((j+1)^8 - j^8) / (8 * 300^8)
-- IA = 4 M0 - 8 I5 + 4 I8 = ∫_{t0}^{t1} t (2 (1 - t^3))^2 dt
-- IB = M0 - 4 I5 + 4 I8 = ∫_{t0}^{t1} t (2 t^3 - 1)^2 dt
def riseElemLoop : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | k + 1, j, acc =>
    letNat (((2 * j + 1) * S9 + 180000 - 1) / 180000) fun M0_9 =>
    letNat ((j + 1) ^ 5 - j ^ 5) fun d5 =>
    letNat ((j + 1) ^ 8 - j ^ 8) fun d8 =>
    letNat (((2 * j + 1) * 1000000000000 + 180000 - 1) / 180000) fun M0_hi12 =>
    letNat ((d5 * 1000000000000) / (5 * 300 ^ 5)) fun I5_lo12 =>
    letNat ((d8 * 1000000000000 + 8 * 300 ^ 8 - 1) / (8 * 300 ^ 8)) fun I8_hi12 =>
    letNat ((4 * M0_hi12 + 4 * I8_hi12 - 8 * I5_lo12 + 10000 - 1) / 10000) fun IA_8 =>
    letNat ((M0_hi12 + 4 * I8_hi12 - 4 * I5_lo12 + 10000 - 1) / 10000) fun IB_8 =>
    letNat (acc + evalPanel2D M0_9 IA_8 IB_8) fun acc' =>
    riseElemLoop k (j + 1) acc'

lemma riseElemTot9_cert : 24 * riseElemLoop 300 0 0 < 18220 * 1000000 := by
  decide +kernel

private lemma combine_riseElem {I : ℝ} {tot : ℕ}
    (h0 : I ≤ (tot : ℝ) / S9) (hcert : 24 * tot < 18220 * 1000000) :
    24 * I < (18220 : ℝ) / 1000 := by
  have hcertR : (24 : ℝ) * (tot : ℝ) < 18220 * 1000000 := by exact_mod_cast hcert
  have hS9v : (S9 : ℝ) = 1000000000 := by unfold S9; norm_num
  rw [hS9v] at h0
  linarith

/-- Kernel-certified proof of Theorem 2 Claim 1 elementary `n = 3` trial upper bound:
`∫_0^1 ∫_0^{π/2} riseElemIntegrandT t θ dθ dt < 18.220`. -/
theorem law2_rise_elem_lt :
    (∫ t in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(Real.pi / 2),
      riseElemIntegrandT t θ) < (18220 : ℝ) / 1000 := by
  set G : ℝ → ℝ := fun t => t * ∫ θ in (0 : ℝ)..(Real.pi / 2),
    ((2 * (1 - t ^ 3)) ^ 2 * (Real.cos θ) ^ 2 + (2 * t ^ 3 - 1) ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3)
  have hrew : ∀ t, (∫ θ in (0 : ℝ)..(Real.pi / 2), riseElemIntegrandT t θ) = 24 * G t := by
    intro t; unfold riseElemIntegrandT G
    have h1 : ∀ θ, 24 * t * ((2 * (1 - t ^ 3)) ^ 2 * (Real.cos θ) ^ 2 + (2 * t ^ 3 - 1) ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3) =
        (24 * t) * ((2 * (1 - t ^ 3)) ^ 2 * (Real.cos θ) ^ 2 + (2 * t ^ 3 - 1) ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3) := fun _ => rfl
    rw [intervalIntegral.integral_const_mul]; ring
  simp_rw [hrew, intervalIntegral.integral_const_mul]
  have hG_cont : Continuous G := by
    unfold G
    refine continuous_id.mul ?_
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (f := fun t θ => ((2 * (1 - t ^ 3)) ^ 2 * (Real.cos θ) ^ 2 + (2 * t ^ 3 - 1) ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3)) ?_ 0 (Real.pi / 2)
    exact ((by fun_prop : Continuous _).rpow_const fun _ => Or.inr (by norm_num))
  have hloop : ∀ k j acc : ℕ,
      (∫ t in ((j : ℝ) / 300)..(((j + k : ℕ) : ℝ) / 300), G t) + (acc : ℝ) / S9 ≤
      (riseElemLoop k j acc : ℝ) / S9 := by
    intro k
    induction k with
    | zero => intro j acc; simp [riseElemLoop]
    | succ m ih =>
      intro j acc
      simp only [riseElemLoop, letNat_eq]
      set t0 : ℝ := (j : ℝ) / 300
      set t1 : ℝ := ((j + 1 : ℕ) : ℝ) / 300
      have ht01 : t0 ≤ t1 := by
        unfold t0 t1; exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) (by norm_num)
      have hM0_eq : (∫ t in t0..t1, t) = ((2 * j + 1 : ℕ) : ℝ) / 180000 := by
        rw [integral_id]; unfold t0 t1; push_cast; ring
      have hI5_eq : (∫ t in t0..t1, t ^ 4) = (((j + 1) ^ 5 - j ^ 5 : ℕ) : ℝ) / (5 * 300 ^ 5) := by
        rw [integral_pow]; unfold t0 t1
        have hle : j ^ 5 ≤ (j + 1) ^ 5 := Nat.pow_le_pow_left (Nat.le_succ j) 5
        rw [Nat.cast_sub hle]; push_cast; ring
      have hI8_eq : (∫ t in t0..t1, t ^ 7) = (((j + 1) ^ 8 - j ^ 8 : ℕ) : ℝ) / (8 * 300 ^ 8) := by
        rw [integral_pow]; unfold t0 t1
        have hle : j ^ 8 ≤ (j + 1) ^ 8 := Nat.pow_le_pow_left (Nat.le_succ j) 8
        rw [Nat.cast_sub hle]; push_cast; ring
      set M0 := ∫ t in t0..t1, t
      set IA := ∫ t in t0..t1, t * (2 * (1 - t ^ 3)) ^ 2
      set IB := ∫ t in t0..t1, t * (2 * t ^ 3 - 1) ^ 2
      have hIA_eval : IA = 4 * M0 - 8 * (∫ t in t0..t1, t ^ 4) + 4 * (∫ t in t0..t1, t ^ 7) := by
        unfold IA M0
        have h1 : ∀ t : ℝ, t * (2 * (1 - t ^ 3)) ^ 2 = 4 * t + (-8) * t ^ 4 + 4 * t ^ 7 := fun t => by ring
        simp_rw [h1]
        rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _),
          intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        ring
      have hIB_eval : IB = M0 - 4 * (∫ t in t0..t1, t ^ 4) + 4 * (∫ t in t0..t1, t ^ 7) := by
        unfold IB M0
        have h1 : ∀ t : ℝ, t * (2 * t ^ 3 - 1) ^ 2 = t + (-4) * t ^ 4 + 4 * t ^ 7 := fun t => by ring
        simp_rw [h1]
        rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _),
          intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        ring
      have hM0_nn : 0 ≤ M0 := intervalIntegral.integral_nonneg ht01 fun t ht => le_trans (by unfold t0; positivity) ht.1
      have hIA_nn : 0 ≤ IA := intervalIntegral.integral_nonneg ht01 fun t ht =>
        mul_nonneg (le_trans (by unfold t0; positivity) ht.1) (sq_nonneg _)
      have hIB_nn : 0 ≤ IB := intervalIntegral.integral_nonneg ht01 fun t ht =>
        mul_nonneg (le_trans (by unfold t0; positivity) ht.1) (sq_nonneg _)
      set d5 := (j + 1) ^ 5 - j ^ 5
      set d8 := (j + 1) ^ 8 - j ^ 8
      set M0_9 := ((2 * j + 1) * S9 + 180000 - 1) / 180000
      set M0_hi12 := ((2 * j + 1) * 1000000000000 + 180000 - 1) / 180000
      set I5_lo12 := (d5 * 1000000000000) / (5 * 300 ^ 5)
      set I8_hi12 := (d8 * 1000000000000 + 8 * 300 ^ 8 - 1) / (8 * 300 ^ 8)
      set IA_8 := (4 * M0_hi12 + 4 * I8_hi12 - 8 * I5_lo12 + 10000 - 1) / 10000
      set IB_8 := (M0_hi12 + 4 * I8_hi12 - 4 * I5_lo12 + 10000 - 1) / 10000
      have hM0_9_le : M0 ≤ (M0_9 : ℝ) / S9 := by
        rw [show M0 = ((2 * j + 1 : ℕ) : ℝ) / 180000 from hM0_eq]
        have h := nat_ceil_div_sound ((2 * j + 1) * S9) 180000 (by norm_num)
        have hS9 : (0 : ℝ) < (S9 : ℝ) := by unfold S9; norm_num
        calc ((2 * j + 1 : ℕ) : ℝ) / 180000
            = (((2 * j + 1) * S9 : ℕ) : ℝ) / 180000 / S9 := by push_cast; field_simp
          _ ≤ (M0_9 : ℝ) / S9 := div_le_div_of_nonneg_right h (le_of_lt hS9)
      have hM0_12 : M0 ≤ (M0_hi12 : ℝ) / 1000000000000 := by
        rw [show M0 = ((2 * j + 1 : ℕ) : ℝ) / 180000 from hM0_eq]
        have h := nat_ceil_div_sound ((2 * j + 1) * 1000000000000) 180000 (by norm_num)
        calc ((2 * j + 1 : ℕ) : ℝ) / 180000
            = (((2 * j + 1) * 1000000000000 : ℕ) : ℝ) / 180000 / 1000000000000 := by push_cast; ring
          _ ≤ (M0_hi12 : ℝ) / 1000000000000 := div_le_div_of_nonneg_right h (by norm_num)
      have hI5_12 : (I5_lo12 : ℝ) / 1000000000000 ≤ ∫ t in t0..t1, t ^ 4 := by
        rw [hI5_eq]
        have h := nat_div_le_real_div (d5 * 1000000000000) (5 * 300 ^ 5) (by norm_num)
        calc (I5_lo12 : ℝ) / 1000000000000
            ≤ ((d5 * 1000000000000 : ℕ) : ℝ) / ((5 * 300 ^ 5 : ℕ) : ℝ) / 1000000000000 :=
              div_le_div_of_nonneg_right h (by norm_num)
          _ = (d5 : ℝ) / (5 * 300 ^ 5) := by push_cast; ring
      have hI8_12 : (∫ t in t0..t1, t ^ 7) ≤ (I8_hi12 : ℝ) / 1000000000000 := by
        rw [hI8_eq]
        have h := nat_ceil_div_sound (d8 * 1000000000000) (8 * 300 ^ 8) (by norm_num)
        calc (d8 : ℝ) / (8 * 300 ^ 8)
            = ((d8 * 1000000000000 : ℕ) : ℝ) / ((8 * 300 ^ 8 : ℕ) : ℝ) / 1000000000000 := by push_cast; ring
          _ ≤ (I8_hi12 : ℝ) / 1000000000000 := div_le_div_of_nonneg_right h (by norm_num)
      have hIA_le : IA ≤ (IA_8 : ℝ) / S8 := by
        have hsub : 8 * I5_lo12 ≤ 4 * M0_hi12 + 4 * I8_hi12 := by
          have h1 : (0 : ℝ) ≤ 4 * (M0_hi12 : ℝ) / 1000000000000 + 4 * (I8_hi12 : ℝ) / 1000000000000 -
              8 * (I5_lo12 : ℝ) / 1000000000000 := by linarith only [hIA_nn, hIA_eval, hM0_12, hI5_12, hI8_12]
          have h2 : (8 * I5_lo12 : ℝ) ≤ (4 * M0_hi12 + 4 * I8_hi12 : ℝ) := by linarith only [h1]
          exact_mod_cast h2
        have hceil := nat_ceil_div_sound (4 * M0_hi12 + 4 * I8_hi12 - 8 * I5_lo12) 10000 (by norm_num)
        have hcast : ((4 * M0_hi12 + 4 * I8_hi12 - 8 * I5_lo12 : ℕ) : ℝ) =
            4 * (M0_hi12 : ℝ) + 4 * (I8_hi12 : ℝ) - 8 * (I5_lo12 : ℝ) := by
          rw [Nat.cast_sub hsub]; push_cast; ring
        have hS8 : (0 : ℝ) < (S8 : ℝ) := by unfold S8; norm_num
        calc IA ≤ (4 * (M0_hi12 : ℝ) + 4 * (I8_hi12 : ℝ) - 8 * (I5_lo12 : ℝ)) / 1000000000000 := by
              linarith only [hIA_eval, hM0_12, hI5_12, hI8_12]
          _ = ((4 * M0_hi12 + 4 * I8_hi12 - 8 * I5_lo12 : ℕ) : ℝ) / 10000 / S8 := by rw [hcast]; unfold S8; ring
          _ ≤ (IA_8 : ℝ) / S8 := div_le_div_of_nonneg_right hceil (le_of_lt hS8)
      have hIB_le : IB ≤ (IB_8 : ℝ) / S8 := by
        have hsub : 4 * I5_lo12 ≤ M0_hi12 + 4 * I8_hi12 := by
          have h2 : (4 * I5_lo12 : ℝ) ≤ (M0_hi12 + 4 * I8_hi12 : ℝ) := by
            linarith only [hIB_nn, hIB_eval, hM0_12, hI5_12, hI8_12]
          exact_mod_cast h2
        have hceil := nat_ceil_div_sound (M0_hi12 + 4 * I8_hi12 - 4 * I5_lo12) 10000 (by norm_num)
        have hcast : ((M0_hi12 + 4 * I8_hi12 - 4 * I5_lo12 : ℕ) : ℝ) =
            (M0_hi12 : ℝ) + 4 * (I8_hi12 : ℝ) - 4 * (I5_lo12 : ℝ) := by
          rw [Nat.cast_sub hsub]; push_cast; ring
        have hS8 : (0 : ℝ) < (S8 : ℝ) := by unfold S8; norm_num
        calc IB ≤ ((M0_hi12 : ℝ) + 4 * (I8_hi12 : ℝ) - 4 * (I5_lo12 : ℝ)) / 1000000000000 := by
              linarith only [hIB_eval, hM0_12, hI5_12, hI8_12]
          _ = ((M0_hi12 + 4 * I8_hi12 - 4 * I5_lo12 : ℕ) : ℝ) / 10000 / S8 := by rw [hcast]; unfold S8; ring
          _ ≤ (IB_8 : ℝ) / S8 := div_le_div_of_nonneg_right hceil (le_of_lt hS8)
      rcases evalPanel2D_sound M0_9 IA_8 IB_8 hM0_nn hIA_nn hIB_nn hM0_9_le hIA_le hIB_le with
        ⟨idx, hidx, sw, c, hc, hpeval⟩
      set tp := prof2DTbl idx
      set be := if sw then tp.2.2 else tp.2.1
      set ga := if sw then tp.2.1 else tp.2.2
      have hpanel : (∫ t in t0..t1, G t) ≤ (evalPanel2D M0_9 IA_8 IB_8 : ℝ) / S9 := by
        have hpt : ∀ t ∈ Icc t0 t1, G t ≤
            (c ^ 2 * ((tp.1 : ℝ) / S8)) * t +
            (((be : ℝ) / S8) / c) * (t * (2 * (1 - t ^ 3)) ^ 2) +
            (((ga : ℝ) / S8) / c) * (t * (2 * t ^ 3 - 1) ^ 2) := by
          intro t ht
          have ht0 : 0 ≤ t := le_trans (by unfold t0; positivity) ht.1
          have hG := G2_le_prof2DTbl idx hidx sw c (2 * (1 - t ^ 3)) (2 * t ^ 3 - 1) hc
          have hm := mul_le_mul_of_nonneg_left hG ht0
          have hrew_pt : t * (c ^ 2 * (tp.1 : ℝ) / S8 + (be : ℝ) / S8 / c * (2 * (1 - t ^ 3)) ^ 2 +
            (ga : ℝ) / S8 / c * (2 * t ^ 3 - 1) ^ 2) =
            (c ^ 2 * ((tp.1 : ℝ) / S8)) * t + (((be : ℝ) / S8) / c) * (t * (2 * (1 - t ^ 3)) ^ 2) +
            (((ga : ℝ) / S8) / c) * (t * (2 * t ^ 3 - 1) ^ 2) := by ring
          unfold G; linarith only [hm, hrew_pt]
        have hmono := intervalIntegral.integral_mono_on (μ := volume) ht01 (hG_cont.intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _) hpt
        have hrhs : (∫ t in t0..t1, ((c ^ 2 * ((tp.1 : ℝ) / S8)) * t +
            (((be : ℝ) / S8) / c) * (t * (2 * (1 - t ^ 3)) ^ 2) +
            (((ga : ℝ) / S8) / c) * (t * (2 * t ^ 3 - 1) ^ 2))) =
            c ^ 2 * ((tp.1 : ℝ) / S8) * M0 + ((be : ℝ) / S8) / c * IA + ((ga : ℝ) / S8) / c * IB := by
          rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
            ((by fun_prop : Continuous _).intervalIntegrable _ _),
            intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
            ((by fun_prop : Continuous _).intervalIntegrable _ _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        rw [hrhs] at hmono
        exact le_trans hmono hpeval
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (a := t0) (b := t1) (c := ((j + (m + 1) : ℕ) : ℝ) / 300)
        (hG_cont.intervalIntegrable _ _) (hG_cont.intervalIntegrable _ _)
      have hih := ih (j + 1) (acc + evalPanel2D M0_9 IA_8 IB_8)
      have hadd_eq : j + 1 + m = j + (m + 1) := by omega
      have ht1_eq : ((j + 1 : ℕ) : ℝ) / 300 = t1 := rfl
      have hacc_eq : ((acc + evalPanel2D M0_9 IA_8 IB_8 : ℕ) : ℝ) / S9 =
          (acc : ℝ) / S9 + (evalPanel2D M0_9 IA_8 IB_8 : ℝ) / S9 := by rw [Nat.cast_add, add_div]
      rw [hadd_eq, ht1_eq, hacc_eq] at hih
      change (∫ t in t0..(((j + (m + 1) : ℕ) : ℝ) / 300), G t) + (acc : ℝ) / S9 ≤ _
      rw [← hsplit]
      linarith only [hpanel, hih]
  have h0 := hloop 300 0 0
  exact combine_riseElem (strip_zero_acc (by norm_num) (by norm_num) h0) riseElemTot9_cert

/-! ### 7. Certified Theorems 2A-3a & 2A-3b: Hermite `λ = 2` (`< 40.68`) and `λ = 3` (`< 27.436`) -/

/-- Elementary Taylor bounds for `log(1 + δ)` (`δ ≥ 0`):
`δ - δ² / 2 ≤ log(1 + δ) ≤ δ - δ² / 2 + δ³ / 3`. -/
lemma log_one_add_bounds {d : ℝ} (hd : 0 ≤ d) :
    d - d ^ 2 / 2 ≤ Real.log (1 + d) ∧ Real.log (1 + d) ≤ d - d ^ 2 / 2 + d ^ 3 / 3 := by
  have step : ∀ (f g : ℝ → ℝ), f 0 = 0 →
      (∀ t ≥ 0, HasDerivAt f (g t) t) → (∀ t ≥ 0, 0 ≤ g t) → ∀ t ≥ 0, 0 ≤ f t := by
    intro f g hf0 hderiv hg t ht
    have hmono : MonotoneOn f (Ici (0 : ℝ)) :=
      monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
        (fun y hy => (hderiv y hy).continuousAt.continuousWithinAt)
        (fun y hy => (hderiv y (le_of_lt (by rwa [interior_Ici] at hy))).differentiableAt.differentiableWithinAt)
        (fun y hy => by
          have hy' : 0 < y := by rwa [interior_Ici] at hy
          rw [(hderiv y (le_of_lt hy')).deriv]; exact hg y (le_of_lt hy'))
    linarith [hmono (by simp : (0 : ℝ) ∈ Ici 0) ht ht]
  have hlo : 0 ≤ Real.log (1 + d) - (d - d ^ 2 / 2) :=
    step (fun t => Real.log (1 + t) - (t - t ^ 2 / 2)) (fun t => t ^ 2 / (1 + t)) (by simp)
      (fun t ht => by
        have hpos : (1 + t : ℝ) ≠ 0 := by linarith
        have h1 := ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)).log hpos
        have h2 := (hasDerivAt_id' t).fun_sub (((hasDerivAt_id' t).fun_pow 2).div_const 2)
        convert h1.fun_sub h2 using 1; field_simp; ring)
      (fun t ht => by positivity) d hd
  have hhi : 0 ≤ (d - d ^ 2 / 2 + d ^ 3 / 3) - Real.log (1 + d) :=
    step (fun t => (t - t ^ 2 / 2 + t ^ 3 / 3) - Real.log (1 + t)) (fun t => t ^ 3 / (1 + t)) (by simp)
      (fun t ht => by
        have hpos : (1 + t : ℝ) ≠ 0 := by linarith
        have h1 := ((hasDerivAt_id' t).fun_sub (((hasDerivAt_id' t).fun_pow 2).div_const 2)).fun_add
          (((hasDerivAt_id' t).fun_pow 3).div_const 3)
        have h2 := ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)).log hpos
        convert h1.fun_sub h2 using 1; field_simp; ring)
      (fun t ht => by positivity) d hd
  exact ⟨by linarith, by linarith⟩

/-- Single Hermite panel upper bound in scale `S9` (opaque to `hermiteLoop_sound` induction). -/
def hermitePanel (dN N c0p c2p c3p j : ℕ) : ℕ :=
  letNat (N + j * dN) fun x0n =>
  letNat (x0n + dN) fun x1n =>
  let S12 : ℕ := 1000000000000
  letNat (N * N * (x1n * x1n - x0n * x0n)) fun Im3_num =>
  letNat (2 * x0n * x0n * x1n * x1n) fun Im3_den =>
  letNat ((Im3_num * S12 + Im3_den - 1) / Im3_den) fun Im3_hi =>
  letNat (((2 * dN * x0n - dN * dN) * S12) / (2 * x0n * x0n)) fun lnLo12 =>
  letNat (((6 * dN * x0n * x0n + 2 * dN * dN * dN - 3 * dN * dN * x0n) * S12 + 6 * x0n * x0n * x0n - 1) / (6 * x0n * x0n * x0n)) fun lnHi12 =>
  letNat ((dN * S12) / N) fun I0_lo =>
  letNat ((dN * S12 + N - 1) / N) fun I0_hi =>
  letNat (x1n * x1n - x0n * x0n) fun I1_num =>
  letNat (2 * N * N) fun I1_den =>
  letNat ((I1_num * S12 + I1_den - 1) / I1_den) fun I1_hi =>
  letNat ((I1_num * S9 + I1_den - 1) / I1_den) fun M0_9 =>
  letNat (((x1n ^ 3 - x0n ^ 3) * S12) / (3 * N ^ 3)) fun I2_lo =>
  letNat (((x1n ^ 4 - x0n ^ 4) * S12 + 4 * N ^ 4 - 1) / (4 * N ^ 4)) fun I3_hi =>
  letNat (c0p * c0p * Im3_hi + 4 * c0p * c3p * I0_hi + c2p * c2p * I1_hi + 4 * c3p * c3p * I3_hi) fun posA =>
  letNat (2 * c0p * c2p * lnLo12 + 4 * c2p * c3p * I2_lo) fun negA =>
  letNat (c0p * c0p * Im3_hi + 2 * c0p * c2p * lnHi12 + c2p * c2p * I1_hi + 16 * c3p * c3p * I3_hi) fun posB =>
  letNat (8 * c0p * c3p * I0_lo + 8 * c2p * c3p * I2_lo) fun negB =>
  letNat ((posA - negA + 160000 - 1) / 160000) fun IA_8 =>
  letNat ((posB - negB + 640000 - 1) / 640000) fun IB_8 =>
  evalPanel2D M0_9 IA_8 IB_8

/-- Pure `Nat` Hermite `x ∈ [1, 1 + d]` loop with `N` uniform panels (`c0 = -c0p/4, c2 = -c2p/4, c3 = c3p/4`). -/
def hermiteLoop (dN N c0p c2p c3p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | k + 1, j, acc =>
    letNat (acc + hermitePanel dN N c0p c2p c3p j) fun acc' =>
    hermiteLoop dN N c0p c2p c3p k (j + 1) acc'

lemma hermitePanel_sound (dN N c0p c2p c3p j : ℕ) (hdN : 0 < dN) (hN : dN ≤ N) :
    let c0 : ℝ := -(c0p : ℝ) / 4
    let c2 : ℝ := -(c2p : ℝ) / 4
    let c3 : ℝ := (c3p : ℝ) / 4
    let G : ℝ → ℝ := fun x => x * ∫ θ in (0 : ℝ)..(Real.pi / 2),
      ((-c0 / x ^ 2 + c2 + 2 * c3 * x) ^ 2 * (Real.cos θ) ^ 2 +
       (-(1 / 2 : ℝ) * c0 / x ^ 2 - (1 / 2 : ℝ) * c2 - 2 * c3 * x) ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3)
    (∫ x in (((N + j * dN : ℕ) : ℝ) / N)..(((N + j * dN + dN : ℕ) : ℝ) / N), G x) ≤
      (hermitePanel dN N c0p c2p c3p j : ℝ) / S9 := by
  intro c0 c2 c3 G
  have hN0 : 0 < N := lt_of_lt_of_le hdN hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN0
  have hG_contOn : ∀ a b : ℝ, 1 ≤ a → a ≤ b → ContinuousOn G (uIcc a b) := by
    intro a b ha hab
    rw [uIcc_of_le hab]
    set clamp : ℝ → ℝ := fun x => max a x
    have hclamp_cont : Continuous clamp := continuous_const.max continuous_id
    have hclamp_ne : ∀ x : ℝ, clamp x ≠ 0 := fun x => by
      have : 1 ≤ clamp x := le_trans ha (le_max_left a x); linarith
    set Gc : ℝ → ℝ := fun x => clamp x * ∫ θ in (0 : ℝ)..(Real.pi / 2),
      ((-c0 / (clamp x) ^ 2 + c2 + 2 * c3 * clamp x) ^ 2 * (Real.cos θ) ^ 2 +
       (-(1 / 2 : ℝ) * c0 / (clamp x) ^ 2 - (1 / 2 : ℝ) * c2 - 2 * c3 * clamp x) ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3)
    have hGc_cont : Continuous Gc := by
      unfold Gc
      refine hclamp_cont.mul ?_
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
        (f := fun x θ => ((-c0 / (clamp x) ^ 2 + c2 + 2 * c3 * clamp x) ^ 2 * (Real.cos θ) ^ 2 +
         (-(1 / 2 : ℝ) * c0 / (clamp x) ^ 2 - (1 / 2 : ℝ) * c2 - 2 * c3 * clamp x) ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3)) ?_ 0 (Real.pi / 2)
      have hc1 : Continuous (fun p : ℝ × ℝ => -c0 / (clamp p.1) ^ 2 + c2 + 2 * c3 * clamp p.1) :=
        ((continuous_const.div ((hclamp_cont.comp continuous_fst).pow 2) fun p => pow_ne_zero 2 (hclamp_ne p.1)).add continuous_const).add
          (continuous_const.mul (hclamp_cont.comp continuous_fst))
      have hc2 : Continuous (fun p : ℝ × ℝ => -(1 / 2 : ℝ) * c0 / (clamp p.1) ^ 2 - (1 / 2 : ℝ) * c2 - 2 * c3 * clamp p.1) :=
        ((continuous_const.div ((hclamp_cont.comp continuous_fst).pow 2) fun p => pow_ne_zero 2 (hclamp_ne p.1)).sub continuous_const).sub
          (continuous_const.mul (hclamp_cont.comp continuous_fst))
      exact (((hc1.pow 2).mul ((Real.continuous_cos.comp continuous_snd).pow 2)).add
        ((hc2.pow 2).mul ((Real.continuous_sin.comp continuous_snd).pow 2))).rpow_const fun _ => Or.inr (by norm_num)
    exact hGc_cont.continuousOn.congr fun x hx => by
      have heq : clamp x = x := max_eq_right hx.1
      simp only [G, Gc, heq]
  unfold hermitePanel
  simp only [letNat_eq]
  set x0n : ℕ := N + j * dN
  set x1n : ℕ := x0n + dN
  set x0 : ℝ := (x0n : ℝ) / N
  set x1 : ℝ := (x1n : ℝ) / N
  have hx0_ge1 : 1 ≤ x0 := by
    unfold x0 x0n; rw [one_le_div hNpos]; exact_mod_cast (show N ≤ N + j * dN by omega)
  have hx01 : x0 ≤ x1 := by
    unfold x0 x1 x1n; exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_add_right _ _) (le_of_lt hNpos)
  have hx0_pos : 0 < x0 := by linarith
  have hx1_pos : 0 < x1 := by linarith
  have hdx_eq : x1 - x0 = (dN : ℝ) / N := by unfold x0 x1 x1n; push_cast; ring
  -- Evaluate elementary integrals on `[x0, x1]`:
  have hI_m3 : (∫ x in x0..x1, x ^ (-(3 : ℤ))) = (1 / 2 : ℝ) * (1 / x0 ^ 2 - 1 / x1 ^ 2) := by
    have hd : ∀ x ∈ uIcc x0 x1, HasDerivAt (fun x : ℝ => -(1 / (2 * x ^ 2))) (x ^ (-(3 : ℤ))) x := by
      intro x hx
      rw [uIcc_of_le hx01] at hx
      have hxne : x ≠ 0 := by linarith [hx.1]
      have h1 := ((hasDerivAt_const x (1 : ℝ)).div (((hasDerivAt_id' x).fun_pow 2).const_mul 2) (by positivity)).fun_neg
      convert h1 using 1
      rw [zpow_neg, show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast]; field_simp; ring
    have hcont : ContinuousOn (fun x : ℝ => x ^ (-(3 : ℤ))) (uIcc x0 x1) := by
      rw [uIcc_of_le hx01]; intro x hx
      have hxne : x ≠ 0 := by linarith [hx.1]
      exact (continuousAt_zpow₀ x (-3) (Or.inl hxne)).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]; ring
  have hI_m1 : (∫ x in x0..x1, x⁻¹) = Real.log (x1 / x0) :=
    integral_inv_of_pos hx0_pos hx1_pos
  have hI_0 : (∫ _ in x0..x1, (1 : ℝ)) = (dN : ℝ) / N := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, hdx_eq]
  have hI_1 : (∫ x in x0..x1, x) = (x1 ^ 2 - x0 ^ 2) / 2 := integral_id
  have hI_2 : (∫ x in x0..x1, x ^ 2) = (x1 ^ 3 - x0 ^ 3) / 3 := by rw [integral_pow]; norm_num
  have hI_3 : (∫ x in x0..x1, x ^ 3) = (x1 ^ 4 - x0 ^ 4) / 4 := by rw [integral_pow]; norm_num
  -- Match `IA, IB`:
  set Afn : ℝ → ℝ := fun x => -c0 / x ^ 2 + c2 + 2 * c3 * x
  set Bfn : ℝ → ℝ := fun x => -(1 / 2 : ℝ) * c0 / x ^ 2 - (1 / 2 : ℝ) * c2 - 2 * c3 * x
  set M0 := ∫ x in x0..x1, x
  set IA := ∫ x in x0..x1, x * (Afn x) ^ 2
  set IB := ∫ x in x0..x1, x * (Bfn x) ^ 2
  have hM0_nn : 0 ≤ M0 := intervalIntegral.integral_nonneg hx01 fun x hx => by linarith [hx.1]
  have hIA_nn : 0 ≤ IA := intervalIntegral.integral_nonneg hx01 fun x hx => mul_nonneg (by linarith [hx.1]) (sq_nonneg _)
  have hIB_nn : 0 ≤ IB := intervalIntegral.integral_nonneg hx01 fun x hx => mul_nonneg (by linarith [hx.1]) (sq_nonneg _)
  have hi_m3 : IntervalIntegrable (fun x : ℝ => x ^ (-(3 : ℤ))) volume x0 x1 := by
    have : ContinuousOn (fun x : ℝ => x ^ (-(3 : ℤ))) (uIcc x0 x1) := by
      rw [uIcc_of_le hx01]; intro x hx; exact (continuousAt_zpow₀ x (-3) (Or.inl (by linarith [hx.1]))).continuousWithinAt
    exact this.intervalIntegrable
  have hi_m1 : IntervalIntegrable (fun x : ℝ => x⁻¹) volume x0 x1 := by
    have : ContinuousOn (fun x : ℝ => x⁻¹) (uIcc x0 x1) := by
      rw [uIcc_of_le hx01]; intro x hx; exact (continuousAt_inv₀ (by linarith [hx.1])).continuousWithinAt
    exact this.intervalIntegrable
  have hIA_eval : IA = c0 ^ 2 * (∫ x in x0..x1, x ^ (-(3 : ℤ))) - 2 * c0 * c2 * (∫ x in x0..x1, x⁻¹) -
      4 * c0 * c3 * (∫ _ in x0..x1, (1 : ℝ)) + c2 ^ 2 * (∫ x in x0..x1, x) +
      4 * c2 * c3 * (∫ x in x0..x1, x ^ 2) + 4 * c3 ^ 2 * (∫ x in x0..x1, x ^ 3) := by
    have hcongr : EqOn (fun x : ℝ => x * (Afn x) ^ 2)
        (fun x : ℝ => c0 ^ 2 * x ^ (-(3 : ℤ)) + (-2 * c0 * c2) * x⁻¹ + (-4 * c0 * c3) * 1 +
          c2 ^ 2 * x + (4 * c2 * c3) * x ^ 2 + (4 * c3 ^ 2) * x ^ 3) (uIcc x0 x1) := by
      intro x hx; rw [uIcc_of_le hx01] at hx
      have hxne : x ≠ 0 := by linarith [hx.1]
      dsimp only [Afn]; rw [zpow_neg, show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast]; field_simp; ring
    unfold IA; rw [intervalIntegral.integral_congr hcongr]
    have h0 : IntervalIntegrable (fun x : ℝ => c0 ^ 2 * x ^ (-(3 : ℤ))) volume x0 x1 := hi_m3.const_mul _
    have h1 : IntervalIntegrable (fun x : ℝ => (-2 * c0 * c2) * x⁻¹) volume x0 x1 := hi_m1.const_mul _
    have h2 : IntervalIntegrable (fun _ : ℝ => (-4 * c0 * c3) * (1 : ℝ)) volume x0 x1 := intervalIntegrable_const
    have h3 : IntervalIntegrable (fun x : ℝ => c2 ^ 2 * x) volume x0 x1 := (by fun_prop : Continuous _).intervalIntegrable _ _
    have h4 : IntervalIntegrable (fun x : ℝ => (4 * c2 * c3) * x ^ 2) volume x0 x1 := (by fun_prop : Continuous _).intervalIntegrable _ _
    have h5 : IntervalIntegrable (fun x : ℝ => (4 * c3 ^ 2) * x ^ 3) volume x0 x1 := (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [intervalIntegral.integral_add ((((h0.add h1).add h2).add h3).add h4) h5,
      intervalIntegral.integral_add (((h0.add h1).add h2).add h3) h4,
      intervalIntegral.integral_add ((h0.add h1).add h2) h3,
      intervalIntegral.integral_add (h0.add h1) h2,
      intervalIntegral.integral_add h0 h1,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  have hIB_eval : IB = (1 / 4 : ℝ) * c0 ^ 2 * (∫ x in x0..x1, x ^ (-(3 : ℤ))) +
      (1 / 2 : ℝ) * c0 * c2 * (∫ x in x0..x1, x⁻¹) + 2 * c0 * c3 * (∫ _ in x0..x1, (1 : ℝ)) +
      (1 / 4 : ℝ) * c2 ^ 2 * (∫ x in x0..x1, x) + 2 * c2 * c3 * (∫ x in x0..x1, x ^ 2) +
      4 * c3 ^ 2 * (∫ x in x0..x1, x ^ 3) := by
    have hcongr : EqOn (fun x : ℝ => x * (Bfn x) ^ 2)
        (fun x : ℝ => ((1 / 4 : ℝ) * c0 ^ 2) * x ^ (-(3 : ℤ)) + ((1 / 2 : ℝ) * c0 * c2) * x⁻¹ +
          (2 * c0 * c3) * 1 + ((1 / 4 : ℝ) * c2 ^ 2) * x + (2 * c2 * c3) * x ^ 2 + (4 * c3 ^ 2) * x ^ 3) (uIcc x0 x1) := by
      intro x hx; rw [uIcc_of_le hx01] at hx
      have hxne : x ≠ 0 := by linarith [hx.1]
      dsimp only [Bfn]; rw [zpow_neg, show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast]; field_simp; ring
    unfold IB; rw [intervalIntegral.integral_congr hcongr]
    have h0 : IntervalIntegrable (fun x : ℝ => ((1 / 4 : ℝ) * c0 ^ 2) * x ^ (-(3 : ℤ))) volume x0 x1 := hi_m3.const_mul _
    have h1 : IntervalIntegrable (fun x : ℝ => ((1 / 2 : ℝ) * c0 * c2) * x⁻¹) volume x0 x1 := hi_m1.const_mul _
    have h2 : IntervalIntegrable (fun _ : ℝ => (2 * c0 * c3) * (1 : ℝ)) volume x0 x1 := intervalIntegrable_const
    have h3 : IntervalIntegrable (fun x : ℝ => ((1 / 4 : ℝ) * c2 ^ 2) * x) volume x0 x1 := (by fun_prop : Continuous _).intervalIntegrable _ _
    have h4 : IntervalIntegrable (fun x : ℝ => (2 * c2 * c3) * x ^ 2) volume x0 x1 := (by fun_prop : Continuous _).intervalIntegrable _ _
    have h5 : IntervalIntegrable (fun x : ℝ => (4 * c3 ^ 2) * x ^ 3) volume x0 x1 := (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [intervalIntegral.integral_add ((((h0.add h1).add h2).add h3).add h4) h5,
      intervalIntegral.integral_add (((h0.add h1).add h2).add h3) h4,
      intervalIntegral.integral_add ((h0.add h1).add h2) h3,
      intervalIntegral.integral_add (h0.add h1) h2,
      intervalIntegral.integral_add h0 h1,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  -- Connect each of the 7 `S12` integer bounds:
  set S12 : ℕ := 1000000000000
  set Im3_num := N * N * (x1n * x1n - x0n * x0n)
  set Im3_den := 2 * x0n * x0n * x1n * x1n
  set Im3_hi := (Im3_num * S12 + Im3_den - 1) / Im3_den
  set lnLo12 := ((2 * dN * x0n - dN * dN) * S12) / (2 * x0n * x0n)
  set lnHi12 := ((6 * dN * x0n * x0n + 2 * dN * dN * dN - 3 * dN * dN * x0n) * S12 + 6 * x0n * x0n * x0n - 1) / (6 * x0n * x0n * x0n)
  set I0_lo := (dN * S12) / N
  set I0_hi := (dN * S12 + N - 1) / N
  set I1_num := x1n * x1n - x0n * x0n
  set I1_den := 2 * N * N
  set I1_hi := (I1_num * S12 + I1_den - 1) / I1_den
  set M0_9 := (I1_num * S9 + I1_den - 1) / I1_den
  set I2_lo := ((x1n ^ 3 - x0n ^ 3) * S12) / (3 * N ^ 3)
  set I3_hi := ((x1n ^ 4 - x0n ^ 4) * S12 + 4 * N ^ 4 - 1) / (4 * N ^ 4)
  have hx0_le_x1 : x0n ≤ x1n := Nat.le_add_right _ _
  have hx0_ge_dN : dN ≤ x0n := by unfold x0n; omega
  have hx0n_pos : 0 < x0n := by unfold x0n; omega
  have hx1n_pos : 0 < x1n := by unfold x1n; omega
  have hIm3_bd : (∫ x in x0..x1, x ^ (-(3 : ℤ))) ≤ (Im3_hi : ℝ) / S12 := by
    rw [hI_m3]
    have hceil := nat_ceil_div_sound (Im3_num * S12) Im3_den (by unfold Im3_den; positivity)
    have hsub : ((x1n * x1n - x0n * x0n : ℕ) : ℝ) = (x1n : ℝ) ^ 2 - (x0n : ℝ) ^ 2 := by
      rw [Nat.cast_sub (Nat.mul_le_mul hx0_le_x1 hx0_le_x1)]; push_cast; ring
    have heq : (1 / 2 : ℝ) * (1 / x0 ^ 2 - 1 / x1 ^ 2) = ((Im3_num * S12 : ℕ) : ℝ) / (Im3_den : ℝ) / S12 := by
      unfold Im3_num Im3_den x0 x1 S12; push_cast; rw [hsub]; field_simp
    rw [heq]; exact div_le_div_of_nonneg_right hceil (by unfold S12; norm_num)
  have hln_lo_bd : (lnLo12 : ℝ) / S12 ≤ ∫ x in x0..x1, x⁻¹ := by
    rw [hI_m1]
    have hratio : x1 / x0 = 1 + (dN : ℝ) / x0n := by
      unfold x0 x1 x1n; push_cast; field_simp
    rw [hratio]
    have hlog := (log_one_add_bounds (by positivity : (0 : ℝ) ≤ (dN : ℝ) / x0n)).1
    refine le_trans ?_ hlog
    have hdiv := nat_div_le_real_div ((2 * dN * x0n - dN * dN) * S12) (2 * x0n * x0n) (by positivity)
    have hsub : ((2 * dN * x0n - dN * dN : ℕ) : ℝ) = 2 * (dN : ℝ) * x0n - (dN : ℝ) ^ 2 := by
      have hle : dN * dN ≤ 2 * dN * x0n := by nlinarith
      rw [Nat.cast_sub hle]; push_cast; ring
    calc (lnLo12 : ℝ) / S12
        ≤ (((2 * dN * x0n - dN * dN) * S12 : ℕ) : ℝ) / ((2 * x0n * x0n : ℕ) : ℝ) / S12 :=
          div_le_div_of_nonneg_right hdiv (by unfold S12; norm_num)
      _ = (dN : ℝ) / x0n - ((dN : ℝ) / x0n) ^ 2 / 2 := by
          push_cast; rw [hsub]; unfold S12; field_simp
  have hln_hi_bd : (∫ x in x0..x1, x⁻¹) ≤ (lnHi12 : ℝ) / S12 := by
    rw [hI_m1]
    have hratio : x1 / x0 = 1 + (dN : ℝ) / x0n := by unfold x0 x1 x1n; push_cast; field_simp
    rw [hratio]
    have hlog := (log_one_add_bounds (by positivity : (0 : ℝ) ≤ (dN : ℝ) / x0n)).2
    refine le_trans hlog ?_
    have hceil := nat_ceil_div_sound ((6 * dN * x0n * x0n + 2 * dN * dN * dN - 3 * dN * dN * x0n) * S12)
      (6 * x0n * x0n * x0n) (by positivity)
    have hsub : ((6 * dN * x0n * x0n + 2 * dN * dN * dN - 3 * dN * dN * x0n : ℕ) : ℝ) =
        6 * (dN : ℝ) * x0n ^ 2 + 2 * (dN : ℝ) ^ 3 - 3 * (dN : ℝ) ^ 2 * x0n := by
      have hle : 3 * dN * dN * x0n ≤ 6 * dN * x0n * x0n + 2 * dN * dN * dN := by
        have h1 : dN * x0n ≤ x0n * x0n := Nat.mul_le_mul_right x0n hx0_ge_dN
        have h2 : 3 * dN * (dN * x0n) ≤ 3 * dN * (x0n * x0n) := Nat.mul_le_mul_left (3 * dN) h1
        have e1 : 3 * dN * dN * x0n = 3 * dN * (dN * x0n) := by ring
        have e2 : 6 * dN * x0n * x0n = 3 * dN * (x0n * x0n) + 3 * dN * (x0n * x0n) := by ring
        omega
      rw [Nat.cast_sub hle]; push_cast; ring
    have heq : (dN : ℝ) / x0n - ((dN : ℝ) / x0n) ^ 2 / 2 + ((dN : ℝ) / x0n) ^ 3 / 3 =
        (((6 * dN * x0n * x0n + 2 * dN * dN * dN - 3 * dN * dN * x0n) * S12 : ℕ) : ℝ) /
          ((6 * x0n * x0n * x0n : ℕ) : ℝ) / S12 := by
      push_cast; rw [hsub]; unfold S12; field_simp; ring
    rw [heq]; exact div_le_div_of_nonneg_right hceil (by unfold S12; norm_num)
  have hI0_lo_bd : (I0_lo : ℝ) / S12 ≤ ∫ _ in x0..x1, (1 : ℝ) := by
    rw [hI_0]
    have h := nat_div_le_real_div (dN * S12) N hN0
    calc (I0_lo : ℝ) / S12 ≤ ((dN * S12 : ℕ) : ℝ) / (N : ℝ) / S12 := div_le_div_of_nonneg_right h (by unfold S12; norm_num)
      _ = (dN : ℝ) / N := by unfold S12; push_cast; ring
  have hI0_hi_bd : (∫ _ in x0..x1, (1 : ℝ)) ≤ (I0_hi : ℝ) / S12 := by
    rw [hI_0]
    have h := nat_ceil_div_sound (dN * S12) N hN0
    calc (dN : ℝ) / N = ((dN * S12 : ℕ) : ℝ) / (N : ℝ) / S12 := by unfold S12; push_cast; ring
      _ ≤ (I0_hi : ℝ) / S12 := div_le_div_of_nonneg_right h (by unfold S12; norm_num)
  have hI1_hi_bd : (∫ x in x0..x1, x) ≤ (I1_hi : ℝ) / S12 := by
    change M0 ≤ (I1_hi : ℝ) / S12
    rw [hI_1]
    have h := nat_ceil_div_sound (I1_num * S12) I1_den (by unfold I1_den; positivity)
    have hsub : ((x1n * x1n - x0n * x0n : ℕ) : ℝ) = (x1n : ℝ) ^ 2 - (x0n : ℝ) ^ 2 := by
      rw [Nat.cast_sub (Nat.mul_le_mul hx0_le_x1 hx0_le_x1)]; push_cast; ring
    have heq : (x1 ^ 2 - x0 ^ 2) / 2 = ((I1_num * S12 : ℕ) : ℝ) / (I1_den : ℝ) / S12 := by
      unfold I1_num I1_den x0 x1 S12; push_cast; rw [hsub]; field_simp
    rw [heq]; exact div_le_div_of_nonneg_right h (by unfold S12; norm_num)
  have hM0_9_bd : M0 ≤ (M0_9 : ℝ) / S9 := by
    rw [show M0 = (x1 ^ 2 - x0 ^ 2) / 2 from hI_1]
    have h := nat_ceil_div_sound (I1_num * S9) I1_den (by unfold I1_den; positivity)
    have hsub : ((x1n * x1n - x0n * x0n : ℕ) : ℝ) = (x1n : ℝ) ^ 2 - (x0n : ℝ) ^ 2 := by
      rw [Nat.cast_sub (Nat.mul_le_mul hx0_le_x1 hx0_le_x1)]; push_cast; ring
    have heq : (x1 ^ 2 - x0 ^ 2) / 2 = ((I1_num * S9 : ℕ) : ℝ) / (I1_den : ℝ) / S9 := by
      unfold I1_num I1_den x0 x1 S9; push_cast; rw [hsub]; field_simp
    rw [heq]; exact div_le_div_of_nonneg_right h (by unfold S9; norm_num)
  have hI2_lo_bd : (I2_lo : ℝ) / S12 ≤ ∫ x in x0..x1, x ^ 2 := by
    rw [hI_2]
    have h := nat_div_le_real_div ((x1n ^ 3 - x0n ^ 3) * S12) (3 * N ^ 3) (by positivity)
    have hsub : ((x1n ^ 3 - x0n ^ 3 : ℕ) : ℝ) = (x1n : ℝ) ^ 3 - (x0n : ℝ) ^ 3 := by
      rw [Nat.cast_sub (Nat.pow_le_pow_left hx0_le_x1 3)]; push_cast; ring
    calc (I2_lo : ℝ) / S12
        ≤ (((x1n ^ 3 - x0n ^ 3) * S12 : ℕ) : ℝ) / ((3 * N ^ 3 : ℕ) : ℝ) / S12 :=
          div_le_div_of_nonneg_right h (by unfold S12; norm_num)
      _ = (x1 ^ 3 - x0 ^ 3) / 3 := by unfold x0 x1 S12; push_cast; rw [hsub]; field_simp
  have hI3_hi_bd : (∫ x in x0..x1, x ^ 3) ≤ (I3_hi : ℝ) / S12 := by
    rw [hI_3]
    have h := nat_ceil_div_sound ((x1n ^ 4 - x0n ^ 4) * S12) (4 * N ^ 4) (by positivity)
    have hsub : ((x1n ^ 4 - x0n ^ 4 : ℕ) : ℝ) = (x1n : ℝ) ^ 4 - (x0n : ℝ) ^ 4 := by
      rw [Nat.cast_sub (Nat.pow_le_pow_left hx0_le_x1 4)]; push_cast; ring
    have heq : (x1 ^ 4 - x0 ^ 4) / 4 = (((x1n ^ 4 - x0n ^ 4) * S12 : ℕ) : ℝ) / ((4 * N ^ 4 : ℕ) : ℝ) / S12 := by
      unfold x0 x1 S12; push_cast; rw [hsub]; field_simp
    rw [heq]; exact div_le_div_of_nonneg_right h (by unfold S12; norm_num)
  -- Combine into `IA ≤ IA_8 / S8` and `IB ≤ IB_8 / S8` in pure `Nat`:
  set posA := c0p * c0p * Im3_hi + 4 * c0p * c3p * I0_hi + c2p * c2p * I1_hi + 4 * c3p * c3p * I3_hi
  set negA := 2 * c0p * c2p * lnLo12 + 4 * c2p * c3p * I2_lo
  set posB := c0p * c0p * Im3_hi + 2 * c0p * c2p * lnHi12 + c2p * c2p * I1_hi + 16 * c3p * c3p * I3_hi
  set negB := 8 * c0p * c3p * I0_lo + 8 * c2p * c3p * I2_lo
  set IA_8 := (posA - negA + 160000 - 1) / 160000
  set IB_8 := (posB - negB + 640000 - 1) / 640000
  have hS12_pos : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  have hIA_le : IA ≤ (IA_8 : ℝ) / S8 := by
    have h1 : IA ≤ ((posA : ℝ) - (negA : ℝ)) / (16 * (S12 : ℝ)) := by
      rw [hIA_eval]
      have hc0_sq : c0 ^ 2 = (c0p : ℝ) ^ 2 / 16 := by unfold c0; ring
      have hc2_sq : c2 ^ 2 = (c2p : ℝ) ^ 2 / 16 := by unfold c2; ring
      have hc3_sq : c3 ^ 2 = (c3p : ℝ) ^ 2 / 16 := by unfold c3; ring
      have hc0c2 : -2 * c0 * c2 = -(2 * (c0p : ℝ) * (c2p : ℝ) / 16) := by unfold c0 c2; ring
      have hc0c3 : -4 * c0 * c3 = 4 * (c0p : ℝ) * (c3p : ℝ) / 16 := by unfold c0 c3; ring
      have hc2c3 : 4 * c2 * c3 = -(4 * (c2p : ℝ) * (c3p : ℝ) / 16) := by unfold c2 c3; ring
      have t1 := mul_le_mul_of_nonneg_left hIm3_bd (div_nonneg (sq_nonneg (c0p : ℝ)) (by norm_num : (0 : ℝ) ≤ 16))
      have t2 := mul_le_mul_of_nonneg_left hln_lo_bd (div_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg c0p)) (Nat.cast_nonneg c2p)) (by norm_num : (0 : ℝ) ≤ 16))
      have t3 := mul_le_mul_of_nonneg_left hI0_hi_bd (div_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Nat.cast_nonneg c0p)) (Nat.cast_nonneg c3p)) (by norm_num : (0 : ℝ) ≤ 16))
      have t4 := mul_le_mul_of_nonneg_left hI1_hi_bd (div_nonneg (sq_nonneg (c2p : ℝ)) (by norm_num : (0 : ℝ) ≤ 16))
      have t5 := mul_le_mul_of_nonneg_left hI2_lo_bd (div_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Nat.cast_nonneg c2p)) (Nat.cast_nonneg c3p)) (by norm_num : (0 : ℝ) ≤ 16))
      have t6 := mul_le_mul_of_nonneg_left hI3_hi_bd (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg (c3p : ℝ))) (by norm_num : (0 : ℝ) ≤ 16))
      have hrew : ((posA : ℝ) - (negA : ℝ)) / (16 * (S12 : ℝ)) =
          (c0p : ℝ) ^ 2 / 16 * ((Im3_hi : ℝ) / S12) - 2 * (c0p : ℝ) * (c2p : ℝ) / 16 * ((lnLo12 : ℝ) / S12) +
          4 * (c0p : ℝ) * (c3p : ℝ) / 16 * ((I0_hi : ℝ) / S12) + (c2p : ℝ) ^ 2 / 16 * ((I1_hi : ℝ) / S12) -
          4 * (c2p : ℝ) * (c3p : ℝ) / 16 * ((I2_lo : ℝ) / S12) + 4 * (c3p : ℝ) ^ 2 / 16 * ((I3_hi : ℝ) / S12) := by
        unfold posA negA; push_cast; ring
      have hrewL : c0 ^ 2 * (∫ x in x0..x1, x ^ (-(3 : ℤ))) - 2 * c0 * c2 * (∫ x in x0..x1, x⁻¹) -
          4 * c0 * c3 * (∫ _ in x0..x1, (1 : ℝ)) + c2 ^ 2 * (∫ x in x0..x1, x) +
          4 * c2 * c3 * (∫ x in x0..x1, x ^ 2) + 4 * c3 ^ 2 * (∫ x in x0..x1, x ^ 3) =
          (c0p : ℝ) ^ 2 / 16 * (∫ x in x0..x1, x ^ (-(3 : ℤ))) - 2 * (c0p : ℝ) * (c2p : ℝ) / 16 * (∫ x in x0..x1, x⁻¹) +
          4 * (c0p : ℝ) * (c3p : ℝ) / 16 * (∫ _ in x0..x1, (1 : ℝ)) + (c2p : ℝ) ^ 2 / 16 * (∫ x in x0..x1, x) -
          4 * (c2p : ℝ) * (c3p : ℝ) / 16 * (∫ x in x0..x1, x ^ 2) + 4 * (c3p : ℝ) ^ 2 / 16 * (∫ x in x0..x1, x ^ 3) := by
        unfold c0 c2 c3; ring
      rw [hrewL, hrew]; linarith only [t1, t2, t3, t4, t5, t6]
    have hsub : negA ≤ posA := by
      have hdiv_nn : (0 : ℝ) ≤ ((posA : ℝ) - (negA : ℝ)) / (16 * (S12 : ℝ)) := le_trans hIA_nn h1
      have hnn_num : (0 : ℝ) ≤ (posA : ℝ) - (negA : ℝ) := by
        by_contra hlt; push Not at hlt; linarith [div_neg_of_neg_of_pos hlt (by positivity : (0 : ℝ) < 16 * (S12 : ℝ))]
      exact_mod_cast (show (negA : ℝ) ≤ (posA : ℝ) by linarith only [hnn_num])
    have hceil := nat_ceil_div_sound (posA - negA) 160000 (by norm_num)
    calc IA ≤ ((posA : ℝ) - (negA : ℝ)) / (16 * (S12 : ℝ)) := h1
      _ = ((posA - negA : ℕ) : ℝ) / 160000 / S8 := by rw [Nat.cast_sub hsub]; unfold S12 S8; ring
      _ ≤ (IA_8 : ℝ) / S8 := div_le_div_of_nonneg_right hceil (by unfold S8; norm_num)
  have hIB_le : IB ≤ (IB_8 : ℝ) / S8 := by
    have h1 : IB ≤ ((posB : ℝ) - (negB : ℝ)) / (64 * (S12 : ℝ)) := by
      rw [hIB_eval]
      have t1 := mul_le_mul_of_nonneg_left hIm3_bd (div_nonneg (sq_nonneg (c0p : ℝ)) (by norm_num : (0 : ℝ) ≤ 64))
      have t2 := mul_le_mul_of_nonneg_left hln_hi_bd (div_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg c0p)) (Nat.cast_nonneg c2p)) (by norm_num : (0 : ℝ) ≤ 64))
      have t3 := mul_le_mul_of_nonneg_left hI0_lo_bd (div_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (Nat.cast_nonneg c0p)) (Nat.cast_nonneg c3p)) (by norm_num : (0 : ℝ) ≤ 64))
      have t4 := mul_le_mul_of_nonneg_left hI1_hi_bd (div_nonneg (sq_nonneg (c2p : ℝ)) (by norm_num : (0 : ℝ) ≤ 64))
      have t5 := mul_le_mul_of_nonneg_left hI2_lo_bd (div_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (Nat.cast_nonneg c2p)) (Nat.cast_nonneg c3p)) (by norm_num : (0 : ℝ) ≤ 64))
      have t6 := mul_le_mul_of_nonneg_left hI3_hi_bd (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) (sq_nonneg (c3p : ℝ))) (by norm_num : (0 : ℝ) ≤ 64))
      have hrew : ((posB : ℝ) - (negB : ℝ)) / (64 * (S12 : ℝ)) =
          (c0p : ℝ) ^ 2 / 64 * ((Im3_hi : ℝ) / S12) + 2 * (c0p : ℝ) * (c2p : ℝ) / 64 * ((lnHi12 : ℝ) / S12) -
          8 * (c0p : ℝ) * (c3p : ℝ) / 64 * ((I0_lo : ℝ) / S12) + (c2p : ℝ) ^ 2 / 64 * ((I1_hi : ℝ) / S12) -
          8 * (c2p : ℝ) * (c3p : ℝ) / 64 * ((I2_lo : ℝ) / S12) + 16 * (c3p : ℝ) ^ 2 / 64 * ((I3_hi : ℝ) / S12) := by
        unfold posB negB; push_cast; ring
      have hrewL : (1 / 4 : ℝ) * c0 ^ 2 * (∫ x in x0..x1, x ^ (-(3 : ℤ))) +
          (1 / 2 : ℝ) * c0 * c2 * (∫ x in x0..x1, x⁻¹) + 2 * c0 * c3 * (∫ _ in x0..x1, (1 : ℝ)) +
          (1 / 4 : ℝ) * c2 ^ 2 * (∫ x in x0..x1, x) + 2 * c2 * c3 * (∫ x in x0..x1, x ^ 2) +
          4 * c3 ^ 2 * (∫ x in x0..x1, x ^ 3) =
          (c0p : ℝ) ^ 2 / 64 * (∫ x in x0..x1, x ^ (-(3 : ℤ))) + 2 * (c0p : ℝ) * (c2p : ℝ) / 64 * (∫ x in x0..x1, x⁻¹) -
          8 * (c0p : ℝ) * (c3p : ℝ) / 64 * (∫ _ in x0..x1, (1 : ℝ)) + (c2p : ℝ) ^ 2 / 64 * (∫ x in x0..x1, x) -
          8 * (c2p : ℝ) * (c3p : ℝ) / 64 * (∫ x in x0..x1, x ^ 2) + 16 * (c3p : ℝ) ^ 2 / 64 * (∫ x in x0..x1, x ^ 3) := by
        unfold c0 c2 c3; ring
      rw [hrewL, hrew]; linarith only [t1, t2, t3, t4, t5, t6]
    have hsub : negB ≤ posB := by
      have hdiv_nn : (0 : ℝ) ≤ ((posB : ℝ) - (negB : ℝ)) / (64 * (S12 : ℝ)) := le_trans hIB_nn h1
      have hnn_num : (0 : ℝ) ≤ (posB : ℝ) - (negB : ℝ) := by
        by_contra hlt; push Not at hlt; linarith [div_neg_of_neg_of_pos hlt (by positivity : (0 : ℝ) < 64 * (S12 : ℝ))]
      exact_mod_cast (show (negB : ℝ) ≤ (posB : ℝ) by linarith only [hnn_num])
    have hceil := nat_ceil_div_sound (posB - negB) 640000 (by norm_num)
    calc IB ≤ ((posB : ℝ) - (negB : ℝ)) / (64 * (S12 : ℝ)) := h1
      _ = ((posB - negB : ℕ) : ℝ) / 640000 / S8 := by rw [Nat.cast_sub hsub]; unfold S12 S8; ring
      _ ≤ (IB_8 : ℝ) / S8 := div_le_div_of_nonneg_right hceil (by unfold S8; norm_num)
  rcases evalPanel2D_sound M0_9 IA_8 IB_8 hM0_nn hIA_nn hIB_nn hM0_9_bd hIA_le hIB_le with
    ⟨idx, hidx, sw, c, hc, hpeval⟩
  set tp := prof2DTbl idx
  set be := if sw then tp.2.2 else tp.2.1
  set ga := if sw then tp.2.1 else tp.2.2
  have hpanel : (∫ x in x0..x1, G x) ≤ (evalPanel2D M0_9 IA_8 IB_8 : ℝ) / S9 := by
    have hpt : ∀ x ∈ Icc x0 x1, G x ≤
        (c ^ 2 * ((tp.1 : ℝ) / S8)) * x +
        (((be : ℝ) / S8) / c) * (x * (Afn x) ^ 2) +
        (((ga : ℝ) / S8) / c) * (x * (Bfn x) ^ 2) := by
      intro x hx
      have hxp : 0 ≤ x := by linarith [hx.1]
      have hG := G2_le_prof2DTbl idx hidx sw c (Afn x) (Bfn x) hc
      have hm := mul_le_mul_of_nonneg_left hG hxp
      unfold G Afn Bfn at hm ⊢
      linarith [show x * (c ^ 2 * (tp.1 : ℝ) / S8 + (be : ℝ) / S8 / c * (-c0 / x ^ 2 + c2 + 2 * c3 * x) ^ 2 +
        (ga : ℝ) / S8 / c * (-(1 / 2 : ℝ) * c0 / x ^ 2 - (1 / 2 : ℝ) * c2 - 2 * c3 * x) ^ 2) =
        (c ^ 2 * ((tp.1 : ℝ) / S8)) * x +
        (((be : ℝ) / S8) / c) * (x * (-c0 / x ^ 2 + c2 + 2 * c3 * x) ^ 2) +
        (((ga : ℝ) / S8) / c) * (x * (-(1 / 2 : ℝ) * c0 / x ^ 2 - (1 / 2 : ℝ) * c2 - 2 * c3 * x) ^ 2) by ring]
    have hA_int : IntervalIntegrable (fun x : ℝ => x * (Afn x) ^ 2) volume x0 x1 := by
      have hcA : ContinuousOn (fun x : ℝ => x * (Afn x) ^ 2) (uIcc x0 x1) := by
        rw [uIcc_of_le hx01]; intro x hx
        have hxne : x ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith [hx.1])
        unfold Afn; fun_prop (disch := simpa)
      exact hcA.intervalIntegrable
    have hB_int : IntervalIntegrable (fun x : ℝ => x * (Bfn x) ^ 2) volume x0 x1 := by
      have hcB : ContinuousOn (fun x : ℝ => x * (Bfn x) ^ 2) (uIcc x0 x1) := by
        rw [uIcc_of_le hx01]; intro x hx
        have hxne : x ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith [hx.1])
        unfold Bfn; fun_prop (disch := simpa)
      exact hcB.intervalIntegrable
    have hmono := intervalIntegral.integral_mono_on hx01 (hG_contOn x0 x1 hx0_ge1 hx01).intervalIntegrable
      ((((by fun_prop : Continuous _).intervalIntegrable _ _).add (hA_int.const_mul _)).add (hB_int.const_mul _)) hpt
    have hrhs : (∫ x in x0..x1, ((c ^ 2 * ((tp.1 : ℝ) / S8)) * x +
        (((be : ℝ) / S8) / c) * (x * (Afn x) ^ 2) +
        (((ga : ℝ) / S8) / c) * (x * (Bfn x) ^ 2))) =
        c ^ 2 * ((tp.1 : ℝ) / S8) * M0 + ((be : ℝ) / S8) / c * IA + ((ga : ℝ) / S8) / c * IB := by
      rw [intervalIntegral.integral_add
        (((by fun_prop : Continuous _).intervalIntegrable _ _).add (hA_int.const_mul _)) (hB_int.const_mul _),
        intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _) (hA_int.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hrhs] at hmono
    exact le_trans hmono hpeval
  exact hpanel

lemma hermiteLoop_sound (dN N c0p c2p c3p : ℕ) (hdN : 0 < dN) (hN : dN ≤ N) :
    let c0 : ℝ := -(c0p : ℝ) / 4
    let c2 : ℝ := -(c2p : ℝ) / 4
    let c3 : ℝ := (c3p : ℝ) / 4
    let G : ℝ → ℝ := fun x => x * ∫ θ in (0 : ℝ)..(Real.pi / 2),
      ((-c0 / x ^ 2 + c2 + 2 * c3 * x) ^ 2 * (Real.cos θ) ^ 2 +
       (-(1 / 2 : ℝ) * c0 / x ^ 2 - (1 / 2 : ℝ) * c2 - 2 * c3 * x) ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3)
    ∀ (k j acc : ℕ),
      (∫ x in (((N + j * dN : ℕ) : ℝ) / N)..(((N + (j + k) * dN : ℕ) : ℝ) / N), G x) + (acc : ℝ) / S9 ≤
      (hermiteLoop dN N c0p c2p c3p k j acc : ℝ) / S9 := by
  intro c0 c2 c3 G
  have hN0 : 0 < N := lt_of_lt_of_le hdN hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN0
  have hG_contOn : ∀ a b : ℝ, 1 ≤ a → a ≤ b → ContinuousOn G (uIcc a b) := by
    intro a b ha hab
    rw [uIcc_of_le hab]
    set clamp : ℝ → ℝ := fun x => max a x
    have hclamp_cont : Continuous clamp := continuous_const.max continuous_id
    have hclamp_ne : ∀ x : ℝ, clamp x ≠ 0 := fun x => by
      have : 1 ≤ clamp x := le_trans ha (le_max_left a x); linarith
    set Gc : ℝ → ℝ := fun x => clamp x * ∫ θ in (0 : ℝ)..(Real.pi / 2),
      ((-c0 / (clamp x) ^ 2 + c2 + 2 * c3 * clamp x) ^ 2 * (Real.cos θ) ^ 2 +
       (-(1 / 2 : ℝ) * c0 / (clamp x) ^ 2 - (1 / 2 : ℝ) * c2 - 2 * c3 * clamp x) ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3)
    have hGc_cont : Continuous Gc := by
      unfold Gc
      refine hclamp_cont.mul ?_
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
        (f := fun x θ => ((-c0 / (clamp x) ^ 2 + c2 + 2 * c3 * clamp x) ^ 2 * (Real.cos θ) ^ 2 +
         (-(1 / 2 : ℝ) * c0 / (clamp x) ^ 2 - (1 / 2 : ℝ) * c2 - 2 * c3 * clamp x) ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3)) ?_ 0 (Real.pi / 2)
      have hc1 : Continuous (fun p : ℝ × ℝ => -c0 / (clamp p.1) ^ 2 + c2 + 2 * c3 * clamp p.1) :=
        ((continuous_const.div ((hclamp_cont.comp continuous_fst).pow 2) fun p => pow_ne_zero 2 (hclamp_ne p.1)).add continuous_const).add
          (continuous_const.mul (hclamp_cont.comp continuous_fst))
      have hc2 : Continuous (fun p : ℝ × ℝ => -(1 / 2 : ℝ) * c0 / (clamp p.1) ^ 2 - (1 / 2 : ℝ) * c2 - 2 * c3 * clamp p.1) :=
        ((continuous_const.div ((hclamp_cont.comp continuous_fst).pow 2) fun p => pow_ne_zero 2 (hclamp_ne p.1)).sub continuous_const).sub
          (continuous_const.mul (hclamp_cont.comp continuous_fst))
      exact (((hc1.pow 2).mul ((Real.continuous_cos.comp continuous_snd).pow 2)).add
        ((hc2.pow 2).mul ((Real.continuous_sin.comp continuous_snd).pow 2))).rpow_const fun _ => Or.inr (by norm_num)
    exact hGc_cont.continuousOn.congr fun x hx => by
      have heq : clamp x = x := max_eq_right hx.1
      simp only [G, Gc, heq]
  intro k
  induction k with
  | zero => intro j acc; simp [hermiteLoop]
  | succ m ih =>
    intro j acc
    simp only [hermiteLoop, letNat_eq]
    have hpanel := hermitePanel_sound dN N c0p c2p c3p j hdN hN
    have hih := ih (j + 1) (acc + hermitePanel dN N c0p c2p c3p j)
    have hx0_ge1 : (1 : ℝ) ≤ ((N + j * dN : ℕ) : ℝ) / N := by
      rw [one_le_div hNpos]; exact_mod_cast (show N ≤ N + j * dN by omega)
    have hx01 : ((N + j * dN : ℕ) : ℝ) / N ≤ ((N + j * dN + dN : ℕ) : ℝ) / N :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_add_right _ _) (le_of_lt hNpos)
    have hx1_end : ((N + j * dN + dN : ℕ) : ℝ) / N ≤ ((N + (j + (m + 1)) * dN : ℕ) : ℝ) / N :=
      div_le_div_of_nonneg_right (by exact_mod_cast (show N + j * dN + dN ≤ N + (j + (m + 1)) * dN by nlinarith)) (le_of_lt hNpos)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (a := ((N + j * dN : ℕ) : ℝ) / N)
      (b := ((N + j * dN + dN : ℕ) : ℝ) / N)
      (c := ((N + (j + (m + 1)) * dN : ℕ) : ℝ) / N)
      (hG_contOn _ _ hx0_ge1 hx01).intervalIntegrable
      (hG_contOn _ _ (le_trans hx0_ge1 hx01) hx1_end).intervalIntegrable
    have hadd1 : N + (j + 1) * dN = N + j * dN + dN := by ring
    have hadd2 : j + 1 + m = j + (m + 1) := by omega
    have hacc : ((acc + hermitePanel dN N c0p c2p c3p j : ℕ) : ℝ) / S9 =
        (acc : ℝ) / S9 + (hermitePanel dN N c0p c2p c3p j : ℝ) / S9 := by rw [Nat.cast_add, add_div]
    rw [hadd1, hadd2, hacc] at hih
    rw [← hsplit]
    linarith only [hpanel, hih]

lemma hermite2Tot9_cert : 8 * hermiteLoop 1 200 32 56 12 200 0 0 < 4068 * 10000000 := by decide +kernel
lemma hermite3Tot9_cert : 8 * hermiteLoop 2 500 9 13 2 500 0 0 < 27436 * 1000000 := by decide +kernel

private lemma combine_hermite2 {I : ℝ} {tot : ℕ}
    (h0 : I ≤ (tot : ℝ) / S9) (hcert : 8 * tot < 4068 * 10000000) :
    8 * I < (4068 : ℝ) / 100 := by
  have hcertR : (8 : ℝ) * (tot : ℝ) < 4068 * 10000000 := by exact_mod_cast hcert
  have hS9v : (S9 : ℝ) = 1000000000 := by unfold S9; norm_num
  rw [hS9v] at h0
  linarith

private lemma combine_hermite3 {I : ℝ} {tot : ℕ}
    (h0 : I ≤ (tot : ℝ) / S9) (hcert : 8 * tot < 27436 * 1000000) :
    16 * ((1 / 2 : ℝ) * I) < (27436 : ℝ) / 1000 := by
  have hcertR : (8 : ℝ) * (tot : ℝ) < 27436 * 1000000 := by exact_mod_cast hcert
  have hS9v : (S9 : ℝ) = 1000000000 := by unfold S9; norm_num
  rw [hS9v] at h0
  linarith

/-- Kernel-certified proof of Theorem 2 Claim 1 `λ = 2` Hermite upper bound: `c_+(3, 2) < 40.68`. -/
theorem law2_rise_hermite2_lt :
    (∫ s in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(Real.pi / 2),
      riseHermiteIntegrandS 2 s θ) < (4068 : ℝ) / 100 := by
  set c0 : ℝ := -((32 : ℕ) : ℝ) / 4
  set c2 : ℝ := -((56 : ℕ) : ℝ) / 4
  set c3 : ℝ := ((12 : ℕ) : ℝ) / 4
  set G : ℝ → ℝ := fun x => x * ∫ θ in (0 : ℝ)..(Real.pi / 2),
    ((-c0 / x ^ 2 + c2 + 2 * c3 * x) ^ 2 * (Real.cos θ) ^ 2 +
     (-(1 / 2 : ℝ) * c0 / x ^ 2 - (1 / 2 : ℝ) * c2 - 2 * c3 * x) ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3)
  have hrew : ∀ s ∈ uIcc (0 : ℝ) 1,
      (∫ θ in (0 : ℝ)..(Real.pi / 2), riseHermiteIntegrandS 2 s θ) = 8 * G (1 + s) := by
    intro s hs; rw [uIcc_of_le (by norm_num)] at hs
    have hxne : (1 + s : ℝ) ≠ 0 := by linarith [hs.1]
    have hxne' : (1 + (2 - 1) * s : ℝ) ≠ 0 := by linarith [hs.1]
    unfold riseHermiteIntegrandS G c0 c2 c3
    dsimp only
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hA : (((6 * s ^ 2 - 6 * s) + (2 - 1) * (3 * s ^ 2 - 4 * s + 1)) / (2 - 1) / (1 + (2 - 1) * s) -
        ((2 * s ^ 3 - 3 * s ^ 2 + 1) + (2 - 1) * (s ^ 3 - 2 * s ^ 2 + s)) / (1 + (2 - 1) * s) ^ 2) =
        -(-((32 : ℕ) : ℝ) / 4) / (1 + s) ^ 2 + (-((56 : ℕ) : ℝ) / 4) + 2 * (((12 : ℕ) : ℝ) / 4) * (1 + s) := by
      rw [show (1 + (2 - 1) * s : ℝ) = 1 + s by ring]; push_cast; field_simp; ring
    have hB : (1 / 2 : ℝ) * ((((6 * s ^ 2 - 6 * s) + (2 - 1) * (3 * s ^ 2 - 4 * s + 1)) / (2 - 1) / (1 + (2 - 1) * s) -
        ((2 * s ^ 3 - 3 * s ^ 2 + 1) + (2 - 1) * (s ^ 3 - 2 * s ^ 2 + s)) / (1 + (2 - 1) * s) ^ 2) -
        ((12 * s - 6) + (2 - 1) * (6 * s - 4)) / (2 - 1) ^ 2) =
        -(1 / 2 : ℝ) * (-((32 : ℕ) : ℝ) / 4) / (1 + s) ^ 2 - (1 / 2 : ℝ) * (-((56 : ℕ) : ℝ) / 4) -
        2 * (((12 : ℕ) : ℝ) / 4) * (1 + s) := by
      rw [hA]; push_cast; field_simp; ring
    rw [hB, hA]; ring
  rw [intervalIntegral.integral_congr hrew, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_left G (1 : ℝ)]
  have h0 := hermiteLoop_sound 1 200 32 56 12 (by norm_num) (by norm_num) 200 0 0
  have h10 : (1 : ℝ) + 0 = 1 := by norm_num
  have h11 : (1 : ℝ) + 1 = 2 := by norm_num
  rw [h10, h11]
  exact combine_hermite2 (strip_zero_acc (by norm_num) (by norm_num) h0) hermite2Tot9_cert

/-- Kernel-certified proof of Theorem 2 Claim 1 `λ = 3` Hermite upper bound: `c_+(3, 3) < 27.436`
(which also implies `< 27.44`, `< 3.815 * cMinus3D 3`, and `< 3.149 * cMinus2D 3`). -/
theorem law2_rise_hermite3_lt :
    (∫ s in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(Real.pi / 2),
      riseHermiteIntegrandS 3 s θ) < (27436 : ℝ) / 1000 := by
  set c0 : ℝ := -((9 : ℕ) : ℝ) / 4
  set c2 : ℝ := -((13 : ℕ) : ℝ) / 4
  set c3 : ℝ := ((2 : ℕ) : ℝ) / 4
  set G : ℝ → ℝ := fun x => x * ∫ θ in (0 : ℝ)..(Real.pi / 2),
    ((-c0 / x ^ 2 + c2 + 2 * c3 * x) ^ 2 * (Real.cos θ) ^ 2 +
     (-(1 / 2 : ℝ) * c0 / x ^ 2 - (1 / 2 : ℝ) * c2 - 2 * c3 * x) ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3)
  have hrew : ∀ s ∈ uIcc (0 : ℝ) 1,
      (∫ θ in (0 : ℝ)..(Real.pi / 2), riseHermiteIntegrandS 3 s θ) = 16 * G (2 * s + 1) := by
    intro s hs; rw [uIcc_of_le (by norm_num)] at hs
    have hxne : (2 * s + 1 : ℝ) ≠ 0 := by linarith [hs.1]
    have hxne' : (1 + (3 - 1) * s : ℝ) ≠ 0 := by linarith [hs.1]
    unfold riseHermiteIntegrandS G c0 c2 c3
    dsimp only
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hx_eq : (1 + (3 - 1) * s : ℝ) = 2 * s + 1 := by ring
    have hA : (((6 * s ^ 2 - 6 * s) + (3 - 1) * (3 * s ^ 2 - 4 * s + 1)) / (3 - 1) / (1 + (3 - 1) * s) -
        ((2 * s ^ 3 - 3 * s ^ 2 + 1) + (3 - 1) * (s ^ 3 - 2 * s ^ 2 + s)) / (1 + (3 - 1) * s) ^ 2) =
        -(-((9 : ℕ) : ℝ) / 4) / (2 * s + 1) ^ 2 + (-((13 : ℕ) : ℝ) / 4) + 2 * (((2 : ℕ) : ℝ) / 4) * (2 * s + 1) := by
      have hx2 : (2 * s + 1 : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hxne
      rw [hx_eq]; push_cast
      apply (mul_right_inj' hx2).mp
      field_simp [hxne, hx2]; ring
    have hB : (1 / 2 : ℝ) * ((((6 * s ^ 2 - 6 * s) + (3 - 1) * (3 * s ^ 2 - 4 * s + 1)) / (3 - 1) / (1 + (3 - 1) * s) -
        ((2 * s ^ 3 - 3 * s ^ 2 + 1) + (3 - 1) * (s ^ 3 - 2 * s ^ 2 + s)) / (1 + (3 - 1) * s) ^ 2) -
        ((12 * s - 6) + (3 - 1) * (6 * s - 4)) / (3 - 1) ^ 2) =
        -(1 / 2 : ℝ) * (-((9 : ℕ) : ℝ) / 4) / (2 * s + 1) ^ 2 - (1 / 2 : ℝ) * (-((13 : ℕ) : ℝ) / 4) -
        2 * (((2 : ℕ) : ℝ) / 4) * (2 * s + 1) := by
      rw [hA]; push_cast; field_simp; ring
    rw [hB, hA, hx_eq]; ring
  rw [intervalIntegral.integral_congr hrew, intervalIntegral.integral_const_mul]
  have hcov := intervalIntegral.integral_comp_mul_add G (a := (0 : ℝ)) (b := 1) (c := 2) (by norm_num) (1 : ℝ)
  have hcov' : (∫ s in (0 : ℝ)..1, G (2 * s + 1)) = (1 / 2 : ℝ) * ∫ x in (1 : ℝ)..3, G x := by
    have h1 : (2 : ℝ) * 0 + 1 = 1 := by norm_num
    have h2 : (2 : ℝ) * 1 + 1 = 3 := by norm_num
    rw [h1, h2] at hcov
    simpa [smul_eq_mul] using hcov
  rw [hcov']
  have h0 := hermiteLoop_sound 2 500 9 13 2 (by norm_num) (by norm_num) 500 0 0
  exact combine_hermite3 (strip_zero_acc (by norm_num) (by norm_num) h0) hermite3Tot9_cert

/-! ### 8. Certified Theorem 5 Claim 2: `slidingOptIntegrandU 1.251 1.163 < 1.1741` -/

lemma slidingOptTot9_cert :
    40000000 * ((linExpBlock2D
      110088000000 0 8729478000 0 false 1454913000000
      215688037500 0 0 8949288489 true 1491548081500 1251000000000
      5976064 5976063873 17904287 17904288 71570
      4 0 3 1500 250 0 0 +
      linExpBlock2D
      229245750000 0 5819652000 0 false 145491300000
      21568803750 223732212225 0 5966192326 true 149154808150 125100000000
      38952047 38952046154 772116443 772116444 20497938
      4 75 2 150 300 0 0) + 16000) < 11741 * PI_LO9 * 1251 := by
  decide +kernel

private lemma combine_slidingOpt {I1 I2 It : ℝ} {b1 b2 : ℕ}
    (h1 : I1 ≤ (b1 : ℝ) / S9) (h2 : I2 ≤ (b2 : ℝ) / S9) (ht : It ≤ 16000 / (S9 : ℝ))
    (hnn : 0 ≤ I1 + I2 + It)
    (hcert : 40000000 * ((b1 + b2) + 16000) < 11741 * PI_LO9 * 1251) :
    (4 / (Real.pi * (1251 / 1000 : ℝ))) * (I1 + I2 + It) < (11741 : ℝ) / 10000 := by
  have hsum_le : I1 + I2 + It ≤ (((b1 : ℝ) + (b2 : ℝ)) + 16000) / (S9 : ℝ) := by
    have hS9pos : (0 : ℝ) < (S9 : ℝ) := by unfold S9; norm_num
    linarith [show (b1 : ℝ) / (S9 : ℝ) + (b2 : ℝ) / (S9 : ℝ) + 16000 / (S9 : ℝ) =
      (((b1 : ℝ) + (b2 : ℝ)) + 16000) / (S9 : ℝ) by ring]
  have hfac_le : 4 / (Real.pi * (1251 / 1000 : ℝ)) ≤ 4 / (((PI_LO9 : ℝ) / S9) * (1251 / 1000 : ℝ)) :=
    div_le_div_of_nonneg_left (by norm_num) (by unfold PI_LO9 S9; positivity)
      (mul_le_mul_of_nonneg_right pi_lo9_le (by norm_num))
  have hmul := mul_le_mul hfac_le hsum_le hnn (by unfold PI_LO9 S9; positivity)
  have hcertR : (40000000 : ℝ) * (((b1 : ℝ) + (b2 : ℝ)) + 16000) < 11741 * (PI_LO9 : ℝ) * 1251 := by
    exact_mod_cast hcert
  have hfin : (4 / (((PI_LO9 : ℝ) / S9) * (1251 / 1000 : ℝ))) * ((((b1 : ℝ) + (b2 : ℝ)) + 16000) / (S9 : ℝ)) < 11741 / 10000 := by
    have hPIpos : (0 : ℝ) < (PI_LO9 : ℝ) := by unfold PI_LO9; norm_num
    have hS9pos : (0 : ℝ) < (S9 : ℝ) := by unfold S9; norm_num
    rw [show (4 / (((PI_LO9 : ℝ) / S9) * (1251 / 1000 : ℝ))) * ((((b1 : ℝ) + (b2 : ℝ)) + 16000) / (S9 : ℝ)) =
        (4000 * (((b1 : ℝ) + (b2 : ℝ)) + 16000)) / ((PI_LO9 : ℝ) * 1251) by field_simp; ring]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  exact lt_of_le_of_lt hmul hfin

/-- Kernel-certified proof of Theorem 5 Claim 2 optimized `n = 3` sinusoidal sliding primal bound:
`∫_0^∞ ∫_0^{π/2} slidingOptIntegrandU 1.251 1.163 u θ dθ du < 1.1741`. -/
theorem law5_sliding_opt_lt :
    (∫ u in Ioi (0 : ℝ), ∫ θ in (0 : ℝ)..(Real.pi / 2),
      slidingOptIntegrandU (1251 / 1000) (1163 / 1000) u θ) < (11741 : ℝ) / 10000 := by
  set gam : ℝ := 4 / 3
  set ap : ℝ := 1251 / 1000
  set bp : ℝ := 1163 / 1000
  set Afn : ℝ → ℝ := fun u => (ap - bp) + bp * u
  set Bfn : ℝ → ℝ := fun u => (1 / 2 : ℝ) * (2 * ap * bp - ap ^ 2 - 1) - (1 / 2 : ℝ) * (ap * bp + bp / ap) * u
  set G : ℝ → ℝ := fun u => Real.exp (-gam * u) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
    ((Afn u) ^ 2 * (Real.cos θ) ^ 2 + (Bfn u) ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3)
  have hrew : ∀ u, (∫ θ in (0 : ℝ)..(Real.pi / 2), slidingOptIntegrandU ap bp u θ) =
      (4 / (Real.pi * ap)) * G u := by
    intro u; dsimp only [slidingOptIntegrandU, G, gam, ap, bp, Afn, Bfn]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hB : 1 / 2 * (2 * (1251 / 1000 : ℝ) * (1163 / 1000) - (1251 / 1000) ^ 2 - 1) +
        -(1 / 2 : ℝ) * (1251 / 1000 * (1163 / 1000) + 1163 / 1000 / (1251 / 1000)) * u =
        1 / 2 * (2 * (1251 / 1000 : ℝ) * (1163 / 1000) - (1251 / 1000) ^ 2 - 1) -
        1 / 2 * (1251 / 1000 * (1163 / 1000) + 1163 / 1000 / (1251 / 1000)) * u := by ring
    rw [hB]; ring
  simp_rw [hrew, integral_const_mul]
  -- Tail: (27/2, ∞)
  have htail := tail2D_le_of_sq_bound (gam := gam) (U := 27 / 2) (Ksq := 4) (Afn := Afn) (Bfn := Bfn)
    (by unfold gam; norm_num) (by norm_num) (by norm_num)
    (by unfold Afn; fun_prop) (by unfold Bfn; fun_prop)
    (fun u hu => by unfold Afn Bfn ap bp; nlinarith)
  have htail_num : (∫ u in Ioi (27 / 2 : ℝ), G u) ≤ 16000 / (S9 : ℝ) := by
    refine le_trans htail.2 ?_
    have hK23 : (4 : ℝ) ^ ((2 : ℝ) / 3) ≤ 3 := by
      have h3 : ((4 : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) ≤ 3 ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h3
    have heU : Real.exp (-gam * (27 / 2 : ℝ)) ≤ (16 : ℝ) / S9 := by
      have h1 : -gam * (27 / 2 : ℝ) = -(18 : ℝ) := by unfold gam; norm_num
      rw [h1]
      simpa [expNegIntHi9] using exp_neg_nat_le_expNegIntHi9 18
    have hpi : Real.pi / 2 ≤ 2 := by linarith [Real.pi_lt_four]
    have hpoly : (27 / 2 : ℝ) ^ 2 / gam + 2 * (27 / 2 : ℝ) / gam ^ 2 + 2 / gam ^ 3 ≤ 160 := by
      unfold gam; norm_num
    have h1 : (Real.pi / 2) * (4 : ℝ) ^ ((2 : ℝ) / 3) ≤ 6 := by
      nlinarith [Real.pi_pos, Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) ((2 : ℝ) / 3)]
    have h2 : Real.exp (-gam * (27 / 2 : ℝ)) * ((27 / 2 : ℝ) ^ 2 / gam + 2 * (27 / 2 : ℝ) / gam ^ 2 + 2 / gam ^ 3) ≤
        2560 / (S9 : ℝ) := by
      have := mul_le_mul heU hpoly (by unfold gam; positivity) (by unfold S9; positivity)
      linarith [show (16 : ℝ) / (S9 : ℝ) * 160 = 2560 / (S9 : ℝ) by ring]
    have h3 := mul_le_mul h1 h2 (by unfold gam; positivity) (by norm_num)
    have hrew : Real.pi / 2 * (4 : ℝ) ^ ((2 : ℝ) / 3) * Real.exp (-gam * (27 / 2 : ℝ)) *
        ((27 / 2 : ℝ) ^ 2 / gam + 2 * (27 / 2 : ℝ) / gam ^ 2 + 2 / gam ^ 3) =
        (Real.pi / 2 * (4 : ℝ) ^ ((2 : ℝ) / 3)) *
        (Real.exp (-gam * (27 / 2 : ℝ)) * ((27 / 2 : ℝ) ^ 2 / gam + 2 * (27 / 2 : ℝ) / gam ^ 2 + 2 / gam ^ 3)) := by ring
    rw [hrew]
    have hS9pos : (0 : ℝ) < (S9 : ℝ) := by unfold S9; norm_num
    linarith [show (6 : ℝ) * (2560 / (S9 : ℝ)) = 15360 / (S9 : ℝ) by ring,
      show (15360 : ℝ) / (S9 : ℝ) ≤ 16000 / (S9 : ℝ) by exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hS9pos)]
  have hG_cont : Continuous G := by
    unfold G
    refine (by fun_prop : Continuous _).mul ?_
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (f := fun u θ => ((Afn u) ^ 2 * (Real.cos θ) ^ 2 + (Bfn u) ^ 2 * (Real.sin θ) ^ 2) ^ ((2 : ℝ) / 3)) ?_ 0 (Real.pi / 2)
    exact (((by unfold Afn; fun_prop : Continuous _).pow 2 |>.mul ((Real.continuous_cos.comp continuous_snd).pow 2)).add
      ((by unfold Bfn; fun_prop : Continuous _).pow 2 |>.mul ((Real.continuous_sin.comp continuous_snd).pow 2))).rpow_const
      fun _ => Or.inr (by norm_num)
  have hu_split : (∫ u in Ioi (0 : ℝ), G u) =
      (∫ u in (0 : ℝ)..(3 / 2 : ℝ), G u) + (∫ u in (3 / 2 : ℝ)..(27 / 2 : ℝ), G u) + (∫ u in Ioi (27 / 2 : ℝ), G u) := by
    have hu1 : Ioi (0 : ℝ) = Ioc (0 : ℝ) (27 / 2) ∪ Ioi (27 / 2 : ℝ) := (Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
    have hu2 : Ioc (0 : ℝ) (27 / 2) = Ioc (0 : ℝ) (3 / 2) ∪ Ioc (3 / 2 : ℝ) (27 / 2) :=
      (Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)).symm
    rw [hu1, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hG_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self) htail.1,
      hu2, setIntegral_union (Ioc_disjoint_Ioc_of_le (le_refl _)) measurableSet_Ioc
      (hG_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (hG_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self),
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 3 / 2),
      ← intervalIntegral.integral_of_le (by norm_num : (3 / 2 : ℝ) ≤ 27 / 2)]
  rw [hu_split]
  have hG_nn : 0 ≤ (∫ u in (0 : ℝ)..(3 / 2 : ℝ), G u) + (∫ u in (3 / 2 : ℝ)..(27 / 2 : ℝ), G u) +
      (∫ u in Ioi (27 / 2 : ℝ), G u) := by
    rw [← hu_split]
    exact setIntegral_nonneg measurableSet_Ioi fun u _ => mul_nonneg (le_of_lt (Real.exp_pos _))
      (intervalIntegral.integral_nonneg (by positivity) fun _ _ => Real.rpow_nonneg (by positivity) _)
  -- Block 1: [0, 3/2]
  have hb1 := linExpBlock2D_sound
    110088000000 0 8729478000 0 false 1454913000000
    215688037500 0 0 8949288489 true 1491548081500 1251000000000
    5976064 5976063873 17904287 17904288 71570
    4 0 3 1500 gam 0 (3 / 500)
    (by norm_num) (by norm_num) (by unfold gam; norm_num) Afn Bfn
    (fun j s => by dsimp only [Afn, ap, bp]; simp; ring)
    (fun j s => by dsimp only [Bfn, ap, bp]; simp; ring)
    (fun j => by
      have h1 := nat_div_le_real_div (4 * (0 + j * 3) * S9) 1500 (by norm_num)
      have hS9 : (0 : ℝ) < (S9 : ℝ) := by unfold S9; norm_num
      calc (((4 * (0 + j * 3) * S9) / 1500 : ℕ) : ℝ) / S9
          ≤ ((4 * (0 + j * 3) * S9 : ℕ) : ℝ) / 1500 / S9 := div_le_div_of_nonneg_right h1 (le_of_lt hS9)
        _ = gam * (0 + (j : ℝ) * (3 / 500)) := by unfold gam S9; push_cast; ring)
    (by unfold expMom gam S9; norm_num) (by unfold expMom gam; norm_num)
    (by unfold expMom gam; norm_num) (by unfold expMom gam; norm_num) (by unfold expMom gam; norm_num)
    250 0 0
  -- Block 2: [3/2, 27/2]
  have hb2 := linExpBlock2D_sound
    229245750000 0 5819652000 0 false 145491300000
    21568803750 223732212225 0 5966192326 true 149154808150 125100000000
    38952047 38952046154 772116443 772116444 20497938
    4 75 2 150 gam (3 / 2) (1 / 25)
    (by norm_num) (by norm_num) (by unfold gam; norm_num) Afn Bfn
    (fun j s => by dsimp only [Afn, ap, bp]; simp; ring)
    (fun j s => by dsimp only [Bfn, ap, bp]; simp; ring)
    (fun j => by
      have h1 := nat_div_le_real_div (4 * (75 + j * 2) * S9) 150 (by norm_num)
      have hS9 : (0 : ℝ) < (S9 : ℝ) := by unfold S9; norm_num
      calc (((4 * (75 + j * 2) * S9) / 150 : ℕ) : ℝ) / S9
          ≤ ((4 * (75 + j * 2) * S9 : ℕ) : ℝ) / 150 / S9 := div_le_div_of_nonneg_right h1 (le_of_lt hS9)
        _ = gam * (3 / 2 + (j : ℝ) * (1 / 25)) := by unfold gam S9; push_cast; ring)
    (by unfold expMom gam S9; norm_num) (by unfold expMom gam; norm_num)
    (by unfold expMom gam; norm_num) (by unfold expMom gam; norm_num) (by unfold expMom gam; norm_num)
    300 0 0
  exact combine_slidingOpt
    (strip_zero_acc (by norm_num) (by norm_num) hb1)
    (strip_zero_acc (by norm_num) (by norm_num) hb2)
    htail_num hG_nn slidingOptTot9_cert

end GlenStokesIceLaw.NumCert
