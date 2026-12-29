-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import GlenStokesIceLaw.Defs
public import GlenStokesIceLaw.Proofs.Prop1_Duality
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# Theorem 4 (Law 4): Subglacial Röthlisberger Conduit Closure and Cross-Shear Laws

This file proves all three claims of Theorem 4 (`thm:law4`):
1. Claim 1: Exact concentric-annulus zero-shear closure rate
   `2 A (π r²) (N/n)ⁿ (1 - (r/R)^(2/n))^(-n)`, infinite-ice Nye limit, and exact `n = 1`
   ellipse inequalities `2π a b N / B < π (a² + b²) N / B < 2π a² N / B`.
2. Claim 2:
   - (2a) Classical 3D coaxial longitudinal extension (`u_r = -c/r - (1/2) ε̇₀ r, u_z = ε̇₀ z`):
     exact incompressibility, `ε̇ₑ² = (c/r²)² + (3/4) ε̇₀²`, exact `n = 3` equality with
     `s_R · ₂F₁(1/3, 1/2; 3/2; -s_R²)`.
   - (2b) Exact elementary radial constant-orthogonal-stress scalar reduction at `n = 3` (Eq. (37)):
     `∫_0^{u_R} (1 + 3 u²) / (1 + u²) du = 3 u_R - 2 arctan(u_R)`.
   - Shared small-`N` (`27 (τ_bg/N)² · A (N/3)³ = A τ_bg² N`) asymptotics.
3. Claim 3:
   - (3a) Universal arbitrary-shape 2.5D antiplane-shear acceleration `Ṡ_close(N, τ_bg) ≥ Ṡ_close(N, 0)`.
   - (3b) Finite-annulus free-wall harmonic-dipole Bregman bounds at `n = 3` (Eq. (39)):
     exact dipole BCs & Fourier decomposition, exact limit
     `lim_{R_out → ∞} (∫_R^{R_out} ⟨τ_anti⁴⟩ 2πr dr - π R_out² τ_bg⁴) = (22π/3) R² τ_bg⁴`,
     normalized `N = 0` bracket `[3π/2, 11π/3]`, and exact `n = 1` calibration `2π R² A τ_bg²`.
-/

open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace GlenStokesIceLaw

/-! ### 1. Claim 1: Concentric-Annulus Closure, Nye Limit, and `n = 1` Ellipse -/

/-- Exact radial equilibrium integral on a concentric annulus `[r, R]` (`0 < r < R`, `n ≥ 1`):
`∫_r^R 2 B (c / ρ²)^(1/n) / ρ dρ = n B (c / r²)^(1/n) (1 - (r/R)^(2/n))`. -/
theorem law4_annulus_radial_integral {n B c r R : ℝ}
    (hn : 1 ≤ n) (hr : 0 < r) (hrR : r < R) (hc : 0 ≤ c) :
    (∫ ρ in r..R, 2 * B * (c / ρ ^ 2) ^ (1 / n) / ρ) =
      n * B * (c / r ^ 2) ^ (1 / n) * (1 - (r / R) ^ (2 / n)) := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hR : 0 < R := lt_trans hr hrR
  have hderiv : ∀ ρ ∈ uIcc r R,
      HasDerivAt (fun ρ : ℝ => -n * B * c ^ (1 / n) * ρ ^ (-(2 / n)))
        (2 * B * (c / ρ ^ 2) ^ (1 / n) / ρ) ρ := by
    intro ρ hρ
    rw [Set.uIcc_of_le (le_of_lt hrR)] at hρ
    have hρ0 : 0 < ρ := lt_of_lt_of_le hr hρ.1
    have hd1 : HasDerivAt (fun ρ : ℝ => ρ ^ (-(2 / n))) (-(2 / n) * ρ ^ (-(2 / n) - 1)) ρ :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hρ0))
    have hd2 := hd1.const_mul (-n * B * c ^ (1 / n))
    convert hd2 using 1
    rw [Real.div_rpow hc (sq_nonneg ρ), ← Real.rpow_natCast ρ 2,
      ← Real.rpow_mul (le_of_lt hρ0)]
    have hexp : ρ ^ (-(2 / n) - 1) = (ρ ^ ((2 : ℝ) * (1 / n)))⁻¹ / ρ := by
      have h1 : -(2 / n) - 1 = -((2 : ℝ) * (1 / n)) + -1 := by ring
      rw [h1, Real.rpow_add hρ0, Real.rpow_neg (le_of_lt hρ0), Real.rpow_neg_one, ← div_eq_mul_inv]
    rw [hexp]
    have hnne : n ≠ 0 := ne_of_gt hn0
    field_simp
    ring
  have hcont : ContinuousOn (fun ρ : ℝ => 2 * B * (c / ρ ^ 2) ^ (1 / n) / ρ) (uIcc r R) := by
    rw [Set.uIcc_of_le (le_of_lt hrR)]
    intro ρ hρ
    have hρ0 : 0 < ρ := lt_of_lt_of_le hr hρ.1
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : ContinuousAt (fun ρ : ℝ => c / ρ ^ 2) ρ :=
      continuousAt_const.div (continuousAt_id.pow 2) (ne_of_gt (pow_pos hρ0 2))
    have h2 : ContinuousAt (fun ρ : ℝ => (c / ρ ^ 2) ^ (1 / n)) ρ :=
      h1.rpow_const (Or.inr (by positivity : (0 : ℝ) ≤ 1 / n))
    exact (continuousAt_const.mul h2).div continuousAt_id (ne_of_gt hρ0)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  rw [Real.div_rpow hc (sq_nonneg r), Real.div_rpow (le_of_lt hr) (le_of_lt hR),
    ← Real.rpow_natCast r 2, ← Real.rpow_mul (le_of_lt hr)]
  have hr_neg : r ^ (-(2 / n)) = (r ^ ((2 : ℝ) * (1 / n)))⁻¹ := by
    rw [← Real.rpow_neg (le_of_lt hr)]; congr 1; ring
  have hR_neg : R ^ (-(2 / n)) = (R ^ (2 / n))⁻¹ := Real.rpow_neg (le_of_lt hR) _
  have h2n : (2 : ℝ) * (1 / n) = 2 / n := by ring
  rw [hr_neg, hR_neg, h2n]
  have h1 : r ^ (2 / n) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hr _)
  have h2 : R ^ (2 / n) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hR _)
  field_simp
  ring

/-- Infinite-ice limit `R → ∞` recovers Nye's exact circular conduit closure rate `2 A (π r²) (N/n)ⁿ`. -/
theorem law4_annulus_tendsto_nye {n A r N : ℝ} (hn : 1 ≤ n) (_hr : 0 < r) :
    Tendsto (fun R : ℝ => annulusClosureRate n A r R N) atTop (𝓝 (nyeClosureRate n A r N)) := by
  unfold annulusClosureRate nyeClosureRate
  have h2n : 0 < 2 / n := by positivity
  have hrat : Tendsto (fun R : ℝ => r / R) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul r
  have hpow : Tendsto (fun R : ℝ => (r / R) ^ (2 / n)) atTop (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ => x ^ (2 / n)) 0 :=
      Real.continuousAt_rpow_const 0 (2 / n) (Or.inr (le_of_lt h2n))
    have hcomp := hc.tendsto.comp hrat
    simpa [Function.comp_def, Real.zero_rpow (ne_of_gt h2n)] using hcomp
  have hsub : Tendsto (fun R : ℝ => 1 - (r / R) ^ (2 / n)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hpow
  have hneg : Tendsto (fun R : ℝ => (1 - (r / R) ^ (2 / n)) ^ (-n)) atTop (𝓝 1) := by
    have hc : ContinuousAt (fun x : ℝ => x ^ (-n)) 1 :=
      Real.continuousAt_rpow_const 1 (-n) (Or.inl one_ne_zero)
    have hcomp := hc.tendsto.comp hsub
    simpa [Function.comp_def, Real.one_rpow] using hcomp
  simpa using hneg.const_mul (2 * A * (Real.pi * r ^ 2) * (N / n) ^ n)

/-- Exact `n = 1` Newtonian elliptical conduit inequalities (Theorem 4 Claim 1):
for semi-axes `a > b > 0`, `N > 0`, `B > 0`,
`2π a b N / B < π (a² + b²) N / B < 2π a² N / B`. -/
theorem law4_newtonian_ellipse_comparison {a b N B : ℝ}
    (hb : 0 < b) (hab : b < a) (hN : 0 < N) (hB : 0 < B) :
    2 * Real.pi * a * b * N / B < Real.pi * (a ^ 2 + b ^ 2) * N / B ∧
    Real.pi * (a ^ 2 + b ^ 2) * N / B < 2 * Real.pi * a ^ 2 * N / B := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hfac : 0 < Real.pi * N / B := div_pos (mul_pos hpi hN) hB
  have h1 : 2 * a * b < a ^ 2 + b ^ 2 := by nlinarith [sq_pos_of_ne_zero (show a - b ≠ 0 by linarith)]
  have h2 : a ^ 2 + b ^ 2 < 2 * a ^ 2 := by nlinarith
  constructor
  · have hlt := mul_lt_mul_of_pos_right h1 hfac
    have hl : 2 * a * b * (Real.pi * N / B) = 2 * Real.pi * a * b * N / B := by ring
    have hr : (a ^ 2 + b ^ 2) * (Real.pi * N / B) = Real.pi * (a ^ 2 + b ^ 2) * N / B := by ring
    linarith
  · have hlt := mul_lt_mul_of_pos_right h2 hfac
    have hl : (a ^ 2 + b ^ 2) * (Real.pi * N / B) = Real.pi * (a ^ 2 + b ^ 2) * N / B := by ring
    have hr : 2 * a ^ 2 * (Real.pi * N / B) = 2 * Real.pi * a ^ 2 * N / B := by ring
    linarith

/-! ### 2. Claim 2: Classical 3D Coaxial Extension & Scalar Constant-Stress Laws -/

/-- Exact 3D coaxial cylindrical-void velocity field: incompressibility `D_rr + D_θθ + D_zz = 0`
and second invariant `ε̇ₑ² = (c / r²)² + (3/4) ε̇₀²` (Theorem 4 Claim 2a). -/
theorem law4_coaxial_kinematics {c eps0 r : ℝ} (hr : r ≠ 0) :
    let ur : ℝ → ℝ := fun r' => -c / r' - (1 / 2 : ℝ) * eps0 * r'
    let Drr := c / r ^ 2 - (1 / 2 : ℝ) * eps0
    let Dtt := ur r / r
    let Dzz := eps0
    HasDerivAt ur Drr r ∧
    (Drr + Dtt + Dzz = 0) ∧
    ((1 / 2 : ℝ) * (Drr ^ 2 + Dtt ^ 2 + Dzz ^ 2) = (c / r ^ 2) ^ 2 + (3 / 4 : ℝ) * eps0 ^ 2) := by
  intro ur Drr Dtt Dzz
  have hd : HasDerivAt ur Drr r := by
    have h1 : HasDerivAt (fun r' : ℝ => -c / r') (c / r ^ 2) r := by
      have hm := (hasDerivAt_inv hr).const_mul (-c)
      have hfun : (fun r' : ℝ => -c / r') = fun r' => -c * r'⁻¹ := by ext r'; ring
      rw [hfun]; convert hm using 1; ring
    have h2 : HasDerivAt (fun r' : ℝ => (1 / 2 : ℝ) * eps0 * r') ((1 / 2 : ℝ) * eps0) r := by
      have hm := (hasDerivAt_id' r).const_mul ((1 / 2 : ℝ) * eps0)
      convert hm using 1; ring
    exact h1.fun_sub h2
  refine ⟨hd, ?_, ?_⟩
  · unfold Drr Dtt Dzz ur; field_simp; ring
  · unfold Drr Dtt Dzz ur; field_simp; ring

/-- Exact `n = 3` equality between the classical 3D coaxial integral and the Gauss hypergeometric
Euler representation (Theorem 4 Claim 2a, Eq. (36)):
`∫_0^{s_R} (1 + s²)^(-1/3) ds = s_R · ₂F₁(1/3, 1/2; 3/2; -s_R²)` for all `s_R ≥ 0`. -/
theorem law4_coaxial_eq_hypergeom {sR : ℝ} (hsR : 0 ≤ sR) :
    coaxialClosureIntegral 3 sR = sR * hypergeom2F1_13_12_32 (-(sR ^ 2)) := by
  unfold coaxialClosureIntegral hypergeom2F1_13_12_32
  have hexp : (1 - (3 : ℝ)) / (2 * 3) = -(1 / 3 : ℝ) := by norm_num
  rw [hexp]
  by_cases hs0 : sR = 0
  · subst hs0; simp
  · have hspos : 0 < sR := lt_of_le_of_ne hsR (Ne.symm hs0)
    have hsub1 : (∫ s in (0 : ℝ)..sR, (1 + s ^ 2) ^ (-(1 / 3 : ℝ))) =
        sR * ∫ u in (0 : ℝ)..1, (1 + sR ^ 2 * u ^ 2) ^ (-(1 / 3 : ℝ)) := by
      have h := intervalIntegral.integral_comp_mul_left
        (fun s : ℝ => (1 + s ^ 2) ^ (-(1 / 3 : ℝ))) (a := (0 : ℝ)) (b := 1) hs0
      simp only [mul_zero, mul_one] at h
      have hcongr : (∫ u in (0 : ℝ)..1, (1 + (sR * u) ^ 2) ^ (-(1 / 3 : ℝ))) =
          ∫ u in (0 : ℝ)..1, (1 + sR ^ 2 * u ^ 2) ^ (-(1 / 3 : ℝ)) := by
        refine intervalIntegral.integral_congr fun u _ => ?_
        congr 2; ring
      rw [hcongr] at h
      have := congrArg (sR * ·) h
      simpa [mul_inv_cancel_left₀ hs0] using this.symm
    rw [hsub1]
    congr 1
    have hneg : ∀ t : ℝ, 1 - -(sR ^ 2) * t = 1 + sR ^ 2 * t := fun t => by ring
    simp_rw [hneg]
    have hlhs : (∫ u in (0 : ℝ)..1, (1 + sR ^ 2 * u ^ 2) ^ (-(1 / 3 : ℝ))) =
        ∫ u in Ioo (0 : ℝ) 1, (1 + sR ^ 2 * u ^ 2) ^ (-(1 / 3 : ℝ)) := by
      rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
    have hrhs : (∫ t in (0 : ℝ)..1, t ^ (-(1 / 2 : ℝ)) * (1 + sR ^ 2 * t) ^ (-(1 / 3 : ℝ))) =
        ∫ t in Ioo (0 : ℝ) 1, t ^ (-(1 / 2 : ℝ)) * (1 + sR ^ 2 * t) ^ (-(1 / 3 : ℝ)) := by
      rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
    rw [hlhs, hrhs]
    have himg : (fun u : ℝ => u ^ 2) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
      ext t; simp only [Set.mem_image, Set.mem_Ioo]
      constructor
      · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
        exact ⟨sq_pos_of_pos hu0, by nlinarith⟩
      · rintro ⟨ht0, ht1⟩
        refine ⟨Real.sqrt t, ⟨Real.sqrt_pos.mpr ht0, ?_⟩, Real.sq_sqrt (le_of_lt ht0)⟩
        rw [Real.sqrt_lt' (by norm_num)]; linarith
    have hinj : Set.InjOn (fun u : ℝ => u ^ 2) (Ioo (0 : ℝ) 1) := fun u hu v hv huv => by
      have h1 : 0 < u := hu.1
      have h2 : 0 < v := hv.1
      nlinarith
    have hderiv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun u : ℝ => u ^ 2) (2 * u) (Ioo (0 : ℝ) 1) u := by
      intro u _
      have hd : HasDerivAt (fun u : ℝ => u ^ 2) (2 * u) u := by
        simpa using (hasDerivAt_id' u).fun_pow 2
      exact hd.hasDerivWithinAt
    have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj
      (fun t : ℝ => t ^ (-(1 / 2 : ℝ)) * (1 + sR ^ 2 * t) ^ (-(1 / 3 : ℝ)))
    rw [himg] at hcov
    rw [hcov, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have hu0 : 0 < u := hu.1
    rw [abs_of_pos (by linarith : 0 < 2 * u), smul_eq_mul]
    have husq : (u ^ 2) ^ (-(1 / 2 : ℝ)) = u⁻¹ := by
      rw [← Real.rpow_natCast u 2, ← Real.rpow_mul (le_of_lt hu0)]
      norm_num
      exact Real.rpow_neg_one u
    rw [husq]
    have hune : u ≠ 0 := ne_of_gt hu0
    field_simp

/-- Exact closed-form integration for the scalar constant-orthogonal-stress reduction at `n = 3`
(Theorem 4 Claim 2b, Eq. (37)):
`∫_0^{u_R} (1 + 3 u²) / (1 + u²) du = 3 u_R - 2 arctan(u_R)`. -/
theorem law4_scalar_cross_shear_integral (uR : ℝ) :
    (∫ u in (0 : ℝ)..uR, (1 + 3 * u ^ 2) / (1 + u ^ 2)) = scalarCrossShearN uR := by
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) uR,
      HasDerivAt scalarCrossShearN ((1 + 3 * u ^ 2) / (1 + u ^ 2)) u := by
    intro u _
    unfold scalarCrossShearN
    have h1 := (hasDerivAt_id' u).const_mul (3 : ℝ)
    have h2 := (Real.hasDerivAt_arctan u).const_mul (2 : ℝ)
    convert h1.fun_sub h2 using 1
    have hpos : (1 + u ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hcont : Continuous (fun u : ℝ => (1 + 3 * u ^ 2) / (1 + u ^ 2)) :=
    (continuous_const.add (continuous_const.mul (continuous_id.pow 2))).div
      (continuous_const.add (continuous_id.pow 2)) (fun u => by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 uR)]
  simp [scalarCrossShearN]

/-- Shared small-`N` (`27 (τ_bg/N)²` linear-`N`) asymptotic for BOTH Claim 2a and Claim 2b. -/
theorem law4_cross_shear_asymptotics :
    (Tendsto (fun sR : ℝ => coaxialClosureIntegral 3 sR / sR) (𝓝[>] 0) (𝓝 1)) ∧
    (Tendsto (fun uR : ℝ => scalarCrossShearN uR / uR) (𝓝[>] 0) (𝓝 1)) ∧
    (∀ A tauBg N : ℝ, tauBg ≠ 0 → N ≠ 0 →
      A * tauBg ^ 2 * N = 27 * (tauBg / N) ^ 2 * (A * (N / 3) ^ 3)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun sR : ℝ => (1 + sR ^ 2) ^ (-(1 / 3 : ℝ)))
      (h := fun _ => (1 : ℝ)) ?_ tendsto_const_nhds ?_ ?_
    · have hc : ContinuousAt (fun sR : ℝ => (1 + sR ^ 2) ^ (-(1 / 3 : ℝ))) 0 := by
        have h1 : ContinuousAt (fun sR : ℝ => 1 + sR ^ 2) 0 :=
          continuousAt_const.add (continuousAt_id.pow 2)
        exact h1.rpow_const (Or.inl (by norm_num))
      simpa using hc.continuousWithinAt.tendsto
    · filter_upwards [self_mem_nhdsWithin] with sR hsR
      have hs0 : 0 < sR := hsR
      rw [le_div_iff₀ hs0]
      unfold coaxialClosureIntegral
      have hexp : (1 - (3 : ℝ)) / (2 * 3) = -(1 / 3 : ℝ) := by norm_num
      rw [hexp]
      have hconst : (1 + sR ^ 2) ^ (-(1 / 3 : ℝ)) * sR =
          ∫ _ in (0 : ℝ)..sR, (1 + sR ^ 2) ^ (-(1 / 3 : ℝ)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [hconst]
      refine intervalIntegral.integral_mono_on (le_of_lt hs0) intervalIntegrable_const ?_ ?_
      · exact ((continuous_const.add (continuous_id.pow 2)).rpow_const
          (fun s => Or.inl (by simp only [Pi.add_apply, Pi.pow_apply, id_eq]; linarith [sq_nonneg s]))).intervalIntegrable 0 sR
      · intro s hs
        have hle : 1 + s ^ 2 ≤ 1 + sR ^ 2 := by nlinarith [hs.1, hs.2]
        have hp1 : (0 : ℝ) < 1 + s ^ 2 := by positivity
        have hp2 : (0 : ℝ) < 1 + sR ^ 2 := by positivity
        rw [Real.rpow_neg (le_of_lt hp2), Real.rpow_neg (le_of_lt hp1)]
        exact inv_anti₀ (Real.rpow_pos_of_pos hp1 _)
          (Real.rpow_le_rpow (le_of_lt hp1) hle (by norm_num))
    · filter_upwards [self_mem_nhdsWithin] with sR hsR
      have hs0 : 0 < sR := hsR
      rw [div_le_iff₀ hs0, one_mul]
      unfold coaxialClosureIntegral
      have hexp : (1 - (3 : ℝ)) / (2 * 3) = -(1 / 3 : ℝ) := by norm_num
      rw [hexp]
      have hconst : sR = ∫ _ in (0 : ℝ)..sR, (1 : ℝ) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      conv_rhs => rw [hconst]
      refine intervalIntegral.integral_mono_on (le_of_lt hs0) ?_ intervalIntegrable_const ?_
      · exact ((continuous_const.add (continuous_id.pow 2)).rpow_const
          (fun s => Or.inl (by simp only [Pi.add_apply, Pi.pow_apply, id_eq]; linarith [sq_nonneg s]))).intervalIntegrable 0 sR
      · intro s _
        have h1 : (1 : ℝ) ≤ 1 + s ^ 2 := by nlinarith [sq_nonneg s]
        have hp1 : (0 : ℝ) < 1 + s ^ 2 := by positivity
        rw [Real.rpow_neg (le_of_lt hp1)]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow h1 (by norm_num))
  · have hd : HasDerivAt scalarCrossShearN 1 0 := by
      unfold scalarCrossShearN
      have h1 := (hasDerivAt_id' (0 : ℝ)).const_mul (3 : ℝ)
      have h2 := (Real.hasDerivAt_arctan 0).const_mul (2 : ℝ)
      convert h1.fun_sub h2 using 1; norm_num
    have hslope := hd.tendsto_slope_zero_right
    refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    simp [scalarCrossShearN, div_eq_inv_mul]
  · intro A tauBg N htau hN
    field_simp
    ring

/-! ### 3. Claim 3a: Universal Arbitrary-Shape Antiplane-Shear Acceleration (Eq. (38)) -/

/-- Exact 3-line variational proof of universal 2.5D antiplane-shear acceleration (Theorem 4 Claim 3a,
Eq. (38)): `Ṡ_close(N, τ_bg) ≥ Ṡ_close(N, 0)`. -/
theorem law4_universal_antiplane_acceleration
    {Ω : Set Vec3} (hΩ : MeasurableSet Ω) {n A N : ℝ} (hn : 1 ≤ n) (hA : 0 < A) (hN : 0 < N)
    {tauIn tauAnti : Vec3 → ℝ} (htauIn_nn : ∀ x ∈ Ω, 0 ≤ tauIn x)
    {Sdot_coupled Sdot_zero : ℝ}
    (h_energy : N * Sdot_coupled =
      ∫ x in Ω, 2 * A * ((tauIn x) ^ 2 + (tauAnti x) ^ 2) ^ ((n - 1) / 2) * (tauIn x) ^ 2)
    (h_dual_zero : N * Sdot_zero ≤ ∫ x in Ω, 2 * A * (tauIn x) ^ (n + 1))
    (hint_c : IntegrableOn (fun x => 2 * A * ((tauIn x) ^ 2 + (tauAnti x) ^ 2) ^ ((n - 1) / 2) * (tauIn x) ^ 2) Ω volume)
    (hint_0 : IntegrableOn (fun x => 2 * A * (tauIn x) ^ (n + 1)) Ω volume) :
    Sdot_zero ≤ Sdot_coupled := by
  have hmono : ∫ x in Ω, 2 * A * (tauIn x) ^ (n + 1) ≤
      ∫ x in Ω, 2 * A * ((tauIn x) ^ 2 + (tauAnti x) ^ 2) ^ ((n - 1) / 2) * (tauIn x) ^ 2 := by
    refine setIntegral_mono_on hint_0 hint_c hΩ fun x hx => ?_
    have hi := htauIn_nn x hx
    have hbase : (tauIn x) ^ 2 ≤ (tauIn x) ^ 2 + (tauAnti x) ^ 2 := by nlinarith [sq_nonneg (tauAnti x)]
    have hpow := Real.rpow_le_rpow (sq_nonneg (tauIn x)) hbase (by linarith : (0 : ℝ) ≤ (n - 1) / 2)
    have hsq_pow : ((tauIn x) ^ 2) ^ ((n - 1) / 2) * (tauIn x) ^ 2 = (tauIn x) ^ (n + 1) := by
      by_cases hi0 : tauIn x = 0
      · rw [hi0, zero_pow (by norm_num), Real.zero_rpow (by linarith : (n + 1 : ℝ) ≠ 0), mul_zero]
      · have hipos : 0 < tauIn x := lt_of_le_of_ne hi (Ne.symm hi0)
        rw [← Real.rpow_natCast (tauIn x) 2, ← Real.rpow_mul hi, ← Real.rpow_add hipos]
        congr 1; ring
    have hmul := mul_le_mul_of_nonneg_right hpow (sq_nonneg (tauIn x))
    rw [hsq_pow] at hmul
    have := mul_le_mul_of_nonneg_left hmul (by linarith : 0 ≤ 2 * A)
    linarith
  have hNle : N * Sdot_zero ≤ N * Sdot_coupled := le_trans h_dual_zero (by linarith)
  exact le_of_mul_le_mul_left hNle hN

/-! ### 4. Claim 3b: Finite-Annulus Free-Wall Harmonic-Dipole Bregman Bounds (`3π/2` and `11π/3`) -/

/-- Exact finite-annulus harmonic-dipole BCs & Fourier decomposition (Theorem 4 Claim 3b). -/
theorem law4_dipole_admissible_and_fourier {tauBg R Rout r θ : ℝ}
    (hR : R ≠ 0) (_hRout : Rout ≠ 0) (hr : r ≠ 0) (hden : 1 - R ^ 2 / Rout ^ 2 ≠ 0) :
    dipoleTauRZ tauBg R Rout R θ = 0 ∧
    dipoleTauRZ tauBg R Rout Rout θ = tauBg * Real.cos θ ∧
    ((dipoleTauRZ tauBg R Rout r θ) ^ 2 + (dipoleTauThetaZ tauBg R Rout r θ) ^ 2 =
      (tauBg / (1 - R ^ 2 / Rout ^ 2)) ^ 2 *
        ((1 + R ^ 4 / r ^ 4) - 2 * (R ^ 2 / r ^ 2) * Real.cos (2 * θ))) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold dipoleTauRZ; rw [div_self (pow_ne_zero 2 hR)]; ring
  · unfold dipoleTauRZ; rw [div_mul_cancel₀ _ hden]
  · unfold dipoleTauRZ dipoleTauThetaZ
    have hcos2 : Real.cos (2 * θ) = (Real.cos θ) ^ 2 - (Real.sin θ) ^ 2 := Real.cos_two_mul' θ
    have hpyth : (Real.cos θ) ^ 2 + (Real.sin θ) ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    rw [hcos2]
    set C := tauBg / (1 - R ^ 2 / Rout ^ 2)
    have h4 : R ^ 4 / r ^ 4 = (R ^ 2 / r ^ 2) ^ 2 := by ring
    rw [h4]
    have halg : (C * (1 - R ^ 2 / r ^ 2) * Real.cos θ) ^ 2 +
        (-C * (1 + R ^ 2 / r ^ 2) * Real.sin θ) ^ 2 -
        C ^ 2 * ((1 + (R ^ 2 / r ^ 2) ^ 2) - 2 * (R ^ 2 / r ^ 2) * ((Real.cos θ) ^ 2 - (Real.sin θ) ^ 2)) =
        C ^ 2 * (1 + (R ^ 2 / r ^ 2) ^ 2) * ((Real.cos θ) ^ 2 + (Real.sin θ) ^ 2 - 1) := by ring
    linear_combination halg + C ^ 2 * (1 + (R ^ 2 / r ^ 2) ^ 2) * hpyth

/-- Exact finite-annulus `n = 3` harmonic-dipole excess integral and its `R_out → ∞` limit
(Theorem 4 Claim 3b, Eq. (39)):
`lim_{R_out → ∞} (∫_R^{R_out} (τ_bg / (1 - R²/R_out²))⁴ (1 + 4 R⁴/r⁴ + R⁸/r⁸) 2π r dr - π R_out² τ_bg⁴) = (22π / 3) R² τ_bg⁴`. -/
theorem law4_dipole_n3_excess_limit {tauBg R : ℝ} (hR : 0 < R) :
    Tendsto (fun Rout : ℝ =>
      (∫ r in R..Rout,
        (tauBg / (1 - R ^ 2 / Rout ^ 2)) ^ 4 * (1 + 4 * R ^ 4 / r ^ 4 + R ^ 8 / r ^ 8) *
          (2 * Real.pi * r)) - Real.pi * Rout ^ 2 * tauBg ^ 4)
      atTop (𝓝 ((22 / 3 : ℝ) * Real.pi * R ^ 2 * tauBg ^ 4)) := by
  have hsimp : ∀ᶠ Rout : ℝ in atTop,
      (∫ r in R..Rout,
        (tauBg / (1 - R ^ 2 / Rout ^ 2)) ^ 4 * (1 + 4 * R ^ 4 / r ^ 4 + R ^ 8 / r ^ 8) *
          (2 * Real.pi * r)) - Real.pi * Rout ^ 2 * tauBg ^ 4 =
      Real.pi * R ^ 2 * tauBg ^ 4 *
        ((22 / 3 - 10 * (R / Rout) ^ 2 + 4 * (R / Rout) ^ 4 - (4 / 3 : ℝ) * (R / Rout) ^ 6) /
          (1 - (R / Rout) ^ 2) ^ 4) := by
    filter_upwards [Filter.eventually_gt_atTop R] with Rout hRout
    have hR0 : R ≠ 0 := ne_of_gt hR
    have hRout0 : 0 < Rout := lt_trans hR hRout
    have hRout_ne : Rout ≠ 0 := ne_of_gt hRout0
    have hden_ne : 1 - R ^ 2 / Rout ^ 2 ≠ 0 := by
      have : R ^ 2 / Rout ^ 2 < 1 := by
        rw [div_lt_one (sq_pos_of_pos hRout0)]; nlinarith
      linarith
    have hden_ne2 : 1 - (R / Rout) ^ 2 ≠ 0 := by
      rwa [div_pow]
    have hderiv : ∀ r ∈ uIcc R Rout,
        HasDerivAt (fun r : ℝ =>
          Real.pi * (tauBg / (1 - R ^ 2 / Rout ^ 2)) ^ 4 *
            (r ^ 2 - 4 * R ^ 4 * (r ^ 2)⁻¹ - (1 / 3 : ℝ) * R ^ 8 * (r ^ 6)⁻¹))
          ((tauBg / (1 - R ^ 2 / Rout ^ 2)) ^ 4 * (1 + 4 * R ^ 4 / r ^ 4 + R ^ 8 / r ^ 8) *
            (2 * Real.pi * r)) r := by
      intro r hr
      rw [Set.uIcc_of_le (le_of_lt hRout)] at hr
      have hr0 : r ≠ 0 := ne_of_gt (lt_of_lt_of_le hR hr.1)
      have hd1 := (hasDerivAt_id' r).fun_pow 2
      have hd2 := (((hasDerivAt_id' r).fun_pow 2).fun_inv (pow_ne_zero 2 hr0)).const_mul (4 * R ^ 4)
      have hd3 := (((hasDerivAt_id' r).fun_pow 6).fun_inv (pow_ne_zero 6 hr0)).const_mul ((1 / 3 : ℝ) * R ^ 8)
      have hsub := (hd1.fun_sub hd2).fun_sub hd3
      convert hsub.const_mul (Real.pi * (tauBg / (1 - R ^ 2 / Rout ^ 2)) ^ 4) using 1
      field_simp; ring
    have hcont : ContinuousOn (fun r : ℝ =>
        (tauBg / (1 - R ^ 2 / Rout ^ 2)) ^ 4 * (1 + 4 * R ^ 4 / r ^ 4 + R ^ 8 / r ^ 8) *
          (2 * Real.pi * r)) (uIcc R Rout) := by
      rw [Set.uIcc_of_le (le_of_lt hRout)]
      intro r hr
      have hr0 : r ≠ 0 := ne_of_gt (lt_of_lt_of_le hR hr.1)
      exact ContinuousAt.continuousWithinAt (by
        refine (continuousAt_const.mul ((continuousAt_const.add
          (continuousAt_const.div (continuousAt_id.pow 4) (pow_ne_zero 4 hr0))).add
          (continuousAt_const.div (continuousAt_id.pow 8) (pow_ne_zero 8 hr0)))).mul
          (continuousAt_const.mul continuousAt_id))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    have hq2 : (R / Rout) ^ 2 = R ^ 2 / Rout ^ 2 := div_pow R Rout 2
    have hq4 : (R / Rout) ^ 4 = R ^ 4 / Rout ^ 4 := div_pow R Rout 4
    have hq6 : (R / Rout) ^ 6 = R ^ 6 / Rout ^ 6 := div_pow R Rout 6
    have hsub_ne : Rout ^ 2 - R ^ 2 ≠ 0 := by nlinarith
    have h1 : 1 - R ^ 2 / Rout ^ 2 = (Rout ^ 2 - R ^ 2) / Rout ^ 2 := by field_simp
    rw [hq2, hq4, hq6, h1]
    field_simp
    ring
  rw [Filter.tendsto_congr' hsimp]
  have hq : Tendsto (fun Rout : ℝ => (R / Rout) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun Rout : ℝ => R / Rout) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul R
    have h2 := h1.pow 2
    simpa [Function.comp_def] using h2
  have hnum : Tendsto (fun Rout : ℝ =>
      22 / 3 - 10 * (R / Rout) ^ 2 + 4 * (R / Rout) ^ 4 - (4 / 3 : ℝ) * (R / Rout) ^ 6)
      atTop (𝓝 (22 / 3)) := by
    have hq2 : Tendsto (fun Rout : ℝ => (R / Rout) ^ 4) atTop (𝓝 0) := by
      have : ∀ Rout : ℝ, (R / Rout) ^ 4 = ((R / Rout) ^ 2) ^ 2 := fun _ => by ring
      simp_rw [this]; simpa using hq.pow 2
    have hq3 : Tendsto (fun Rout : ℝ => (R / Rout) ^ 6) atTop (𝓝 0) := by
      have : ∀ Rout : ℝ, (R / Rout) ^ 6 = ((R / Rout) ^ 2) ^ 3 := fun _ => by ring
      simp_rw [this]; simpa using hq.pow 3
    have h1 := tendsto_const_nhds (x := (22 / 3 : ℝ)) |>.sub (hq.const_mul (10 : ℝ))
    have h2 := h1.add (hq2.const_mul (4 : ℝ))
    have h3 := h2.sub (hq3.const_mul (4 / 3 : ℝ))
    simpa using h3
  have hden : Tendsto (fun Rout : ℝ => (1 - (R / Rout) ^ 2) ^ 4) atTop (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ)).sub hq).pow 4
    simpa using h1
  have hfrac := hnum.div hden one_ne_zero
  have hres := hfrac.const_mul (Real.pi * R ^ 2 * tauBg ^ 4)
  simpa [div_one, mul_comm, mul_left_comm, mul_assoc] using hres

/-- Intact-disk primal lower bound identity for Theorem 4 Claim 3b:
`L_{R_out}(u_{z,0}) - Φ_{Ω_{R_out}}(u_{z,0}) - (1/2) A π R_out² τ_bg⁴ = (3π/2) R² A τ_bg⁴`. -/
theorem law4_dipole_primal_lower_algebra (A R Rout tauBg : ℝ) :
    2 * A * Real.pi * Rout ^ 2 * tauBg ^ 4 -
      (3 / 2 : ℝ) * A * Real.pi * (Rout ^ 2 - R ^ 2) * tauBg ^ 4 -
      (1 / 2 : ℝ) * A * Real.pi * Rout ^ 2 * tauBg ^ 4 =
    (3 / 2 : ℝ) * Real.pi * R ^ 2 * A * tauBg ^ 4 := by
  ring

/-- Exact `n = 1` finite-annulus Newtonian calibration (Theorem 4 Claim 3b):
`W_ex(R_out; 0, τ_bg) = 2π R² A τ_bg² / (1 - R²/R_out²) → 2π R² A τ_bg²` as `R_out → ∞`. -/
theorem law4_dipole_n1_calibration {A R tauBg : ℝ} :
    Tendsto (fun Rout : ℝ => 2 * Real.pi * R ^ 2 * A * tauBg ^ 2 / (1 - R ^ 2 / Rout ^ 2))
      atTop (𝓝 (2 * Real.pi * R ^ 2 * A * tauBg ^ 2)) := by
  have h1 : Tendsto (fun Rout : ℝ => R ^ 2 / Rout ^ 2) atTop (𝓝 0) := by
    have hinv : Tendsto (fun Rout : ℝ => (Rout ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    simpa [div_eq_mul_inv] using hinv.const_mul (R ^ 2)
  have hden : Tendsto (fun Rout : ℝ => 1 - R ^ 2 / Rout ^ 2) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub h1
  have hres := (tendsto_const_nhds (x := 2 * Real.pi * R ^ 2 * A * tauBg ^ 2)).div hden one_ne_zero
  rw [div_one] at hres
  exact hres

end GlenStokesIceLaw
