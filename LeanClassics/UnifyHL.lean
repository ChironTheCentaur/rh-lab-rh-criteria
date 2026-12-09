/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/UnifyHL.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
Hardy and Littlewood's criterion on every line Re s = b, for every real b (ε-form):

* `zeroFreeRight_iff_hl_bound`: ζ has no zero with Re s > b iff
  H(x) = ∑_{k ≥ 1} (−x)^k/(k! ζ(2k+1)) = O(x^{b/2−1/2+ε}) for every ε > 0.
  (⇒) for 1/2 ≤ b < 1: m(N) = ∑_{n ≤ N} μ(n)/n = O(N^θ), θ = b − 1 + 2e ∈ (−1, 0) (`UnifySeries`), and
  `HardyLittlewood.abs_Hm_le`. For b ≥ 1: m(N) → 0 (`MoebiusSum`), so m is bounded and Abel summation gives H
  bounded (`abs_Hm_le'`, the θ ≤ 0 form of `abs_Hm_le` with the boundary term kept). (⇐) every b:
  `HardyLittlewood.riemannHypothesis_of_hl_bound` with the strip −1/4 + ε < Re s < 1 replaced by
  b/2 − 1/2 + ε < Re s < 1, ε = (Re ρ − b)/4: a zero ρ with b < Re ρ < 1 puts (ρ − 1)/2 in it, where
  ζ₁(2s+1)·(Mellin) = −2Γ(1 − s) forces Γ(1 − (ρ − 1)/2) = 0.
-/
import LeanClassics.UnifyRiesz
import LeanClassics.HardyLittlewood

open Complex Filter Topology Asymptotics Finset MeasureTheory
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace LeanClassics.UnifyHL

open LeanClassics.SBMGen LeanClassics.Abscissa LeanClassics.Unify
open LeanClassics.HardyLittlewood (hl Hm hl_eq summable_Hm exp_diff_le abs_exp_neg_sub_one_le sum_le'
  global_bound_neg abs_Hm_le abs_Hm_le_mul continuous_Hm mellin_hl)

/-- With `|m(n)| ≤ K n^θ` for all `n` (−1 < θ ≤ 0), `|Hm(x)| ≤ K + 288 K x^{θ/2}` for `x ≥ 1`
(`HardyLittlewood.abs_Hm_le` keeping the boundary term, so that θ = 0 is allowed). -/
lemma abs_Hm_le' {θ K : ℝ} (hθ0 : -1 < θ) (hθ1 : θ ≤ 0) (hK0 : 0 ≤ K)
    (hK : ∀ n : ℕ, |MoebiusDivN.m n| ≤ K * (n : ℝ) ^ θ) {x : ℝ} (hx : 1 ≤ x) :
    |Hm x| ≤ K + 288 * K * x ^ (θ / 2) := by
  have hx0 : 0 ≤ x := by linarith
  set a : ℕ → ℝ := fun k => (μ k : ℝ) / k with ha
  set b : ℕ → ℝ := fun k => Real.exp (-(x / (k : ℝ) ^ 2)) - 1 with hb
  have hP : Tendsto (fun N => ∑ k ∈ range (N + 1), a k * b k) atTop (𝓝 (Hm x)) :=
    ((summable_Hm x hx0).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have hA : ∀ n, |∑ k ∈ range (n + 1), a k| ≤ K * (n : ℝ) ^ θ := fun n => by
    rw [← LeanClassics.MoebiusSeries.icc_eq_range _ (by simp [ha])]
    exact hK n
  set B : ℝ := 96 * K * (3 * x ^ (θ / 2)) with hB
  have hbound : ∀ N : ℕ, 1 ≤ N → |∑ k ∈ range (N + 1), a k * b k| ≤ K + B := by
    intro N hN
    rw [LeanClassics.MoebiusDivN.abel a b N]
    have hbd : |(∑ k ∈ range (N + 1), a k) * b N| ≤ K * (N : ℝ) ^ θ := by
      have hu : 0 ≤ x / (N : ℝ) ^ 2 := by positivity
      have hb1 : |b N| ≤ 1 := (abs_exp_neg_sub_one_le hu).trans (min_le_right _ _)
      rw [abs_mul]
      calc |∑ k ∈ range (N + 1), a k| * |b N| ≤ K * (N : ℝ) ^ θ * 1 :=
            mul_le_mul (hA N) hb1 (abs_nonneg _) (by positivity)
        _ = K * (N : ℝ) ^ θ := mul_one _
    set g : ℕ → ℝ := fun n => 96 * K * (x * (n : ℝ) ^ (1 + θ) / ((n : ℝ) ^ 2 + x) ^ 2) with hg
    have hterm : ∀ n ∈ range N,
        |(∑ k ∈ range (n + 1), a k) * (b (n + 1) - b n)| ≤ g n := by
      intro n _
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp only [ha, hg, zero_add, Finset.range_one, Finset.sum_singleton,
          ArithmeticFunction.map_zero, Int.cast_zero, zero_div, zero_mul, abs_zero]
        positivity
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hd := exp_diff_le hx0 hn
      rw [abs_mul]
      have e : (n : ℝ) ^ (1 + θ) = (n : ℝ) * (n : ℝ) ^ θ := by
        rw [Real.rpow_add (by linarith), Real.rpow_one]
      calc |∑ k ∈ range (n + 1), a k| * |b (n + 1) - b n|
          ≤ K * (n : ℝ) ^ θ * (96 * x * n / ((n : ℝ) ^ 2 + x) ^ 2) :=
            mul_le_mul (hA n) (by simpa [hb] using hd) (abs_nonneg _) (by positivity)
        _ = g n := by rw [hg]; dsimp only; rw [e]; ring
    have hsum : ∑ n ∈ range N, g n = ∑ n ∈ Ioo 0 N, g n := by
      refine (Finset.sum_subset (fun n hn => by
        simp only [Finset.mem_Ioo] at hn; simp only [Finset.mem_range]; omega) ?_).symm
      intro n hn hn'
      have : n = 0 := by simp only [Finset.mem_range, Finset.mem_Ioo] at hn hn'; omega
      subst this
      simp [hg, Real.zero_rpow (by linarith : (1 : ℝ) + θ ≠ 0)]
    have hS := sum_le' hx hθ0.le (by linarith) N
    have hgs : ∑ n ∈ Ioo 0 N, g n ≤ B := by
      rw [hB, hg, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hS (by positivity)
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hKN : K * (N : ℝ) ^ θ ≤ K :=
      mul_le_of_le_one_right hK0 (Real.rpow_le_one_of_one_le_of_nonpos hN1 hθ1)
    calc |(∑ k ∈ range (N + 1), a k) * b N -
          ∑ n ∈ range N, (∑ k ∈ range (n + 1), a k) * (b (n + 1) - b n)|
        ≤ |(∑ k ∈ range (N + 1), a k) * b N| +
          |∑ n ∈ range N, (∑ k ∈ range (n + 1), a k) * (b (n + 1) - b n)| := abs_sub _ _
      _ ≤ K * (N : ℝ) ^ θ + ∑ n ∈ range N, g n := by
          gcongr
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
      _ ≤ K + B := by rw [hsum]; linarith
  have := le_of_tendsto hP.abs (eventually_atTop.2 ⟨1, fun N hN => hbound N hN⟩)
  calc |Hm x| ≤ K + B := this
    _ = K + 288 * K * x ^ (θ / 2) := by rw [hB]; ring

/-- On a zero-free line b, H(x) = O(x^{b/2−1/2+ε}) for every ε > 0. -/
theorem hl_bound_of_zeroFreeRight {b : ℝ} (h : ZeroFreeRight b) :
    ∀ ε > 0, hl =O[atTop] fun x : ℝ => x ^ (b / 2 - 1 / 2 + ε) := by
  intro ε hε
  have hb := half_le_of_zeroFreeRight h
  rcases lt_or_ge b 1 with hb1 | hb1
  · -- θ = b − 1 + 2e ∈ (−1, 0)
    set e := min ε ((1 - b) / 4) with he
    have he0 : 0 < e := lt_min hε (by linarith)
    have heε : e ≤ ε := min_le_left _ _
    have he1 : e ≤ (1 - b) / 4 := min_le_right _ _
    obtain ⟨C, hC⟩ := ((UnifySeries.zeroFreeRight_iff_sum_moebius_div_isBigO b).1 h (2 * e)
      (by positivity)).bound
    have hev : ∀ᶠ n : ℕ in atTop, |MoebiusDivN.m n| ≤ C * (n : ℝ) ^ (b - 1 + 2 * e) := by
      filter_upwards [hC] with n hn
      rwa [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hn
    obtain ⟨K, hK0, hK⟩ := global_bound_neg (g := MoebiusDivN.m) (by linarith)
      (by simp [MoebiusDivN.m]) hev
    refine IsBigO.of_bound (288 * K) ?_
    filter_upwards [eventually_ge_atTop 1] with x hx
    rw [hl_eq, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    refine (abs_Hm_le (θ := b - 1 + 2 * e) (by linarith) (by linarith) hK0 hK hx).trans ?_
    have : x ^ ((b - 1 + 2 * e) / 2) ≤ x ^ (b / 2 - 1 / 2 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    exact mul_le_mul_of_nonneg_left this (by positivity)
  · -- b ≥ 1: m(N) → 0, so H is bounded
    have h1 : ∀ᶠ n : ℕ in atTop, |MoebiusDivN.m n| < 1 :=
      (MoebiusSum.tendsto_sum_moebius_div.abs).eventually (gt_mem_nhds (by simp))
    have hev : ∀ᶠ n : ℕ in atTop, |MoebiusDivN.m n| ≤ 1 * (n : ℝ) ^ (0 : ℝ) := by
      filter_upwards [h1] with n hn
      rw [Real.rpow_zero, one_mul]
      exact hn.le
    obtain ⟨K, hK0, hK⟩ := global_bound_neg (g := MoebiusDivN.m) le_rfl
      (by simp [MoebiusDivN.m]) hev
    refine IsBigO.of_bound (289 * K) ?_
    filter_upwards [eventually_ge_atTop 1] with x hx
    rw [hl_eq, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    refine (abs_Hm_le' (θ := 0) (by norm_num) le_rfl hK0 hK hx).trans ?_
    have h1x : 1 ≤ x ^ (b / 2 - 1 / 2 + ε) := Real.one_le_rpow hx (by linarith)
    rw [zero_div, Real.rpow_zero]
    nlinarith

/-- If H(x) = O(x^{b/2−1/2+ε}) for every ε > 0, ζ has no zero with Re s > b (any real b). -/
theorem zeroFreeRight_of_hl_bound {b : ℝ}
    (hb : ∀ ε > 0, hl =O[atTop] fun x : ℝ => x ^ (b / 2 - 1 / 2 + ε)) : ZeroFreeRight b := by
  intro ρ hz
  by_contra hρ1
  push Not at hρ1
  have hρ2 : ρ.re < 1 := by
    by_contra h1
    push Not at h1
    exact riemannZeta_ne_zero_of_one_le_re h1 hz
  set ε := (ρ.re - b) / 4 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  set U : Set ℂ := {s | b / 2 - 1 / 2 + ε < s.re} ∩ {s | s.re < 1} with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hUc : IsPreconnected U :=
    (convex_halfSpace_re_gt _ |>.inter (convex_halfSpace_re_lt _)).isPreconnected
  have hloc : LocallyIntegrableOn (fun x : ℝ => hl x) (Set.Ioi 0) := by
    have : Continuous fun x : ℝ => hl x := by
      simp_rw [hl_eq]; exact Complex.continuous_ofReal.comp continuous_Hm
    exact this.continuousOn.locallyIntegrableOn measurableSet_Ioi
  have htop : (fun x : ℝ => hl x) =O[atTop] (· ^ (-((1 : ℝ) / 2 - b / 2 - ε))) := by
    have := hb ε hε0
    refine this.trans (Asymptotics.isBigO_refl _ _ |>.congr_right fun x => ?_)
    congr 1; ring
  have hbot : (fun x : ℝ => hl x) =O[𝓝[>] 0] (· ^ (-(-1 : ℝ))) := by
    refine IsBigO.of_bound (∑' n : ℕ, 1 / (n : ℝ) ^ 2) ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [hl_eq, Complex.norm_real, Real.norm_eq_abs, neg_neg, Real.rpow_one,
      Real.norm_of_nonneg hx.le, mul_comm]
    exact abs_Hm_le_mul hx.le
  have hmd : ∀ s ∈ U, DifferentiableAt ℂ (mellin fun x : ℝ => hl x) (-s) := by
    intro s hs
    obtain ⟨hs1, hs2⟩ : b / 2 - 1 / 2 + ε < s.re ∧ s.re < 1 := hs
    exact mellin_differentiableAt_of_isBigO_rpow hloc htop (by simp; linarith)
      hbot (by simp; linarith)
  set Φ : ℂ → ℂ := fun s => riemannZeta₁ (2 * s + 1) * mellin (fun x : ℝ => hl x) (-s) +
    2 * Complex.Gamma (1 - s) with hΦ
  have hΓd : ∀ s ∈ U, DifferentiableAt ℂ Complex.Gamma (1 - s) := by
    intro s hs
    obtain ⟨hs1, hs2⟩ : b / 2 - 1 / 2 + ε < s.re ∧ s.re < 1 := hs
    refine Complex.differentiableAt_Gamma _ fun m hm => ?_
    have := congrArg Complex.re hm
    simp at this
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hΦd : DifferentiableOn ℂ Φ U := by
    intro s hs
    have h1 : DifferentiableAt ℂ (fun s : ℂ => riemannZeta₁ (2 * s + 1)) s :=
      (differentiable_riemannZeta₁ _).comp s ((differentiableAt_id.const_mul 2).add_const 1)
    have h2 : DifferentiableAt ℂ (fun s : ℂ => mellin (fun x : ℝ => hl x) (-s)) s :=
      (hmd s hs).comp s differentiableAt_id.neg
    have h3 : DifferentiableAt ℂ (fun s : ℂ => Complex.Gamma (1 - s)) s :=
      (hΓd s hs).comp s ((differentiableAt_const 1).sub differentiableAt_id)
    exact ((h1.mul h2).add (h3.const_mul 2)).differentiableWithinAt
  have hV : {s : ℂ | 0 < s.re} ∩ {s | s.re < 1} ∈ 𝓝 (1 / 2 : ℂ) :=
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds (by norm_num)
  have hΦ0 : Φ =ᶠ[𝓝 (1 / 2 : ℂ)] 0 := by
    filter_upwards [hV] with s hs
    have hs0 : 0 < s.re := hs.1
    have h2s : 1 < (2 * s + 1).re := by simp; linarith
    have h2s1 : 2 * s + 1 ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hs0' : s ≠ 0 := by intro h; rw [h] at hs0; simp at hs0
    have hL := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius h2s
    rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta h2s,
      riemannZeta_eq_inv_sub_mul h2s1] at hL
    have hΓ : Complex.Gamma (1 - s) = -s * Complex.Gamma (-s) := by
      rw [show 1 - s = -s + 1 by ring, Complex.Gamma_add_one _ (neg_ne_zero.mpr hs0')]
    simp only [hΦ, Pi.zero_apply, mellin_hl hs0 hs.2, hΓ]
    have hne : 2 * s + 1 - 1 ≠ 0 := by rw [add_sub_cancel_right]; simpa using hs0'
    field_simp at hL
    rw [add_sub_cancel_right] at hL
    linear_combination (Complex.Gamma (-s)) * hL
  have hEq := (hΦd.analyticOnNhd hUo).eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc
    (show (1 / 2 : ℂ) ∈ U by constructor <;> simp <;> linarith) hΦ0
  have hρU : (ρ - 1) / 2 ∈ U := by
    constructor <;> simp <;> linarith
  have hval := hEq hρU
  have hρ1' : ρ ≠ 1 := by intro h; rw [h] at hρ2; simp at hρ2
  have hz₁ : riemannZeta₁ ρ = 0 := by
    rw [riemannZeta_eq_inv_sub_mul hρ1'] at hz
    simpa [sub_ne_zero.mpr hρ1'] using hz
  simp only [hΦ, Pi.zero_apply, show 2 * ((ρ - 1) / 2) + 1 = ρ by ring, hz₁, zero_mul,
    zero_add, mul_eq_zero, two_ne_zero, false_or] at hval
  refine Complex.Gamma_ne_zero (fun m hm => ?_) hval
  have := congrArg Complex.re hm
  simp at this
  linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- **Hardy and Littlewood's criterion for every real b (ε-form).** ζ has no zero with Re s > b iff
H(x) = O(x^{b/2−1/2+ε}) for every ε > 0. -/
theorem zeroFreeRight_iff_hl_bound (b : ℝ) :
    ZeroFreeRight b ↔ ∀ ε > 0, hl =O[atTop] fun x : ℝ => x ^ (b / 2 - 1 / 2 + ε) :=
  ⟨hl_bound_of_zeroFreeRight, zeroFreeRight_of_hl_bound⟩

end LeanClassics.UnifyHL
