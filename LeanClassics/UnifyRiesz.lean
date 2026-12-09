/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/UnifyRiesz.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
Riesz's and Báez-Duarte's criteria on every line Re s = b, for every real b (the exponent moves at half speed:
b/2 for Riesz, b/2 − 1 for Báez-Duarte):

* `zeroFreeRight_iff_riesz_bound`: ζ has no zero with Re s > b iff
  R(x) = ∑_{k ≥ 1} (−1)^{k+1} x^k/((k−1)! ζ(2k)) = O(x^{b/2+ε}) for every ε > 0.
  (⇒) `Riesz.abs_G_le` with |M(n)| ≤ K n^θ, θ = min(b + ε, 1) (`mertens_ev`: Littlewood on the line b, or
  |M(n)| ≤ n). (⇐) `Riesz.riemannHypothesis_of_riesz_bound` with the strip 1/4 + ε < Re s < 1 replaced by
  b/2 + ε < Re s < 1, ε = (Re ρ − b)/4: a zero ρ with b < Re ρ < 1 puts ρ/2 in it, where ζ₁(2s)·(Mellin) = (2s − 1)Γ(1 − s)
  forces (ρ − 1)Γ(1 − ρ/2) = 0.
* `zeroFreeRight_iff_c_bound`: iff c_k = ∑_{j ≤ k} (−1)^j C(k,j)/ζ(2j+2) = O(k^{b/2−1+ε}) for every ε > 0.
  (⇒) `BaezDuarte.abs_D_le` with the same θ. (⇐) for 0 ≤ b < 1, `BaezDuarte.abs_G_le` (Poisson average) turns
  the bound into Riesz's at b; for b < 0 the bound weakens to b = 0 (`UnifySeries.zeroFreeRight_of_mono`).
-/
import LeanClassics.UnifySeries
import LeanClassics.BaezDuarte

open Complex Filter Topology Asymptotics Finset MeasureTheory
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace LeanClassics.UnifyRiesz

open LeanClassics.SBMGen LeanClassics.Abscissa LeanClassics.Unify

/-- On a zero-free line b: eventually |M(n)| ≤ C n^θ with θ = min(b + ε, 1). -/
lemma mertens_ev {b ε : ℝ} (h : ZeroFreeRight b) (hε : 0 < ε) :
    ∃ C, ∀ᶠ n : ℕ in atTop, |∑ k ∈ Ioc 0 n, (μ k : ℝ)| ≤ C * (n : ℝ) ^ min (b + ε) 1 := by
  rcases le_or_gt (b + ε) 1 with h1 | h1
  · rw [min_eq_left h1]
    have hM := (zeroFreeRight_iff_mertens_bound b).1 h ε hε
    rw [← isBigO_norm_left] at hM
    simp_rw [LiouvilleRH.norm_mertens] at hM
    rw [isBigO_norm_left] at hM
    obtain ⟨C, hC⟩ := hM.bound
    refine ⟨C, ?_⟩
    filter_upwards [hC] with n hn
    have hb := half_le_of_zeroFreeRight h
    rwa [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), LiouvilleRH.icc_eq] at hn
  · rw [min_eq_right h1.le]
    refine ⟨1, Eventually.of_forall fun n => ?_⟩
    rw [Real.rpow_one, one_mul]
    exact MoebiusSum.abs_Mf_le n

/-! ### Riesz -/

/-- On a zero-free line b, R(x) = O(x^{b/2+ε}) for every ε > 0. -/
theorem riesz_bound_of_zeroFreeRight {b : ℝ} (h : ZeroFreeRight b) :
    ∀ ε > 0, Riesz.riesz =O[atTop] fun x : ℝ => x ^ (b / 2 + ε) := by
  intro ε hε
  have hb := half_le_of_zeroFreeRight h
  obtain ⟨C, hev⟩ := mertens_ev h hε
  have hθ0 : 0 ≤ min (b + ε) 1 := le_min (by linarith) zero_le_one
  have hθ1 : min (b + ε) 1 ≤ 1 := min_le_right _ _
  have hθb : min (b + ε) 1 ≤ b + ε := min_le_left _ _
  obtain ⟨K, hK0, hK⟩ := LiouvilleRH.global_bound (G := fun m => ∑ k ∈ Ioc 0 m, (μ k : ℝ))
    hθ0 (by simp) hev
  refine IsBigO.of_bound (3888 * K) ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  rw [Riesz.riesz_eq, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  refine (Riesz.abs_G_le hθ0 hθ1 hK0 hK hx).trans ?_
  have : x ^ (min (b + ε) 1 / 2) ≤ x ^ (b / 2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  exact mul_le_mul_of_nonneg_left this (by positivity)

/-- If R(x) = O(x^{b/2+ε}) for every ε > 0, ζ has no zero with Re s > b (any real b). -/
theorem zeroFreeRight_of_riesz_bound {b : ℝ}
    (hb : ∀ ε > 0, Riesz.riesz =O[atTop] fun x : ℝ => x ^ (b / 2 + ε)) : ZeroFreeRight b := by
  intro ρ hz
  by_contra hρ1
  push Not at hρ1
  have hρ2 : ρ.re < 1 := by
    by_contra h1
    push Not at h1
    exact riemannZeta_ne_zero_of_one_le_re h1 hz
  set ε := (ρ.re - b) / 4 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  set U : Set ℂ := {s | b / 2 + ε < s.re} ∩ {s | s.re < 1} with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hUc : IsPreconnected U :=
    (convex_halfSpace_re_gt _ |>.inter (convex_halfSpace_re_lt _)).isPreconnected
  -- the Mellin transform is holomorphic on U
  have hloc : LocallyIntegrableOn (fun x : ℝ => Riesz.riesz x) (Set.Ioi 0) := by
    have : Continuous fun x : ℝ => Riesz.riesz x := by
      simp_rw [Riesz.riesz_eq]; exact Complex.continuous_ofReal.comp Riesz.continuous_G
    exact this.continuousOn.locallyIntegrableOn measurableSet_Ioi
  have htop : (fun x : ℝ => Riesz.riesz x) =O[atTop] (· ^ (-(-(b / 2 + ε)))) := by
    simpa only [neg_neg] using hb ε hε0
  have hbot : (fun x : ℝ => Riesz.riesz x) =O[𝓝[>] 0] (· ^ (-(-1 : ℝ))) := by
    refine IsBigO.of_bound (∑' n : ℕ, 1 / (n : ℝ) ^ 2) ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [Riesz.riesz_eq, Complex.norm_real, Real.norm_eq_abs, neg_neg, Real.rpow_one,
      Real.norm_of_nonneg hx.le, mul_comm]
    exact Riesz.abs_G_le_mul hx.le
  have hmd : ∀ s ∈ U, DifferentiableAt ℂ (mellin fun x : ℝ => Riesz.riesz x) (-s) := by
    intro s hs
    obtain ⟨hs1, hs2⟩ : b / 2 + ε < s.re ∧ s.re < 1 := hs
    exact mellin_differentiableAt_of_isBigO_rpow hloc htop (by simp; linarith)
      hbot (by simp; linarith)
  set Φ : ℂ → ℂ := fun s => riemannZeta₁ (2 * s) * mellin (fun x : ℝ => Riesz.riesz x) (-s) -
    (2 * s - 1) * Complex.Gamma (1 - s) with hΦ
  have hΓd : ∀ s ∈ U, DifferentiableAt ℂ Complex.Gamma (1 - s) := by
    intro s hs
    obtain ⟨hs1, hs2⟩ : b / 2 + ε < s.re ∧ s.re < 1 := hs
    refine Complex.differentiableAt_Gamma _ fun m hm => ?_
    have := congrArg Complex.re hm
    simp at this
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hΦd : DifferentiableOn ℂ Φ U := by
    intro s hs
    have h1 : DifferentiableAt ℂ (fun s : ℂ => riemannZeta₁ (2 * s)) s :=
      (differentiable_riemannZeta₁ _).comp s ((differentiableAt_id.const_mul 2))
    have h2 : DifferentiableAt ℂ (fun s : ℂ => mellin (fun x : ℝ => Riesz.riesz x) (-s)) s :=
      (hmd s hs).comp s differentiableAt_id.neg
    have h3 : DifferentiableAt ℂ (fun s : ℂ => Complex.Gamma (1 - s)) s :=
      (hΓd s hs).comp s ((differentiableAt_const 1).sub differentiableAt_id)
    exact ((h1.mul h2).sub (((differentiableAt_id.const_mul 2).sub_const 1).mul h3)).differentiableWithinAt
  -- Φ vanishes on 1/2 < Re s < 1
  have hV : {s : ℂ | 1 / 2 < s.re} ∩ {s | s.re < 1} ∈ 𝓝 (3 / 4 : ℂ) :=
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds (by norm_num)
  have hΦ0 : Φ =ᶠ[𝓝 (3 / 4 : ℂ)] 0 := by
    filter_upwards [hV] with s hs
    have hs0 : 1 / 2 < s.re := hs.1
    have h2s : 1 < (2 * s).re := by simp; linarith
    have h2s1 : 2 * s ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hL := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius h2s
    rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta h2s,
      riemannZeta_eq_inv_sub_mul h2s1] at hL
    simp only [hΦ, Pi.zero_apply, Riesz.mellin_riesz hs0 hs.2]
    have hne : 2 * s - 1 ≠ 0 := sub_ne_zero.mpr h2s1
    field_simp at hL
    linear_combination (Complex.Gamma (1 - s)) * hL
  have hEq := (hΦd.analyticOnNhd hUo).eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc
    (show (3 / 4 : ℂ) ∈ U by constructor <;> simp <;> linarith) hΦ0
  have hρU : ρ / 2 ∈ U := by
    constructor <;> simp <;> linarith
  have hval := hEq hρU
  have hρ1' : ρ ≠ 1 := by intro h; rw [h] at hρ2; simp at hρ2
  have hz₁ : riemannZeta₁ ρ = 0 := by
    rw [riemannZeta_eq_inv_sub_mul hρ1'] at hz
    simpa [sub_ne_zero.mpr hρ1'] using hz
  simp only [hΦ, Pi.zero_apply, show 2 * (ρ / 2) = ρ by ring, hz₁, zero_mul, zero_sub,
    neg_eq_zero, mul_eq_zero] at hval
  rcases hval with h | h
  · exact hρ1' (sub_eq_zero.mp h)
  · refine Complex.Gamma_ne_zero (fun m hm => ?_) h
    have := congrArg Complex.re hm
    simp at this
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- **Riesz's criterion for every real b.** ζ has no zero with Re s > b iff R(x) = O(x^{b/2+ε}) for every
ε > 0. -/
theorem zeroFreeRight_iff_riesz_bound (b : ℝ) :
    ZeroFreeRight b ↔ ∀ ε > 0, Riesz.riesz =O[atTop] fun x : ℝ => x ^ (b / 2 + ε) :=
  ⟨riesz_bound_of_zeroFreeRight, zeroFreeRight_of_riesz_bound⟩

/-! ### Báez-Duarte -/

/-- On a zero-free line b, c_k = O(k^{b/2−1+ε}) for every ε > 0. -/
theorem c_bound_of_zeroFreeRight {b : ℝ} (h : ZeroFreeRight b) :
    ∀ ε > 0, BaezDuarte.c =O[atTop] fun k : ℕ => (k : ℝ) ^ (b / 2 - 1 + ε) := by
  intro ε hε
  have hb := half_le_of_zeroFreeRight h
  obtain ⟨C, hev⟩ := mertens_ev h hε
  have hθ0 : 0 ≤ min (b + ε) 1 := le_min (by linarith) zero_le_one
  have hθ1 : min (b + ε) 1 ≤ 1 := min_le_right _ _
  have hθb : min (b + ε) 1 ≤ b + ε := min_le_left _ _
  obtain ⟨K, hK0, hK⟩ := LiouvilleRH.global_bound (G := fun m => ∑ d ∈ Ioc 0 m, (μ d : ℝ))
    hθ0 (by simp) hev
  refine IsBigO.of_bound (23328 * K) ?_
  filter_upwards [eventually_ge_atTop 2] with k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  rw [BaezDuarte.c_eq, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  refine (BaezDuarte.abs_D_le hθ0 hθ1 hK0 hK hm).trans ?_
  set e := min (b + ε) 1 / 2 - 1 with he
  have he0 : e ≤ 0 := by rw [he]; linarith
  have he1 : -1 ≤ e := by rw [he]; linarith
  have h1 : (m : ℝ) ^ (min (b + ε) 1 / 2) / m = (m : ℝ) ^ e := by
    rw [he, Real.rpow_sub hm0, Real.rpow_one]
  have h2 : (m : ℝ) ^ e ≤ 2 * ((m + 1 : ℕ) : ℝ) ^ e := by
    have := BaezDuarte.rpow_le_two_mul hm he0 he1
    push_cast
    exact this
  have h3 : ((m + 1 : ℕ) : ℝ) ^ e ≤ ((m + 1 : ℕ) : ℝ) ^ (b / 2 - 1 + ε) :=
    Real.rpow_le_rpow_of_exponent_le (by push_cast; linarith) (by rw [he]; linarith)
  calc 11664 * K * (m : ℝ) ^ (min (b + ε) 1 / 2) / m
      = 11664 * K * ((m : ℝ) ^ (min (b + ε) 1 / 2) / m) := by ring
    _ = 11664 * K * (m : ℝ) ^ e := by rw [h1]
    _ ≤ 11664 * K * (2 * ((m + 1 : ℕ) : ℝ) ^ (b / 2 - 1 + ε)) :=
        mul_le_mul_of_nonneg_left (h2.trans (by linarith)) (by positivity)
    _ = 23328 * K * ((m + 1 : ℕ) : ℝ) ^ (b / 2 - 1 + ε) := by ring

/-- For 0 ≤ b < 1: c_k = O(k^{b/2−1+ε}) for every ε > 0 gives R(x) = O(x^{b/2+ε}) for every ε > 0. -/
theorem riesz_bound_of_c_bound {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hc : ∀ ε > 0, BaezDuarte.c =O[atTop] fun k : ℕ => (k : ℝ) ^ (b / 2 - 1 + ε)) :
    ∀ ε > 0, Riesz.riesz =O[atTop] fun x : ℝ => x ^ (b / 2 + ε) := by
  intro ε hε
  set ε' := min ε (1 / 8) with hε'
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  have hε'1 : ε' ≤ 1 / 8 := min_le_right _ _
  have hε'2 : ε' ≤ ε := min_le_left _ _
  set a := 1 - b / 2 - ε' with ha
  have ha0 : 0 ≤ a := by rw [ha]; linarith
  have ha1 : a ≤ 1 := by rw [ha]; linarith
  obtain ⟨C, hC⟩ := (hc ε' hε'0).bound
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hC
  set C' := max C 0 with hC'
  set K := 2 * C' + ∑ k ∈ range (k₀ + 1), |BaezDuarte.D k| * ((k : ℝ) + 1) ^ a with hKdef
  have hS0 : 0 ≤ ∑ k ∈ range (k₀ + 1), |BaezDuarte.D k| * ((k : ℝ) + 1) ^ a :=
    Finset.sum_nonneg fun k _ => by positivity
  have hK0 : 0 ≤ K := by rw [hKdef]; have := le_max_right C 0; positivity
  have hK : ∀ k : ℕ, |BaezDuarte.D k| ≤ K * ((k : ℝ) + 1) ^ (-a) := by
    intro k
    have hp : 0 < ((k : ℝ) + 1) ^ (-a) := by positivity
    by_cases hk : k₀ < k ∧ 1 ≤ k
    · have h := hk₀ k hk.1.le
      rw [BaezDuarte.c_eq, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity),
        show b / 2 - 1 + ε' = -a by rw [ha]; ring] at h
      have h2 := BaezDuarte.rpow_le_two_mul hk.2 (by linarith : -a ≤ 0) (by linarith : -1 ≤ -a)
      calc |BaezDuarte.D k| ≤ C * (k : ℝ) ^ (-a) := h
        _ ≤ C' * (k : ℝ) ^ (-a) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ C' * (2 * ((k : ℝ) + 1) ^ (-a)) :=
            mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
        _ ≤ K * ((k : ℝ) + 1) ^ (-a) := by
            rw [hKdef]; nlinarith
    · have hkr : k ∈ range (k₀ + 1) := by
        rw [Finset.mem_range]; by_contra h; push Not at h
        apply hk; constructor <;> omega
      have hsingle := Finset.single_le_sum
        (f := fun k : ℕ => |BaezDuarte.D k| * ((k : ℝ) + 1) ^ a) (fun k _ => by positivity) hkr
      have e : |BaezDuarte.D k| =
          |BaezDuarte.D k| * ((k : ℝ) + 1) ^ a * ((k : ℝ) + 1) ^ (-a) := by
        rw [mul_assoc, ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, mul_one]
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ hp.le
      have := le_max_right C 0
      rw [hKdef]; linarith
  refine IsBigO.of_bound (6 * K) ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  rw [Riesz.riesz_eq, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  refine (BaezDuarte.abs_G_le ha0 ha1 hK0 hK hx).trans ?_
  have : x ^ (1 - a) ≤ x ^ (b / 2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hx (by rw [ha]; linarith)
  exact mul_le_mul_of_nonneg_left this (by positivity)

/-- **Báez-Duarte's criterion for every real b.** ζ has no zero with Re s > b iff
c_k = O(k^{b/2−1+ε}) for every ε > 0. -/
theorem zeroFreeRight_iff_c_bound (b : ℝ) :
    ZeroFreeRight b ↔ ∀ ε > 0, BaezDuarte.c =O[atTop] fun k : ℕ => (k : ℝ) ^ (b / 2 - 1 + ε) := by
  refine ⟨c_bound_of_zeroFreeRight, fun h => ?_⟩
  refine UnifySeries.zeroFreeRight_of_mono
    (X := fun b => ∀ ε > 0, BaezDuarte.c =O[atTop] fun k : ℕ => (k : ℝ) ^ (b / 2 - 1 + ε))
    (fun b b' hbb' h ε hε => ?_)
    (fun b' hb0 hb1 h => zeroFreeRight_of_riesz_bound (riesz_bound_of_c_bound hb0 hb1 h)) h
  refine (h ε hε).trans (IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)

end LeanClassics.UnifyRiesz
