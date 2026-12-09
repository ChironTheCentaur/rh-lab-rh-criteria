/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/Riesz.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import LeanClassics.MoebiusDivN
import LeanClassics.Nyman
import LeanClassics.LiouvilleRH

open Filter Asymptotics Finset MeasureTheory Topology
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Nat

/-!
# Riesz's criterion (1916), both ways

`riemannHypothesis_iff_riesz_bound`: RH holds iff
`R(x) = ∑_{k ≥ 1} (−1)^{k+1} x^k / ((k−1)! ζ(2k)) = O(x^{1/4+ε})` as `x → ∞`, for every ε > 0.
(`riesz` indexes the series from `k − 1 = 0`; `riemannZeta` is Mathlib's.)

* `riesz_eq`: expanding `1/ζ(2k) = ∑ μ(n) n^{−2k}` and swapping the sums,
  `R(x) = x ∑_n μ(n)/n² · e^{−x/n²}` for every real x.
* `riesz_bound_of_riemannHypothesis`: RH gives `|M(n)| ≤ K n^θ` (θ = 1/2 + 2ε), and Abel
  summation against `h(x/n²)`, `h(u) = u e^{−u}`, gives `|R(x)| ≤ 3888 K x^{θ/2}` for `x ≥ 1`.
* `mellin_riesz`: for `1/2 < Re s < 1`, `∫₀^∞ R(x) x^{−s−1} dx = Γ(1 − s)/ζ(2s)` (termwise, by Γ's
  Mellin integral).
* `riemannHypothesis_of_riesz_bound`: the bound makes the Mellin transform holomorphic on
  `1/4 + ε < Re s < 1`, so `ζ₁(2s)·(Mellin) − (2s − 1)Γ(1 − s)` vanishes there by the identity
  theorem; a zero ρ of ζ with `1/2 < Re ρ < 1` would make `(ρ − 1)Γ(1 − ρ/2)` vanish.
-/

noncomputable section

namespace LeanClassics.Riesz

/-- Riesz's function `∑_{k ≥ 1} (−1)^{k+1} x^k / ((k−1)! ζ(2k))`, indexed from `k − 1 = 0`. -/
def riesz (x : ℝ) : ℂ :=
  ∑' k : ℕ, (-1 : ℂ) ^ k * (x : ℂ) ^ (k + 1) / ((k ! : ℂ) * riemannZeta (2 * k + 2))

/-- `h(u) = u e^{−u}`. -/
def h (u : ℝ) : ℝ := u * Real.exp (-u)

/-- The Möbius form `∑ μ(n) h(x/n²) = x ∑ μ(n)/n² e^{−x/n²}`. -/
def G (x : ℝ) : ℝ := ∑' n : ℕ, (μ n : ℝ) * h (x / (n : ℝ) ^ 2)

/-! ### Riesz's series as a Möbius sum -/

lemma inv_zeta (k : ℕ) :
    (riemannZeta (2 * k + 2))⁻¹ = ∑' n : ℕ, (μ n : ℂ) / (n : ℂ) ^ (2 * k + 2) := by
  have hs : 1 < (2 * (k : ℂ) + 2).re := by
    have : (2 * (k : ℂ) + 2).re = 2 * k + 2 := by simp
    rw [this]; have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith
  have h1 := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs] at h1
  rw [inv_eq_of_mul_eq_one_right h1, LSeries]
  congr 1; ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [LSeries.term_of_ne_zero hn]
  have : (2 * (k : ℂ) + 2) = ((2 * k + 2 : ℕ) : ℂ) := by push_cast; ring
  rw [this, Complex.cpow_natCast]

lemma summable_T (x : ℝ) :
    Summable (Function.uncurry fun (k n : ℕ) =>
      (-1 : ℂ) ^ k * (x : ℂ) ^ (k + 1) / (k ! : ℂ) * ((μ n : ℂ) / (n : ℂ) ^ (2 * k + 2))) := by
  have hf : Summable fun k : ℕ => ‖|x| ^ (k + 1) / (k ! : ℝ)‖ := by
    have := (Real.summable_pow_div_factorial |x|).mul_left |x|
    refine this.congr fun k => ?_
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_abs, Nat.abs_cast, pow_succ]; ring
  have hg : Summable fun n : ℕ => ‖1 / (n : ℝ) ^ 2‖ := by
    simp only [Real.norm_eq_abs]
    refine (Real.summable_one_div_nat_pow.mpr one_lt_two).congr fun n => ?_
    rw [abs_of_nonneg (by positivity)]
  refine Summable.of_norm_bounded (summable_mul_of_summable_norm hf hg) fun ⟨k, n⟩ => ?_
  simp only [Function.uncurry_apply_pair, norm_mul, norm_div, norm_pow, norm_neg, norm_one,
    one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hμ : ‖(μ n : ℂ)‖ ≤ 1 := by
    have := ArithmeticFunction.abs_moebius_le_one (n := n)
    rw [show ((μ n : ℤ) : ℂ) = ((μ n : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_eq_abs]
    exact_mod_cast this
  have hpow : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 * k + 2) := pow_le_pow_right₀ hn1 (by omega)
  have h2 : ‖(μ n : ℂ)‖ / (n : ℝ) ^ (2 * k + 2) ≤ 1 / (n : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [norm_nonneg (μ n : ℂ), pow_pos (by linarith : (0:ℝ) < n) 2]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

lemma riesz_eq (x : ℝ) : riesz x = (G x : ℂ) := by
  have step1 : riesz x = ∑' k : ℕ, ∑' n : ℕ,
      (-1 : ℂ) ^ k * (x : ℂ) ^ (k + 1) / (k ! : ℂ) * ((μ n : ℂ) / (n : ℂ) ^ (2 * k + 2)) := by
    unfold riesz
    refine tsum_congr fun k => ?_
    rw [tsum_mul_left, ← inv_zeta]; ring
  rw [step1, ← (summable_T x).tsum_comm]
  unfold G
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hexp : Complex.exp (-((x : ℂ) / (n : ℂ) ^ 2)) =
      ∑' k : ℕ, (-((x : ℂ) / (n : ℂ) ^ 2)) ^ k / (k ! : ℂ) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  have : ((μ n : ℝ) * h (x / (n : ℝ) ^ 2) : ℝ) =
      ((μ n : ℂ) * ((x : ℂ) / (n : ℂ) ^ 2)) * Complex.exp (-((x : ℂ) / (n : ℂ) ^ 2)) := by
    simp only [h]; push_cast; ring
  rw [this, hexp, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [neg_pow ((x : ℂ) / (n : ℂ) ^ 2), div_pow, ← pow_mul]
  field_simp
  ring

/-! ### RH ⇒ the bound, by Abel summation -/

lemma h_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ h u := mul_nonneg hu (Real.exp_pos _).le

lemma h_le {u : ℝ} (hu : 0 ≤ u) : h u ≤ u := by
  unfold h
  have : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  nlinarith

lemma hasDerivAt_h (u : ℝ) : HasDerivAt h ((1 - u) * Real.exp (-u)) u := by
  have := (hasDerivAt_id u).mul ((hasDerivAt_neg u).exp)
  exact this.congr_deriv (by simp; ring)

lemma cube_le_exp {u : ℝ} (hu : 0 ≤ u) : (1 + u) ^ 3 ≤ 27 * Real.exp u := by
  have e1 : 1 + u / 3 ≤ Real.exp (u / 3) := by linarith [Real.add_one_le_exp (u / 3)]
  have e2 : Real.exp u = Real.exp (u / 3) ^ 3 := by
    rw [← Real.exp_nat_mul]; ring_nf
  have e3 : (1 + u / 3) ^ 3 ≤ Real.exp (u / 3) ^ 3 := pow_le_pow_left₀ (by positivity) e1 3
  rw [e2]
  nlinarith

lemma abs_deriv_h_le {u : ℝ} (hu : 0 ≤ u) : |(1 - u) * Real.exp (-u)| ≤ 27 / (1 + u) ^ 2 := by
  rw [abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_neg]
  have h1 : |1 - u| ≤ 1 + u := by rw [abs_le]; constructor <;> linarith
  have hc := cube_le_exp hu
  have hpos : 0 < Real.exp u := Real.exp_pos u
  rw [le_div_iff₀ (by positivity)]
  calc |1 - u| * (Real.exp u)⁻¹ * (1 + u) ^ 2 ≤ (1 + u) * (Real.exp u)⁻¹ * (1 + u) ^ 2 := by
        gcongr
    _ = (1 + u) ^ 3 / Real.exp u := by ring
    _ ≤ 27 := by rw [div_le_iff₀ hpos]; linarith

/-- `|h(x/(n+1)²) − h(x/n²)| ≤ 1296 x n / (n² + x)²`. -/
lemma abs_h_sub_le {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 1 ≤ n) :
    |h (x / ((n + 1 : ℕ) : ℝ) ^ 2) - h (x / (n : ℝ) ^ 2)| ≤
      1296 * x * n / ((n : ℝ) ^ 2 + x) ^ 2 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set v := x / ((n + 1 : ℕ) : ℝ) ^ 2 with hv
  set u := x / (n : ℝ) ^ 2 with hu
  have hv0 : 0 ≤ v := by positivity
  have hvu : v ≤ u := by
    rw [hv, hu]; push_cast
    exact div_le_div_of_nonneg_left hx (by positivity) (by nlinarith)
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (f := h)
    (f' := fun t => (1 - t) * Real.exp (-t)) (C := 27 / (1 + v) ^ 2)
    (fun t _ => (hasDerivAt_h t).hasDerivWithinAt) (fun t ht => by
      rw [Real.norm_eq_abs]
      refine (abs_deriv_h_le (hv0.trans ht.1)).trans ?_
      gcongr; exact ht.1) u ⟨hvu, le_rfl⟩
  rw [Real.norm_eq_abs, abs_sub_comm] at hmvt
  refine hmvt.trans ?_
  -- u − v ≤ 3x/n³ and 1 + v ≥ (n² + x)/(4n²)
  have hnp : (0 : ℝ) < n := by linarith
  have hduv : u - v ≤ 3 * x / (n : ℝ) ^ 3 := by
    rw [hu, hv]; push_cast
    rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
      (by positivity)]
    have : 0 ≤ x * (n : ℝ) ^ 2 := by positivity
    nlinarith [mul_nonneg this (sq_nonneg (n : ℝ)), mul_nonneg this hnp.le,
      mul_nonneg (mul_nonneg this hnp.le) hnp.le, mul_nonneg (mul_nonneg this hnp.le) (sq_nonneg (n:ℝ))]
  have h1v : ((n : ℝ) ^ 2 + x) / (4 * (n : ℝ) ^ 2) ≤ 1 + v := by
    rw [hv]; push_cast
    rw [div_le_iff₀ (by positivity)]
    have : x * (4 * (n : ℝ) ^ 2) / ((n : ℝ) + 1) ^ 2 ≥ x := by
      have hq : ((n : ℝ) + 1) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
      rw [ge_iff_le, le_div_iff₀ (by positivity)]; nlinarith [mul_le_mul_of_nonneg_left hq hx]
    have e : (1 + x / ((n : ℝ) + 1) ^ 2) * (4 * (n : ℝ) ^ 2) =
        4 * (n : ℝ) ^ 2 + x * (4 * (n : ℝ) ^ 2) / ((n : ℝ) + 1) ^ 2 := by ring
    rw [e]; nlinarith
  have hsq : (((n : ℝ) ^ 2 + x) / (4 * (n : ℝ) ^ 2)) ^ 2 ≤ (1 + v) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1v 2
  have hA : 27 / (1 + v) ^ 2 ≤ 27 * (16 * (n : ℝ) ^ 4) / ((n : ℝ) ^ 2 + x) ^ 2 := by
    calc 27 / (1 + v) ^ 2 ≤ 27 / (((n : ℝ) ^ 2 + x) / (4 * (n : ℝ) ^ 2)) ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
      _ = _ := by field_simp; ring
  calc 27 / (1 + v) ^ 2 * (u - v)
      ≤ 27 * (16 * (n : ℝ) ^ 4) / ((n : ℝ) ^ 2 + x) ^ 2 * (3 * x / (n : ℝ) ^ 3) :=
        mul_le_mul hA hduv (by linarith) (by positivity)
    _ = 1296 * x * n / ((n : ℝ) ^ 2 + x) ^ 2 := by field_simp; ring

lemma sum_inv_sq_tail {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    ∑ n ∈ Ico (m + 1) (m + 1 + j), 1 / (n : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m : ℝ) + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show m + 1 + (j + 1) = (m + 1 + j) + 1 by ring, Finset.sum_Ico_succ_top (by omega)]
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h : 1 / ((m + 1 + j : ℕ) : ℝ) ^ 2 ≤ 1 / (m + j : ℝ) - 1 / ((m + (j + 1) : ℕ) : ℝ) := by
      push_cast
      rw [show 1 / ((m : ℝ) + j) - 1 / ((m : ℝ) + (j + 1)) = 1 / ((m + j) * (m + j + 1)) by
        field_simp; ring]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    push_cast at h ih ⊢
    linarith

/-- `∑_{0<n<N} x n^{1+θ}/(n² + x)² ≤ 3 x^{θ/2}` for `x ≥ 1`, `0 ≤ θ ≤ 1`. -/
lemma sum_le {x θ : ℝ} (hx : 1 ≤ x) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (N : ℕ) :
    ∑ n ∈ Ioo 0 N, x * (n : ℝ) ^ (1 + θ) / ((n : ℝ) ^ 2 + x) ^ 2 ≤ 3 * x ^ (θ / 2) := by
  set y := Real.sqrt x with hy
  have hy1 : 1 ≤ y := by rw [hy]; exact Real.one_le_sqrt.mpr hx
  have hy0 : 0 < y := by linarith
  have hxy : x = y ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hθy : x ^ (θ / 2) = y ^ θ := by
    rw [hy, Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]; ring_nf
  rw [hθy, ← Finset.sum_filter_add_sum_filter_not _ (fun n : ℕ => (n : ℝ) ≤ y)]
  have hyθ : 0 < y ^ θ := by positivity
  -- small n
  have hS1 : ∑ n ∈ (Ioo 0 N).filter (fun n : ℕ => (n : ℝ) ≤ y),
      x * (n : ℝ) ^ (1 + θ) / ((n : ℝ) ^ 2 + x) ^ 2 ≤ y ^ θ := by
    have hterm : ∀ n ∈ (Ioo 0 N).filter (fun n : ℕ => (n : ℝ) ≤ y),
        x * (n : ℝ) ^ (1 + θ) / ((n : ℝ) ^ 2 + x) ^ 2 ≤ y ^ θ / y := by
      intro n hn
      rw [Finset.mem_filter] at hn
      have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
      have h1 : (n : ℝ) ^ (1 + θ) ≤ y ^ (1 + θ) := Real.rpow_le_rpow hn0 hn.2 (by linarith)
      have h2 : y ^ (1 + θ) = y * y ^ θ := by rw [Real.rpow_add hy0, Real.rpow_one]
      have h3 : x ^ 2 ≤ ((n : ℝ) ^ 2 + x) ^ 2 := pow_le_pow_left₀ (by linarith) (by nlinarith) 2
      rw [div_le_div_iff₀ (by positivity) hy0]
      have h4 : x * (n : ℝ) ^ (1 + θ) * y ≤ x * (y * y ^ θ) * y := by
        rw [← h2]; gcongr
      have h5 : x * (y * y ^ θ) * y = y ^ θ * x ^ 2 := by rw [hxy]; ring
      nlinarith [Real.rpow_nonneg hy0.le θ]
    have hcard : ((Ioo 0 N).filter (fun n : ℕ => (n : ℝ) ≤ y)).card ≤ y := by
      have hsub : (Ioo 0 N).filter (fun n : ℕ => (n : ℝ) ≤ y) ⊆ Icc 1 ⌊y⌋₊ := by
        intro n hn
        rw [Finset.mem_filter, Finset.mem_Ioo] at hn
        rw [Finset.mem_Icc]
        exact ⟨hn.1.1, Nat.le_floor hn.2⟩
      have := Finset.card_le_card hsub
      rw [Nat.card_Icc, Nat.add_sub_cancel] at this
      calc (((Ioo 0 N).filter (fun n : ℕ => (n : ℝ) ≤ y)).card : ℝ) ≤ ⌊y⌋₊ := by
            exact_mod_cast this
        _ ≤ y := Nat.floor_le hy0.le
    calc _ ≤ ∑ n ∈ (Ioo 0 N).filter (fun n : ℕ => (n : ℝ) ≤ y), y ^ θ / y :=
          Finset.sum_le_sum hterm
      _ = ((Ioo 0 N).filter (fun n : ℕ => (n : ℝ) ≤ y)).card * (y ^ θ / y) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ y * (y ^ θ / y) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = y ^ θ := by field_simp
  -- large n
  have hS2 : ∑ n ∈ (Ioo 0 N).filter (fun n : ℕ => ¬ (n : ℝ) ≤ y),
      x * (n : ℝ) ^ (1 + θ) / ((n : ℝ) ^ 2 + x) ^ 2 ≤ 2 * y ^ θ := by
    have hterm : ∀ n ∈ (Ioo 0 N).filter (fun n : ℕ => ¬ (n : ℝ) ≤ y),
        x * (n : ℝ) ^ (1 + θ) / ((n : ℝ) ^ 2 + x) ^ 2 ≤ y * y ^ θ * (1 / (n : ℝ) ^ 2) := by
      intro n hn
      rw [Finset.mem_filter, not_le] at hn
      have hnp : 0 < (n : ℝ) := hy0.trans hn.2
      have h1 : (n : ℝ) ^ (θ - 1) ≤ y ^ (θ - 1) :=
        Real.rpow_le_rpow_of_nonpos hy0 hn.2.le (by linarith)
      have h2 : (n : ℝ) ^ (1 + θ) = (n : ℝ) ^ 2 * (n : ℝ) ^ (θ - 1) := by
        rw [← Real.rpow_two, ← Real.rpow_add hnp]; ring_nf
      have h3 : y ^ θ = y * y ^ (θ - 1) := by
        have : y ^ θ = y ^ ((1 : ℝ) + (θ - 1)) := by ring_nf
        rw [this, Real.rpow_add hy0, Real.rpow_one]
      have h4 : ((n : ℝ) ^ 2) ^ 2 ≤ ((n : ℝ) ^ 2 + x) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      rw [div_le_iff₀ (by positivity), h2, h3]
      have hpos : 0 ≤ (n : ℝ) ^ (θ - 1) := by positivity
      have e : y * (y * y ^ (θ - 1)) * (1 / (n : ℝ) ^ 2) * ((n : ℝ) ^ 2 + x) ^ 2 ≥
          y * (y * y ^ (θ - 1)) * (1 / (n : ℝ) ^ 2) * ((n : ℝ) ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      have e2 : y * (y * y ^ (θ - 1)) * (1 / (n : ℝ) ^ 2) * ((n : ℝ) ^ 2) ^ 2 =
          x * (n : ℝ) ^ 2 * y ^ (θ - 1) := by rw [hxy]; field_simp
      have e3 : x * ((n : ℝ) ^ 2 * (n : ℝ) ^ (θ - 1)) ≤ x * (n : ℝ) ^ 2 * y ^ (θ - 1) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith
    set m := ⌊y⌋₊ with hm
    have hm1 : 1 ≤ m := Nat.le_floor (by rw [Nat.cast_one]; exact hy1)
    have hmy : y < m + 1 := Nat.lt_floor_add_one y
    have htail : ∑ n ∈ (Ioo 0 N).filter (fun n : ℕ => ¬ (n : ℝ) ≤ y), 1 / (n : ℝ) ^ 2 ≤ 2 / y := by
      have hsub : (Ioo 0 N).filter (fun n : ℕ => ¬ (n : ℝ) ≤ y) ⊆ Ico (m + 1) (m + 1 + N) := by
        intro n hn
        rw [Finset.mem_filter, Finset.mem_Ioo, not_le] at hn
        rw [Finset.mem_Ico]
        have : m < n := by
          have : (m : ℝ) < n := lt_of_le_of_lt (Nat.floor_le hy0.le) hn.2
          exact_mod_cast this
        omega
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) hsub
        (fun _ _ _ => by positivity)
      refine hle.trans ((sum_inv_sq_tail hm1 N).trans ?_)
      have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      have : 1 / (m : ℝ) ≤ 2 / y := by
        rw [div_le_div_iff₀ (by linarith) hy0]; linarith
      have : (0 : ℝ) ≤ 1 / (m + N) := by positivity
      linarith
    calc _ ≤ ∑ n ∈ (Ioo 0 N).filter (fun n : ℕ => ¬ (n : ℝ) ≤ y), y * y ^ θ * (1 / (n : ℝ) ^ 2) :=
          Finset.sum_le_sum hterm
      _ = y * y ^ θ * ∑ n ∈ (Ioo 0 N).filter (fun n : ℕ => ¬ (n : ℝ) ≤ y), 1 / (n : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ y * y ^ θ * (2 / y) := mul_le_mul_of_nonneg_left htail (by positivity)
      _ = 2 * y ^ θ := by field_simp
  linarith

lemma summable_G (x : ℝ) (hx : 0 ≤ x) :
    Summable fun n : ℕ => (μ n : ℝ) * h (x / (n : ℝ) ^ 2) := by
  refine Summable.of_norm_bounded ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left x)
    fun n => ?_
  have hμ : |(μ n : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
  have hu : 0 ≤ x / (n : ℝ) ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h_nonneg hu)]
  calc |(μ n : ℝ)| * h (x / (n : ℝ) ^ 2) ≤ 1 * (x / (n : ℝ) ^ 2) :=
        mul_le_mul hμ (h_le hu) (h_nonneg hu) zero_le_one
    _ = x * (1 / (n : ℝ) ^ 2) := by ring

/-- With `|M(n)| ≤ K n^θ` for all `n`, `|G(x)| ≤ 3888 K x^{θ/2}` for `x ≥ 1`. -/
lemma abs_G_le {θ K : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hK0 : 0 ≤ K)
    (hK : ∀ n : ℕ, |∑ d ∈ Ioc 0 n, (μ d : ℝ)| ≤ K * (n : ℝ) ^ θ) {x : ℝ} (hx : 1 ≤ x) :
    |G x| ≤ 3888 * K * x ^ (θ / 2) := by
  have hx0 : 0 ≤ x := by linarith
  set a : ℕ → ℝ := fun k => (μ k : ℝ) with ha
  set b : ℕ → ℝ := fun k => h (x / (k : ℝ) ^ 2) with hb
  have hP : Tendsto (fun N => ∑ k ∈ range (N + 1), a k * b k) atTop (𝓝 (G x)) :=
    ((summable_G x hx0).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have hA : ∀ n, |∑ k ∈ range (n + 1), a k| ≤ K * (n : ℝ) ^ θ := fun n => by
    rw [← LeanClassics.MoebiusSeries.icc_eq_range _ (by simp [ha]), LiouvilleRH.icc_eq]
    exact hK n
  set B : ℝ := 1296 * K * (3 * x ^ (θ / 2)) with hB
  have hbound : ∀ N : ℕ, 1 ≤ N →
      |∑ k ∈ range (N + 1), a k * b k| ≤ K * x * (N : ℝ) ^ (-(2 - θ)) + B := by
    intro N hN
    have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hN0 : (0 : ℝ) < N := by linarith
    rw [LeanClassics.MoebiusDivN.abel a b N]
    -- boundary term
    have hbd : |(∑ k ∈ range (N + 1), a k) * b N| ≤ K * x * (N : ℝ) ^ (-(2 - θ)) := by
      have hu : 0 ≤ x / (N : ℝ) ^ 2 := by positivity
      rw [abs_mul, abs_of_nonneg (h_nonneg hu)]
      have e : (N : ℝ) ^ (-(2 - θ)) = (N : ℝ) ^ θ / (N : ℝ) ^ 2 := by
        rw [show -(2 - θ) = θ - 2 by ring, Real.rpow_sub hN0, Real.rpow_two]
      rw [e]
      calc |∑ k ∈ range (N + 1), a k| * b N ≤ K * (N : ℝ) ^ θ * (x / (N : ℝ) ^ 2) :=
            mul_le_mul (hA N) (h_le hu) (h_nonneg hu) (by positivity)
        _ = K * x * ((N : ℝ) ^ θ / (N : ℝ) ^ 2) := by ring
    -- the Abel sum
    set g : ℕ → ℝ := fun n => 1296 * K * (x * (n : ℝ) ^ (1 + θ) / ((n : ℝ) ^ 2 + x) ^ 2) with hg
    have hterm : ∀ n ∈ range N,
        |(∑ k ∈ range (n + 1), a k) * (b (n + 1) - b n)| ≤ g n := by
      intro n _
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp only [ha, hg, zero_add, Finset.range_one, Finset.sum_singleton,
          ArithmeticFunction.map_zero, Int.cast_zero, zero_mul, abs_zero]
        positivity
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hd := abs_h_sub_le hx0 hn
      rw [abs_mul]
      have e : (n : ℝ) ^ (1 + θ) = (n : ℝ) * (n : ℝ) ^ θ := by
        rw [Real.rpow_add (by linarith), Real.rpow_one]
      calc |∑ k ∈ range (n + 1), a k| * |b (n + 1) - b n|
          ≤ K * (n : ℝ) ^ θ * (1296 * x * n / ((n : ℝ) ^ 2 + x) ^ 2) :=
            mul_le_mul (hA n) (by simpa [hb] using hd) (abs_nonneg _) (by positivity)
        _ = g n := by rw [hg]; dsimp only; rw [e]; ring
    have hsum : ∑ n ∈ range N, g n = ∑ n ∈ Ioo 0 N, g n := by
      refine (Finset.sum_subset (fun n hn => by
        simp only [Finset.mem_Ioo] at hn; simp only [Finset.mem_range]; omega) ?_).symm
      intro n hn hn'
      have : n = 0 := by simp only [Finset.mem_range, Finset.mem_Ioo] at hn hn'; omega
      subst this
      simp [hg, Real.zero_rpow (by linarith : (1 : ℝ) + θ ≠ 0)]
    have hS := sum_le hx hθ0 hθ1 N
    have hgs : ∑ n ∈ Ioo 0 N, g n ≤ B := by
      rw [hB, hg, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hS (by positivity)
    calc |(∑ k ∈ range (N + 1), a k) * b N -
          ∑ n ∈ range N, (∑ k ∈ range (n + 1), a k) * (b (n + 1) - b n)|
        ≤ |(∑ k ∈ range (N + 1), a k) * b N| +
          |∑ n ∈ range N, (∑ k ∈ range (n + 1), a k) * (b (n + 1) - b n)| := abs_sub _ _
      _ ≤ K * x * (N : ℝ) ^ (-(2 - θ)) + ∑ n ∈ range N, g n := by
          gcongr
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
      _ ≤ K * x * (N : ℝ) ^ (-(2 - θ)) + B := by rw [hsum]; linarith
  have hlim : Tendsto (fun N : ℕ => K * x * (N : ℝ) ^ (-(2 - θ)) + B) atTop (𝓝 (K * x * 0 + B)) :=
    (((tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < 2 - θ)).comp
      tendsto_natCast_atTop_atTop).const_mul (K * x)).add_const B
  rw [mul_zero, zero_add] at hlim
  have := le_of_tendsto_of_tendsto hP.abs hlim
    (eventually_atTop.2 ⟨1, fun N hN => hbound N hN⟩)
  calc |G x| ≤ B := this
    _ = 3888 * K * x ^ (θ / 2) := by rw [hB]; ring

/-- **Riesz (1916), RH ⇒ the bound**: under RH, Riesz's function is `O(x^{1/4+ε})`. -/
theorem riesz_bound_of_riemannHypothesis (hRH : RiemannHypothesis) :
    ∀ ε > 0, riesz =O[atTop] fun x : ℝ => x ^ ((1 : ℝ) / 4 + ε) := by
  intro ε hε
  set ε' := min ε (1 / 8) with hε'
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  have hε'1 : ε' ≤ 1 / 8 := min_le_right _ _
  have hε'2 : ε' ≤ ε := min_le_left _ _
  have hM := MertensRH.mertens_bound_of_riemannHypothesis hRH (2 * ε') (by positivity)
  rw [← isBigO_norm_left] at hM
  simp_rw [LiouvilleRH.norm_mertens] at hM
  rw [isBigO_norm_left] at hM
  obtain ⟨C, hC⟩ := hM.bound
  have hev : ∀ᶠ m : ℕ in atTop,
      |∑ k ∈ Ioc 0 m, (μ k : ℝ)| ≤ C * (m : ℝ) ^ ((1 : ℝ) / 2 + 2 * ε') := by
    filter_upwards [hC] with m hm
    rwa [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), LiouvilleRH.icc_eq] at hm
  obtain ⟨K, hK0, hK⟩ := LiouvilleRH.global_bound (G := fun m => ∑ k ∈ Ioc 0 m, (μ k : ℝ))
    (by positivity) (by simp) hev
  refine IsBigO.of_bound (3888 * K) ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  rw [riesz_eq, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  refine (abs_G_le (θ := 1 / 2 + 2 * ε') (by positivity) (by linarith) hK0 hK hx).trans ?_
  have : x ^ ((1 / 2 + 2 * ε') / 2) ≤ x ^ ((1 : ℝ) / 4 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  exact mul_le_mul_of_nonneg_left this (by positivity)

/-! ### The bound ⇒ RH, by a Mellin transform -/

/-- `E(t) = e^{−t}`, whose Mellin transform is Γ. -/
def E (t : ℝ) : ℂ := (Real.exp (-t) : ℂ)

lemma mellinConvergent_E {z : ℂ} (hz : 0 < z.re) : MellinConvergent E z := by
  have := Complex.GammaIntegral_convergent hz
  refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp [E, smul_eq_mul, mul_comm]

lemma mellin_E {z : ℂ} (hz : 0 < z.re) : mellin E z = Complex.Gamma z := by
  rw [Complex.Gamma_eq_integral hz, Complex.GammaIntegral_eq_mellin]; rfl

lemma phi_eq (c : ℝ) : (fun t : ℝ => ((h (c * t) : ℝ) : ℂ)) =
    fun t : ℝ => (t : ℂ) ^ (1 : ℂ) • ((c : ℂ) • E (c * t)) := by
  funext t; simp only [h, E, Complex.cpow_one, smul_eq_mul]; push_cast; ring

lemma mellinConvergent_phi {c : ℝ} (hc : 0 < c) {w : ℂ} (hw : -1 < w.re) :
    MellinConvergent (fun t : ℝ => ((h (c * t) : ℝ) : ℂ)) w := by
  rw [phi_eq, MellinConvergent.cpow_smul]
  exact ((MellinConvergent.comp_mul_left (f := E) hc).mpr
    (mellinConvergent_E (by simp; linarith))).const_smul (c : ℂ)

lemma mellin_phi {c : ℝ} (hc : 0 < c) {w : ℂ} (hw : -1 < w.re) :
    mellin (fun t : ℝ => ((h (c * t) : ℝ) : ℂ)) w = (c : ℂ) ^ (-w) * Complex.Gamma (w + 1) := by
  rw [phi_eq, mellin_cpow_smul, mellin_const_smul, mellin_comp_mul_left _ _ hc,
    mellin_E (by simp; linarith), smul_eq_mul, smul_eq_mul]
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [show -(w + 1) = -w - 1 by ring, Complex.cpow_sub _ _ hc', Complex.cpow_one]
  field_simp

lemma integral_norm_phi {c : ℝ} (hc : 0 < c) {s : ℂ} (_hs0 : 0 < s.re) (hs1 : s.re < 1) :
    ∫ t in Set.Ioi (0 : ℝ), ‖(t : ℂ) ^ (-s - 1) • ((h (c * t) : ℝ) : ℂ)‖ =
      c ^ s.re * ‖Complex.Gamma (1 - (s.re : ℂ))‖ := by
  set σ := s.re with hσ
  have e1 : Set.EqOn (fun t : ℝ => ‖(t : ℂ) ^ (-s - 1) • ((h (c * t) : ℝ) : ℂ)‖)
      (fun t => t ^ (-σ - 1) * h (c * t)) (Set.Ioi 0) := by
    intro t ht
    have ht' : (0 : ℝ) < t := ht
    simp only
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht', Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (h_nonneg (by positivity))]
    simp [hσ]
  rw [setIntegral_congr_fun measurableSet_Ioi e1]
  have e2 : ((∫ t in Set.Ioi (0 : ℝ), t ^ (-σ - 1) * h (c * t) : ℝ) : ℂ) =
      mellin (fun t : ℝ => ((h (c * t) : ℝ) : ℂ)) (-(σ : ℂ)) := by
    rw [← integral_complex_ofReal]
    unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht' : (0 : ℝ) ≤ t := le_of_lt ht
    simp only [smul_eq_mul]
    rw [Complex.ofReal_mul, Complex.ofReal_cpow ht']
    push_cast; ring_nf
  rw [mellin_phi hc (by simp; linarith)] at e2
  have hr : 0 ≤ ∫ t in Set.Ioi (0 : ℝ), t ^ (-σ - 1) * h (c * t) :=
    setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (h_nonneg (by have : (0:ℝ) < t := ht; positivity))
  have := congrArg norm e2
  rw [Complex.norm_real, Real.norm_of_nonneg hr, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos hc] at this
  rw [this]
  simp only [neg_neg, Complex.ofReal_re]
  congr 2; ring_nf

lemma cpow_inv_sq {n : ℕ} (hn : n ≠ 0) (s : ℂ) :
    (((1 / (n : ℝ) ^ 2 : ℝ)) : ℂ) ^ s = ((n : ℂ) ^ (2 * s))⁻¹ := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hpos : (0 : ℝ) ≤ n := n.cast_nonneg
  rw [show (((1 / (n : ℝ) ^ 2 : ℝ)) : ℂ) = (((n : ℝ) * n : ℝ) : ℂ)⁻¹ by push_cast; ring,
    Complex.inv_cpow _ _ (by
      rw [Complex.arg_ofReal_of_nonneg (by positivity)]; exact Real.pi_pos.ne),
    Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hpos hpos, Complex.ofReal_natCast, two_mul,
    Complex.cpow_add _ _ hn']

lemma mellin_riesz {s : ℂ} (hs0 : 1 / 2 < s.re) (hs1 : s.re < 1) :
    mellin (fun x => riesz x) (-s) =
      Complex.Gamma (1 - s) * LSeries (fun n => (μ n : ℂ)) (2 * s) := by
  set σ := s.re with hσ
  set F : ℕ → ℝ → ℂ := fun n t => (t : ℂ) ^ (-s - 1) • (((μ n : ℝ) * h (t / (n : ℝ) ^ 2) : ℝ) : ℂ)
    with hF
  have hc : ∀ n : ℕ, n ≠ 0 → 0 < 1 / (n : ℝ) ^ 2 := fun n hn => by
    have : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    positivity
  have hFn : ∀ n : ℕ, F n = fun t : ℝ => (μ n : ℂ) • ((t : ℂ) ^ (-s - 1) •
      ((h (1 / (n : ℝ) ^ 2 * t) : ℝ) : ℂ)) := fun n => by
    funext t; simp only [hF, smul_eq_mul]; push_cast; rw [one_div_mul_eq_div]; ring
  have hF0 : F 0 = fun _ => 0 := by
    funext t
    simp only [hF, ArithmeticFunction.map_zero, Int.cast_zero, zero_mul, Complex.ofReal_zero,
      smul_zero]
  have hint : ∀ n, Integrable (F n) (volume.restrict (Set.Ioi 0)) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · rw [hF0]; exact integrable_zero _ _ _
    rw [hFn n]
    exact ((mellinConvergent_phi (hc n hn) (w := -s) (by simp; linarith)).const_smul
      (μ n : ℂ)).congr_fun (fun t _ => smul_comm _ _ _) measurableSet_Ioi
  have hnorm : ∀ n, ∫ t in Set.Ioi (0 : ℝ), ‖F n t‖ =
      |(μ n : ℝ)| * ((1 / (n : ℝ) ^ 2) ^ σ * ‖Complex.Gamma (1 - (σ : ℂ))‖) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hF0]
    rw [hFn n]
    have hns : ∀ t : ℝ, ‖(μ n : ℂ) • ((t : ℂ) ^ (-s - 1) • ((h (1 / (n : ℝ) ^ 2 * t) : ℝ) : ℂ))‖ =
        ‖(μ n : ℂ)‖ * ‖(t : ℂ) ^ (-s - 1) • ((h (1 / (n : ℝ) ^ 2 * t) : ℝ) : ℂ)‖ :=
      fun t => norm_smul _ _
    simp_rw [hns]
    rw [integral_const_mul, integral_norm_phi (hc n hn) (by linarith) hs1]
    congr 1
    rw [show ((μ n : ℤ) : ℂ) = (((μ n : ℤ) : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_eq_abs]
  have hsum : Summable fun n => ∫ t in Set.Ioi (0 : ℝ), ‖F n t‖ := by
    simp_rw [hnorm]
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      ((Real.summable_nat_rpow_inv.mpr (by linarith : (1 : ℝ) < 2 * σ)).mul_right
        ‖Complex.Gamma (1 - (σ : ℂ))‖)
    have hμ : |(μ n : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
    have e : (1 / (n : ℝ) ^ 2) ^ σ = ((n : ℝ) ^ (2 * σ))⁻¹ := by
      rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul n.cast_nonneg]; norm_num
    rw [e]
    calc |(μ n : ℝ)| * (((n : ℝ) ^ (2 * σ))⁻¹ * ‖Complex.Gamma (1 - (σ : ℂ))‖)
        ≤ 1 * (((n : ℝ) ^ (2 * σ))⁻¹ * ‖Complex.Gamma (1 - (σ : ℂ))‖) :=
          mul_le_mul_of_nonneg_right hμ (by positivity)
      _ = _ := one_mul _
  have hpt : (fun t : ℝ => (t : ℂ) ^ (-s - 1) • riesz t) = fun t => ∑' n, F n t := by
    funext t
    rw [riesz_eq, G, Complex.ofReal_tsum, smul_eq_mul, ← tsum_mul_left]
    simp only [hF, smul_eq_mul]
  have hval : ∀ n, ∫ t in Set.Ioi (0 : ℝ), F n t =
      Complex.Gamma (1 - s) * LSeries.term (fun n => (μ n : ℂ)) (2 * s) n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hF0]
    rw [hFn n, integral_smul]
    have := mellin_phi (hc n hn) (w := -s) (by simp; linarith)
    unfold mellin at this
    rw [this, LSeries.term_of_ne_zero hn, neg_neg, cpow_inv_sq hn, smul_eq_mul,
      show -s + 1 = 1 - s by ring]
    ring
  unfold mellin
  rw [show (-s - 1) = -s - 1 from rfl, hpt, ← integral_tsum_of_summable_integral_norm hint hsum]
  simp_rw [hval]
  rw [tsum_mul_left]
  rfl

lemma continuous_G : Continuous G := by
  rw [continuous_iff_continuousAt]
  intro x0
  set T := |x0| + 1 with hT
  have hcont : ContinuousOn G (Set.Ioo (-T) T) := by
    unfold G
    refine continuousOn_tsum (u := fun n : ℕ => T * Real.exp T * (1 / (n : ℝ) ^ 2))
      (fun n => ?_) ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left _) ?_
    · exact (continuous_const.mul (by unfold h; fun_prop)).continuousOn
    · intro n x hx
      have hxT : |x| ≤ T := (abs_lt.2 ⟨hx.1, hx.2⟩).le
      have hμ : |(μ n : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
      rcases eq_or_ne n 0 with rfl | hn
      · simp [h]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1
      have hu : |x / (n : ℝ) ^ 2| ≤ T / (n : ℝ) ^ 2 := by
        rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < (n:ℝ)^2)]
        exact div_le_div_of_nonneg_right hxT (by positivity)
      have huT : T / (n : ℝ) ^ 2 ≤ T := div_le_self (by positivity) hn2
      have he : Real.exp (-(x / (n : ℝ) ^ 2)) ≤ Real.exp T :=
        Real.exp_le_exp.2 (by linarith [neg_abs_le (x / (n : ℝ) ^ 2)])
      rw [Real.norm_eq_abs, abs_mul, h, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |(μ n : ℝ)| * (|x / (n : ℝ) ^ 2| * Real.exp (-(x / (n : ℝ) ^ 2)))
          ≤ 1 * (T / (n : ℝ) ^ 2 * Real.exp T) := by gcongr
        _ = T * Real.exp T * (1 / (n : ℝ) ^ 2) := by ring
  exact hcont.continuousAt (Ioo_mem_nhds (by linarith [neg_abs_le x0]) (by linarith [le_abs_self x0]))

lemma abs_G_le_mul {x : ℝ} (hx : 0 ≤ x) :
    |G x| ≤ x * ∑' n : ℕ, 1 / (n : ℝ) ^ 2 := by
  have hs := Real.summable_one_div_nat_pow.mpr one_lt_two
  have e : x * ∑' n : ℕ, 1 / (n : ℝ) ^ 2 = ∑' n : ℕ, x * (1 / (n : ℝ) ^ 2) := tsum_mul_left.symm
  rw [e, ← Real.norm_eq_abs]
  unfold G
  refine tsum_of_norm_bounded (hs.mul_left x).hasSum fun n => ?_
  have hμ : |(μ n : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
  have hu : 0 ≤ x / (n : ℝ) ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h_nonneg hu)]
  calc |(μ n : ℝ)| * h (x / (n : ℝ) ^ 2) ≤ 1 * (x / (n : ℝ) ^ 2) :=
        mul_le_mul hμ (h_le hu) (h_nonneg hu) zero_le_one
    _ = x * (1 / (n : ℝ) ^ 2) := by ring

/-- **Riesz (1916), the bound ⇒ RH.** -/
theorem riemannHypothesis_of_riesz_bound
    (hb : ∀ ε > 0, riesz =O[atTop] fun x : ℝ => x ^ ((1 : ℝ) / 4 + ε)) : RiemannHypothesis := by
  refine LeanClassics.Nyman.riemannHypothesis_of_strip fun ρ hρ1 hρ2 hz => ?_
  set ε := (ρ.re - 1 / 2) / 4 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  set U : Set ℂ := {s | 1 / 4 + ε < s.re} ∩ {s | s.re < 1} with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt _ |>.inter (convex_halfSpace_re_lt _)).isPreconnected
  -- the Mellin transform is holomorphic on U
  have hloc : LocallyIntegrableOn (fun x : ℝ => riesz x) (Set.Ioi 0) := by
    have : Continuous fun x : ℝ => riesz x := by
      simp_rw [riesz_eq]; exact Complex.continuous_ofReal.comp continuous_G
    exact this.continuousOn.locallyIntegrableOn measurableSet_Ioi
  have htop : (fun x : ℝ => riesz x) =O[atTop] (· ^ (-(-((1 : ℝ) / 4 + ε)))) := by
    simpa only [neg_neg] using hb ε hε0
  have hbot : (fun x : ℝ => riesz x) =O[𝓝[>] 0] (· ^ (-(-1 : ℝ))) := by
    refine IsBigO.of_bound (∑' n : ℕ, 1 / (n : ℝ) ^ 2) ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [riesz_eq, Complex.norm_real, Real.norm_eq_abs, neg_neg, Real.rpow_one,
      Real.norm_of_nonneg hx.le, mul_comm]
    exact abs_G_le_mul hx.le
  have hmd : ∀ s ∈ U, DifferentiableAt ℂ (mellin fun x : ℝ => riesz x) (-s) := by
    intro s hs
    obtain ⟨hs1, hs2⟩ : 1 / 4 + ε < s.re ∧ s.re < 1 := hs
    exact mellin_differentiableAt_of_isBigO_rpow hloc htop (by simp; linarith)
      hbot (by simp; linarith)
  set Φ : ℂ → ℂ := fun s => riemannZeta₁ (2 * s) * mellin (fun x : ℝ => riesz x) (-s) -
    (2 * s - 1) * Complex.Gamma (1 - s) with hΦ
  have hΓd : ∀ s ∈ U, DifferentiableAt ℂ Complex.Gamma (1 - s) := by
    intro s hs
    obtain ⟨hs1, hs2⟩ : 1 / 4 + ε < s.re ∧ s.re < 1 := hs
    refine Complex.differentiableAt_Gamma _ fun m hm => ?_
    have := congrArg Complex.re hm
    simp at this
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hΦd : DifferentiableOn ℂ Φ U := by
    intro s hs
    have h1 : DifferentiableAt ℂ (fun s : ℂ => riemannZeta₁ (2 * s)) s :=
      (differentiable_riemannZeta₁ _).comp s ((differentiableAt_id.const_mul 2))
    have h2 : DifferentiableAt ℂ (fun s : ℂ => mellin (fun x : ℝ => riesz x) (-s)) s :=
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
    simp only [hΦ, Pi.zero_apply, mellin_riesz hs0 hs.2]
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

/-- **Riesz's criterion (1916)**: RH ⇔ `∑_{k ≥ 1} (−1)^{k+1} x^k/((k−1)! ζ(2k)) = O(x^{1/4+ε})`
for every ε > 0. -/
theorem riemannHypothesis_iff_riesz_bound :
    RiemannHypothesis ↔ ∀ ε > 0, riesz =O[atTop] fun x : ℝ => x ^ ((1 : ℝ) / 4 + ε) :=
  ⟨riesz_bound_of_riemannHypothesis, riemannHypothesis_of_riesz_bound⟩

end LeanClassics.Riesz
