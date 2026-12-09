/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/HardyLittlewood.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import LeanClassics.Riesz

open Filter Asymptotics Finset MeasureTheory Topology
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Nat

/-!
# Hardy and Littlewood's criterion (1918), ε-form, both ways

`riemannHypothesis_iff_hl_bound`: RH holds iff
`H(x) = ∑_{k ≥ 1} (−x)^k / (k! ζ(2k+1)) = O(x^{−1/4+ε})` as `x → ∞`, for every ε > 0.
Hardy and Littlewood state the sharper `O(x^{−1/4})`; only the ε-form is proved here.
(`hl` indexes the series from `k − 1 = 0`; `riemannZeta` is Mathlib's.)

* `hl_eq`: `H(x) = ∑_n μ(n)/n · (e^{−x/n²} − 1)` for every real x (1/ζ(2k+1) = ∑ μ(n) n^{−2k−1}).
* `hl_bound_of_riemannHypothesis`: under RH, `m(N) = ∑_{n ≤ N} μ(n)/n = O(N^{θ})` with
  θ = −1/2 + 2ε (`MoebiusDivN`), and Abel summation against `e^{−x/n²} − 1` gives
  `|H(x)| ≤ 288 K x^{θ/2}`.
* `mellin_E_sub_one`: `∫₀^∞ x^{z−1}(e^{−x} − 1) dx = Γ(z)` for `−1 < Re z < 0` (integration by
  parts), so `mellin_hl`: `∫₀^∞ H(x) x^{−s−1} dx = Γ(−s)/ζ(2s+1)` for `0 < Re s < 1`.
* `riemannHypothesis_of_hl_bound`: the bound continues the transform to `−1/4 + ε < Re s < 1`,
  where `ζ₁(2s+1)·(Mellin) + 2Γ(1 − s)` vanishes by the identity theorem; a zero ρ with
  `1/2 < Re ρ < 1` would give `Γ(1 − (ρ−1)/2) = 0`.
-/

noncomputable section

namespace LeanClassics.HardyLittlewood

/-- Hardy and Littlewood's function `∑_{k ≥ 1} (−x)^k / (k! ζ(2k+1))`, indexed from `k − 1 = 0`. -/
def hl (x : ℝ) : ℂ :=
  ∑' k : ℕ, (-(x : ℂ)) ^ (k + 1) / (((k + 1) ! : ℂ) * riemannZeta (2 * k + 3))

/-- The Möbius form `∑ μ(n)/n · (e^{−x/n²} − 1)`. -/
def Hm (x : ℝ) : ℝ := ∑' n : ℕ, (μ n : ℝ) / n * (Real.exp (-(x / (n : ℝ) ^ 2)) - 1)

/-! ### The series as a Möbius sum -/

lemma inv_zeta (k : ℕ) :
    (riemannZeta (2 * k + 3))⁻¹ = ∑' n : ℕ, (μ n : ℂ) / (n : ℂ) ^ (2 * k + 3) := by
  have hs : 1 < (2 * (k : ℂ) + 3).re := by
    have : (2 * (k : ℂ) + 3).re = 2 * k + 3 := by simp
    rw [this]; have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith
  have h1 := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs] at h1
  rw [inv_eq_of_mul_eq_one_right h1, LSeries]
  congr 1; ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [LSeries.term_of_ne_zero hn]
  have : (2 * (k : ℂ) + 3) = ((2 * k + 3 : ℕ) : ℂ) := by push_cast; ring
  rw [this, Complex.cpow_natCast]

lemma summable_T (x : ℝ) :
    Summable (Function.uncurry fun (k n : ℕ) =>
      (-(x : ℂ)) ^ (k + 1) / ((k + 1) ! : ℂ) * ((μ n : ℂ) / (n : ℂ) ^ (2 * k + 3))) := by
  have hf : Summable fun k : ℕ => ‖|x| ^ (k + 1) / (k ! : ℝ)‖ := by
    have := (Real.summable_pow_div_factorial |x|).mul_left |x|
    refine this.congr fun k => ?_
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_abs, Nat.abs_cast, pow_succ]; ring
  have hg : Summable fun n : ℕ => ‖1 / (n : ℝ) ^ 2‖ := by
    simp only [Real.norm_eq_abs]
    refine (Real.summable_one_div_nat_pow.mpr one_lt_two).congr fun n => ?_
    rw [abs_of_nonneg (by positivity)]
  refine Summable.of_norm_bounded (summable_mul_of_summable_norm hf hg) fun ⟨k, n⟩ => ?_
  simp only [Function.uncurry_apply_pair, norm_mul, norm_div, norm_pow, norm_neg,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hμ : ‖(μ n : ℂ)‖ ≤ 1 := by
    have := ArithmeticFunction.abs_moebius_le_one (n := n)
    rw [show ((μ n : ℤ) : ℂ) = ((μ n : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_eq_abs]
    exact_mod_cast this
  have hpow : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 * k + 3) := pow_le_pow_right₀ hn1 (by omega)
  have h2 : ‖(μ n : ℂ)‖ / (n : ℝ) ^ (2 * k + 3) ≤ 1 / (n : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [norm_nonneg (μ n : ℂ), pow_pos (by linarith : (0:ℝ) < n) 2]
  have hfac : (k ! : ℝ) ≤ ((k + 1) ! : ℝ) := by exact_mod_cast Nat.factorial_le (Nat.le_succ k)
  have h3 : |x| ^ (k + 1) / ((k + 1) ! : ℝ) ≤ |x| ^ (k + 1) / (k ! : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
  calc |x| ^ (k + 1) / ((k + 1) ! : ℝ) * (‖(μ n : ℂ)‖ / (n : ℝ) ^ (2 * k + 3))
      ≤ |x| ^ (k + 1) / (k ! : ℝ) * (1 / (n : ℝ) ^ 2) :=
        mul_le_mul h3 h2 (by positivity) (by positivity)
    _ = _ := rfl

lemma exp_sub_one_eq (y : ℂ) :
    Complex.exp y - 1 = ∑' k : ℕ, y ^ (k + 1) / ((k + 1) ! : ℂ) := by
  rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  beta_reduce
  rw [(NormedSpace.expSeries_div_summable y).tsum_eq_zero_add]
  simp

lemma hl_eq (x : ℝ) : hl x = (Hm x : ℂ) := by
  have step1 : hl x = ∑' k : ℕ, ∑' n : ℕ,
      (-(x : ℂ)) ^ (k + 1) / ((k + 1) ! : ℂ) * ((μ n : ℂ) / (n : ℂ) ^ (2 * k + 3)) := by
    unfold hl
    refine tsum_congr fun k => ?_
    rw [tsum_mul_left, ← inv_zeta]; ring
  rw [step1, ← (summable_T x).tsum_comm]
  unfold Hm
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have : (((μ n : ℝ) / n * (Real.exp (-(x / (n : ℝ) ^ 2)) - 1) : ℝ) : ℂ) =
      ((μ n : ℂ) / n) * (Complex.exp (-((x : ℂ) / (n : ℂ) ^ 2)) - 1) := by
    push_cast; ring
  rw [this, exp_sub_one_eq, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have e : (-((x : ℂ) / (n : ℂ) ^ 2)) ^ (k + 1) = (-(x : ℂ)) ^ (k + 1) / (n : ℂ) ^ (2 * (k + 1)) := by
    rw [← neg_div, div_pow, ← pow_mul]
  rw [e]
  field_simp
  ring

/-! ### RH ⇒ the bound -/

lemma sum_le' {x θ : ℝ} (hx : 1 ≤ x) (hθ0 : -1 ≤ θ) (hθ1 : θ ≤ 1) (N : ℕ) :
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
      refine hle.trans ((Riesz.sum_inv_sq_tail hm1 N).trans ?_)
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

/-- From an eventual bound `|g(n)| ≤ C n^θ` with `θ ≤ 0` and `g(0) = 0`, a bound for all `n`. -/
lemma global_bound_neg {g : ℕ → ℝ} {C θ : ℝ} (hθ : θ ≤ 0) (h0 : g 0 = 0)
    (h : ∀ᶠ n : ℕ in atTop, |g n| ≤ C * (n : ℝ) ^ θ) :
    ∃ K, 0 ≤ K ∧ ∀ n : ℕ, |g n| ≤ K * (n : ℝ) ^ θ := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 h
  set N₁ := max N₀ 1 with hN₁
  have hN₁1 : (1 : ℝ) ≤ N₁ := by exact_mod_cast le_max_right N₀ 1
  set B := ∑ n ∈ range N₁, |g n| with hB
  have hB0 : 0 ≤ B := sum_nonneg fun _ _ => abs_nonneg _
  have hpow : 0 < (N₁ : ℝ) ^ θ := by positivity
  refine ⟨max C 0 + B / (N₁ : ℝ) ^ θ, by positivity, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [h0, abs_zero]
    rcases eq_or_lt_of_le hθ with h | h
    · rw [h, Real.rpow_zero]; positivity
    · rw [Nat.cast_zero, Real.zero_rpow h.ne]; simp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnθ : 0 < (n : ℝ) ^ θ := by positivity
  rcases le_or_gt N₁ n with hle | hlt
  · have := hN₀ n (le_trans (le_max_left _ _) hle)
    have h1 : C * (n : ℝ) ^ θ ≤ max C 0 * (n : ℝ) ^ θ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hnθ.le
    have h2 : 0 ≤ B / (N₁ : ℝ) ^ θ * (n : ℝ) ^ θ := by positivity
    nlinarith
  · have hle : |g n| ≤ B := single_le_sum (f := fun m => |g m|) (fun _ _ => abs_nonneg _)
      (mem_range.2 hlt)
    have hmono : (N₁ : ℝ) ^ θ ≤ (n : ℝ) ^ θ :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by exact_mod_cast hlt.le) hθ
    have : B ≤ B / (N₁ : ℝ) ^ θ * (n : ℝ) ^ θ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hpow]
      exact mul_le_mul_of_nonneg_left hmono hB0
    have h3 : 0 ≤ max C 0 * (n : ℝ) ^ θ := by positivity
    nlinarith

lemma exp_sub_le {u v : ℝ} :
    Real.exp (-v) - Real.exp (-u) ≤ Real.exp (-v) * (u - v) := by
  have := Real.add_one_le_exp (v - u)
  have e : Real.exp (-u) = Real.exp (-v) * Real.exp (v - u) := by
    rw [← Real.exp_add]; ring_nf
  rw [e]
  nlinarith [Real.exp_pos (-v)]

lemma exp_neg_le {v : ℝ} (hv : 0 ≤ v) : Real.exp (-v) ≤ 2 / (1 + v) ^ 2 := by
  have h1 : 1 + v + v ^ 2 / 2 ≤ Real.exp v := by
    have := Real.quadratic_le_exp_of_nonneg hv
    linarith
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos v) (by positivity), inv_div]
  nlinarith

/-- `0 ≤ e^{−x/(n+1)²} − e^{−x/n²} ≤ 96 x n/(n² + x)²`. -/
lemma exp_diff_le {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 1 ≤ n) :
    |(Real.exp (-(x / ((n + 1 : ℕ) : ℝ) ^ 2)) - 1) - (Real.exp (-(x / (n : ℝ) ^ 2)) - 1)| ≤
      96 * x * n / ((n : ℝ) ^ 2 + x) ^ 2 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n := by linarith
  set v := x / ((n + 1 : ℕ) : ℝ) ^ 2 with hv
  set u := x / (n : ℝ) ^ 2 with hu
  have hv0 : 0 ≤ v := by positivity
  have hvu : v ≤ u := by
    rw [hv, hu]; push_cast
    exact div_le_div_of_nonneg_left hx (by positivity) (by nlinarith)
  have hmono : Real.exp (-u) ≤ Real.exp (-v) := Real.exp_le_exp.2 (by linarith)
  rw [show (Real.exp (-v) - 1) - (Real.exp (-u) - 1) = Real.exp (-v) - Real.exp (-u) by ring,
    abs_of_nonneg (by linarith)]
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
  have hA : Real.exp (-v) ≤ 2 * (16 * (n : ℝ) ^ 4) / ((n : ℝ) ^ 2 + x) ^ 2 := by
    calc Real.exp (-v) ≤ 2 / (1 + v) ^ 2 := exp_neg_le hv0
      _ ≤ 2 / (((n : ℝ) ^ 2 + x) / (4 * (n : ℝ) ^ 2)) ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
      _ = _ := by field_simp; ring
  calc Real.exp (-v) - Real.exp (-u) ≤ Real.exp (-v) * (u - v) := exp_sub_le
    _ ≤ 2 * (16 * (n : ℝ) ^ 4) / ((n : ℝ) ^ 2 + x) ^ 2 * (3 * x / (n : ℝ) ^ 3) :=
        mul_le_mul hA hduv (by linarith) (by positivity)
    _ = 96 * x * n / ((n : ℝ) ^ 2 + x) ^ 2 := by field_simp; ring

lemma abs_exp_neg_sub_one_le {u : ℝ} (hu : 0 ≤ u) : |Real.exp (-u) - 1| ≤ min u 1 := by
  have h1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h2 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  rw [abs_of_nonpos (by linarith)]
  exact le_min (by linarith) (by linarith [Real.exp_pos (-u)])

lemma summable_Hm (x : ℝ) (hx : 0 ≤ x) :
    Summable fun n : ℕ => (μ n : ℝ) / n * (Real.exp (-(x / (n : ℝ) ^ 2)) - 1) := by
  refine Summable.of_norm_bounded ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left x)
    fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hμ : |(μ n : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
  have hu : 0 ≤ x / (n : ℝ) ^ 2 := by positivity
  have he := (abs_exp_neg_sub_one_le hu).trans (min_le_left _ _)
  rw [Real.norm_eq_abs, abs_mul, abs_div, Nat.abs_cast]
  have h1 : |(μ n : ℝ)| / n ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  calc |(μ n : ℝ)| / n * |Real.exp (-(x / (n : ℝ) ^ 2)) - 1| ≤ 1 * (x / (n : ℝ) ^ 2) :=
        mul_le_mul h1 he (abs_nonneg _) zero_le_one
    _ = x * (1 / (n : ℝ) ^ 2) := by ring

/-- With `|∑_{k ≤ n} μ(k)/k| ≤ K n^θ` for all `n` (−1 < θ < 0), `|Hm(x)| ≤ 288 K x^{θ/2}`
for `x ≥ 1`. -/
lemma abs_Hm_le {θ K : ℝ} (hθ0 : -1 < θ) (hθ1 : θ < 0) (hK0 : 0 ≤ K)
    (hK : ∀ n : ℕ, |MoebiusDivN.m n| ≤ K * (n : ℝ) ^ θ) {x : ℝ} (hx : 1 ≤ x) :
    |Hm x| ≤ 288 * K * x ^ (θ / 2) := by
  have hx0 : 0 ≤ x := by linarith
  set a : ℕ → ℝ := fun k => (μ k : ℝ) / k with ha
  set b : ℕ → ℝ := fun k => Real.exp (-(x / (k : ℝ) ^ 2)) - 1 with hb
  have hP : Tendsto (fun N => ∑ k ∈ range (N + 1), a k * b k) atTop (𝓝 (Hm x)) :=
    ((summable_Hm x hx0).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have hA : ∀ n, |∑ k ∈ range (n + 1), a k| ≤ K * (n : ℝ) ^ θ := fun n => by
    rw [← LeanClassics.MoebiusSeries.icc_eq_range _ (by simp [ha])]
    exact hK n
  set B : ℝ := 96 * K * (3 * x ^ (θ / 2)) with hB
  have hbound : ∀ N : ℕ, 1 ≤ N →
      |∑ k ∈ range (N + 1), a k * b k| ≤ K * (N : ℝ) ^ (-(-θ)) + B := by
    intro N hN
    rw [neg_neg, LeanClassics.MoebiusDivN.abel a b N]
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
    calc |(∑ k ∈ range (N + 1), a k) * b N -
          ∑ n ∈ range N, (∑ k ∈ range (n + 1), a k) * (b (n + 1) - b n)|
        ≤ |(∑ k ∈ range (N + 1), a k) * b N| +
          |∑ n ∈ range N, (∑ k ∈ range (n + 1), a k) * (b (n + 1) - b n)| := abs_sub _ _
      _ ≤ K * (N : ℝ) ^ θ + ∑ n ∈ range N, g n := by
          gcongr
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
      _ ≤ K * (N : ℝ) ^ θ + B := by rw [hsum]; linarith
  have hlim : Tendsto (fun N : ℕ => K * (N : ℝ) ^ (-(-θ)) + B) atTop (𝓝 (K * 0 + B)) :=
    (((tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < -θ)).comp
      tendsto_natCast_atTop_atTop).const_mul K).add_const B
  rw [mul_zero, zero_add] at hlim
  have := le_of_tendsto_of_tendsto hP.abs hlim
    (eventually_atTop.2 ⟨1, fun N hN => hbound N hN⟩)
  calc |Hm x| ≤ B := this
    _ = 288 * K * x ^ (θ / 2) := by rw [hB]; ring

/-- **Hardy–Littlewood, RH ⇒ the bound (ε-form)**: under RH,
`∑_{k ≥ 1} (−x)^k/(k! ζ(2k+1)) = O(x^{−1/4+ε})` for every ε > 0. -/
theorem hl_bound_of_riemannHypothesis (hRH : RiemannHypothesis) :
    ∀ ε > 0, hl =O[atTop] fun x : ℝ => x ^ (-(1 : ℝ) / 4 + ε) := by
  intro ε hε
  set ε' := min ε (1 / 8) with hε'
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  have hε'1 : ε' ≤ 1 / 8 := min_le_right _ _
  have hε'2 : ε' ≤ ε := min_le_left _ _
  have hM := MoebiusDivN.sum_moebius_div_isBigO_of_riemannHypothesis hRH
    (ε := 2 * ε') (by positivity)
  obtain ⟨C, hC⟩ := hM.bound
  have hev : ∀ᶠ n : ℕ in atTop,
      |MoebiusDivN.m n| ≤ C * (n : ℝ) ^ (-(1 : ℝ) / 2 + 2 * ε') := by
    filter_upwards [hC] with n hn
    rwa [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hn
  obtain ⟨K, hK0, hK⟩ := global_bound_neg (g := MoebiusDivN.m) (by linarith)
    (by simp [MoebiusDivN.m]) hev
  refine IsBigO.of_bound (288 * K) ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  rw [hl_eq, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  refine (abs_Hm_le (θ := -(1 : ℝ) / 2 + 2 * ε') (by linarith) (by linarith) hK0 hK hx).trans ?_
  have : x ^ ((-(1 : ℝ) / 2 + 2 * ε') / 2) ≤ x ^ (-(1 : ℝ) / 4 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  exact mul_le_mul_of_nonneg_left this (by positivity)

/-! ### The bound ⇒ RH, by a Mellin transform -/

open Riesz in
lemma continuous_E : Continuous E := by unfold E; fun_prop

open Riesz in
lemma norm_E_sub_one_le {t : ℝ} (ht : 0 ≤ t) : ‖E t - 1‖ ≤ min t 1 := by
  have : E t - 1 = ((Real.exp (-t) - 1 : ℝ) : ℂ) := by simp [E]
  rw [this, Complex.norm_real, Real.norm_eq_abs]
  exact abs_exp_neg_sub_one_le ht

open Riesz in
lemma mellinConvergent_E_sub_one {z : ℂ} (h1 : -1 < z.re) (h0 : z.re < 0) :
    MellinConvergent (fun t => E t - 1) z := by
  refine mellinConvergent_of_isBigO_rpow (a := 0) (b := -1)
    ((continuous_E.sub continuous_const).continuousOn.locallyIntegrableOn measurableSet_Ioi)
    ?_ h0 ?_ h1
  · refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [neg_zero, Real.rpow_zero, norm_one, mul_one]
    exact (norm_E_sub_one_le ht.le).trans (min_le_right _ _)
  · refine IsBigO.of_bound 1 ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [neg_neg, Real.rpow_one, one_mul, Real.norm_of_nonneg ht.le]
    exact (norm_E_sub_one_le ht.le).trans (min_le_left _ _)

open Riesz in
lemma mellin_E_sub_one {z : ℂ} (h1 : -1 < z.re) (h0 : z.re < 0) :
    mellin (fun t => E t - 1) z = Complex.Gamma z := by
  have hz : z ≠ 0 := by intro h; rw [h] at h0; simp at h0
  have hz1 : z - 1 ≠ -1 := by intro h; apply hz; linear_combination h
  set u : ℝ → ℂ := fun t => E t - 1 with hu
  set v : ℝ → ℂ := fun t => (t : ℂ) ^ (z - 1 + 1) / (z - 1 + 1) with hv
  have hderu : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt u (-E t) t := by
    intro t _
    have h := ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).ofReal_comp
    have h2 := h.sub_const (1 : ℂ)
    refine h2.congr_deriv ?_
    rw [E]; push_cast; ring
  have hderv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt v ((t : ℂ) ^ (z - 1)) t :=
    fun t ht => hasDerivAt_ofReal_cpow_const' (ne_of_gt ht) hz1
  have hconv := mellinConvergent_E_sub_one h1 h0
  have huv' : IntegrableOn (u * fun t : ℝ => (t : ℂ) ^ (z - 1)) (Set.Ioi 0) := by
    refine hconv.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp [hu, smul_eq_mul, mul_comm]
  have hEz := Riesz.mellinConvergent_E (z := z + 1) (by simp; linarith)
  have hu'v : IntegrableOn ((fun t => -E t) * v) (Set.Ioi 0) := by
    refine (hEz.const_smul (-(1 / z))).congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [hv, Pi.mul_apply, smul_eq_mul, sub_add_cancel, add_sub_cancel_right]
    ring
  have hσ1 : 0 < z.re + 1 := by linarith
  have hzero : Tendsto (u * v) (𝓝[>] 0) (𝓝 0) := by
    have hlim : Tendsto (fun t : ℝ => t ^ (z.re + 1) / ‖z‖) (𝓝[>] 0) (𝓝 0) := by
      have := ((Real.continuousAt_rpow_const 0 (z.re + 1) (Or.inr hσ1.le)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))).div_const ‖z‖
      simpa [Real.zero_rpow hσ1.ne'] using this
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [hu, hv, Pi.mul_apply, sub_add_cancel, norm_mul, norm_div,
      Complex.norm_cpow_eq_rpow_re_of_pos ht]
    have h1' := (norm_E_sub_one_le ht.le).trans (min_le_left _ _)
    rw [Real.rpow_add ht, Real.rpow_one, mul_div_assoc]
    have : 0 ≤ t ^ z.re / ‖z‖ := by positivity
    calc ‖E t - 1‖ * (t ^ z.re / ‖z‖) ≤ t * (t ^ z.re / ‖z‖) :=
          mul_le_mul_of_nonneg_right h1' this
      _ = _ := by ring
  have hinf : Tendsto (u * v) atTop (𝓝 0) := by
    have hlim : Tendsto (fun t : ℝ => t ^ z.re / ‖z‖) atTop (𝓝 0) := by
      have := ((tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < -z.re))).div_const ‖z‖
      simpa using this
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp only [hu, hv, Pi.mul_apply, sub_add_cancel, norm_mul, norm_div,
      Complex.norm_cpow_eq_rpow_re_of_pos ht]
    have h1' := (norm_E_sub_one_le ht.le).trans (min_le_right _ _)
    have : 0 ≤ t ^ z.re / ‖z‖ := by positivity
    calc ‖E t - 1‖ * (t ^ z.re / ‖z‖) ≤ 1 * (t ^ z.re / ‖z‖) :=
          mul_le_mul_of_nonneg_right h1' this
      _ = _ := one_mul _
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul hderu hderv huv' hu'v hzero hinf
  unfold mellin
  have e1 : ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (z - 1) • u t =
      ∫ t in Set.Ioi (0 : ℝ), u t * (t : ℂ) ^ (z - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp [hu, smul_eq_mul, mul_comm]
  rw [e1, hibp, sub_zero, zero_sub]
  have e2 : ∫ t in Set.Ioi (0 : ℝ), -E t * v t =
      -(1 / z) * ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (z + 1 - 1) • E t := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [hv, smul_eq_mul, sub_add_cancel, add_sub_cancel_right]
    ring
  rw [e2]
  have e3 : ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (z + 1 - 1) • E t = Complex.Gamma (z + 1) :=
    Riesz.mellin_E (by simp; linarith)
  rw [e3, Complex.Gamma_add_one z hz]
  field_simp

open Riesz in
lemma mellin_E_sub_one_comp {c : ℝ} (hc : 0 < c) {z : ℂ} (h1 : -1 < z.re) (h0 : z.re < 0) :
    MellinConvergent (fun t => E (c * t) - 1) z ∧
      mellin (fun t => E (c * t) - 1) z = (c : ℂ) ^ (-z) * Complex.Gamma z := by
  refine ⟨(MellinConvergent.comp_mul_left (f := fun t => E t - 1) hc).mpr
    (mellinConvergent_E_sub_one h1 h0), ?_⟩
  rw [mellin_comp_mul_left (fun t => E t - 1) z hc, mellin_E_sub_one h1 h0, smul_eq_mul]

open Riesz in
lemma integral_norm_psi {c : ℝ} (hc : 0 < c) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    ∫ t in Set.Ioi (0 : ℝ), ‖(t : ℂ) ^ (-s - 1) • (E (c * t) - 1)‖ =
      c ^ s.re * ‖Complex.Gamma (-(s.re : ℂ))‖ := by
  set σ := s.re with hσ
  have hEc : ∀ t : ℝ, E (c * t) - 1 = ((Real.exp (-(c * t)) - 1 : ℝ) : ℂ) := fun t => by
    simp [E]
  have e1 : Set.EqOn (fun t : ℝ => ‖(t : ℂ) ^ (-s - 1) • (E (c * t) - 1)‖)
      (fun t => t ^ (-σ - 1) * (1 - Real.exp (-(c * t)))) (Set.Ioi 0) := by
    intro t ht
    have ht' : (0 : ℝ) < t := ht
    have hle : Real.exp (-(c * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : 0 ≤ c * t := by positivity
      linarith)
    simp only
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht', hEc, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    simp [hσ]
  rw [setIntegral_congr_fun measurableSet_Ioi e1]
  obtain ⟨_, hmel⟩ := mellin_E_sub_one_comp hc (z := -(σ : ℂ)) (by simp; linarith)
    (by simp; linarith)
  have e2 : ((∫ t in Set.Ioi (0 : ℝ), t ^ (-σ - 1) * (1 - Real.exp (-(c * t))) : ℝ) : ℂ) =
      -mellin (fun t => E (c * t) - 1) (-(σ : ℂ)) := by
    rw [← integral_complex_ofReal]
    unfold mellin
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht' : (0 : ℝ) ≤ t := le_of_lt ht
    simp only [smul_eq_mul]
    rw [Complex.ofReal_mul, Complex.ofReal_cpow ht', hEc]
    push_cast; ring_nf
  rw [hmel] at e2
  have hr : 0 ≤ ∫ t in Set.Ioi (0 : ℝ), t ^ (-σ - 1) * (1 - Real.exp (-(c * t))) :=
    setIntegral_nonneg measurableSet_Ioi fun t ht => by
      have ht' : (0 : ℝ) < t := ht
      have : Real.exp (-(c * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by
        have : 0 ≤ c * t := by positivity
        linarith)
      exact mul_nonneg (Real.rpow_nonneg ht'.le _) (by linarith)
  have := congrArg norm e2
  rw [Complex.norm_real, Real.norm_of_nonneg hr, norm_neg, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos hc] at this
  rw [this]
  simp

lemma mellin_hl {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    mellin (fun x => hl x) (-s) =
      Complex.Gamma (-s) * LSeries (fun n => (μ n : ℂ)) (2 * s + 1) := by
  set σ := s.re with hσ
  set F : ℕ → ℝ → ℂ := fun n t =>
    (t : ℂ) ^ (-s - 1) • (((μ n : ℝ) / n * (Real.exp (-(t / (n : ℝ) ^ 2)) - 1) : ℝ) : ℂ) with hF
  have hc : ∀ n : ℕ, n ≠ 0 → 0 < 1 / (n : ℝ) ^ 2 := fun n hn => by
    have : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    positivity
  have hFn : ∀ n : ℕ, F n = fun t : ℝ => ((μ n : ℂ) / n) • ((t : ℂ) ^ (-s - 1) •
      (Riesz.E (1 / (n : ℝ) ^ 2 * t) - 1)) := fun n => by
    funext t; simp only [hF, Riesz.E, smul_eq_mul]; rw [one_div_mul_eq_div]; push_cast; ring
  have hF0 : F 0 = fun _ => 0 := by
    funext t
    simp only [hF, ArithmeticFunction.map_zero, Int.cast_zero, zero_div, zero_mul,
      Complex.ofReal_zero, smul_zero]
  have hconv : ∀ n : ℕ, n ≠ 0 → MellinConvergent (fun t => Riesz.E (1 / (n : ℝ) ^ 2 * t) - 1) (-s) :=
    fun n hn => (mellin_E_sub_one_comp (hc n hn) (z := -s) (by simp; linarith)
      (by simp; linarith)).1
  have hint : ∀ n, Integrable (F n) (volume.restrict (Set.Ioi 0)) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · rw [hF0]; exact integrable_zero _ _ _
    rw [hFn n]
    exact ((hconv n hn).const_smul ((μ n : ℂ) / n)).congr_fun (fun t _ => smul_comm _ _ _)
      measurableSet_Ioi
  have hnorm : ∀ n, ∫ t in Set.Ioi (0 : ℝ), ‖F n t‖ =
      |(μ n : ℝ)| / n * ((1 / (n : ℝ) ^ 2) ^ σ * ‖Complex.Gamma (-(σ : ℂ))‖) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hF0]
    rw [hFn n]
    have hns : ∀ t : ℝ, ‖((μ n : ℂ) / n) • ((t : ℂ) ^ (-s - 1) •
        (Riesz.E (1 / (n : ℝ) ^ 2 * t) - 1))‖ =
        ‖(μ n : ℂ) / n‖ * ‖(t : ℂ) ^ (-s - 1) • (Riesz.E (1 / (n : ℝ) ^ 2 * t) - 1)‖ :=
      fun t => norm_smul _ _
    simp_rw [hns]
    rw [integral_const_mul, integral_norm_psi (hc n hn) hs0 hs1]
    congr 1
    rw [norm_div, Complex.norm_natCast,
      show ((μ n : ℤ) : ℂ) = (((μ n : ℤ) : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_eq_abs]
  have hsum : Summable fun n => ∫ t in Set.Ioi (0 : ℝ), ‖F n t‖ := by
    simp_rw [hnorm]
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      ((Real.summable_nat_rpow_inv.mpr (by linarith : (1 : ℝ) < 1 + 2 * σ)).mul_right
        ‖Complex.Gamma (-(σ : ℂ))‖)
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [CharP.cast_eq_zero, div_zero, zero_mul]; positivity
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hμ : |(μ n : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
    have e : (1 / (n : ℝ) ^ 2) ^ σ = ((n : ℝ) ^ (2 * σ))⁻¹ := by
      rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul n.cast_nonneg]; norm_num
    have e2 : ((n : ℝ) ^ (1 + 2 * σ))⁻¹ = (n : ℝ)⁻¹ * ((n : ℝ) ^ (2 * σ))⁻¹ := by
      rw [Real.rpow_add (by linarith), Real.rpow_one, mul_inv]
    rw [e, e2]
    have h1 : |(μ n : ℝ)| / n ≤ (n : ℝ)⁻¹ := by
      rw [div_eq_mul_inv]; exact mul_le_of_le_one_left (by positivity) hμ
    calc |(μ n : ℝ)| / n * (((n : ℝ) ^ (2 * σ))⁻¹ * ‖Complex.Gamma (-(σ : ℂ))‖)
        ≤ (n : ℝ)⁻¹ * (((n : ℝ) ^ (2 * σ))⁻¹ * ‖Complex.Gamma (-(σ : ℂ))‖) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  have hpt : (fun t : ℝ => (t : ℂ) ^ (-s - 1) • hl t) = fun t => ∑' n, F n t := by
    funext t
    rw [hl_eq, Hm, Complex.ofReal_tsum, smul_eq_mul, ← tsum_mul_left]
    simp only [hF, smul_eq_mul]
  have hval : ∀ n, ∫ t in Set.Ioi (0 : ℝ), F n t =
      Complex.Gamma (-s) * LSeries.term (fun n => (μ n : ℂ)) (2 * s + 1) n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hF0]
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    rw [hFn n, integral_smul]
    have := (mellin_E_sub_one_comp (hc n hn) (z := -s) (by simp; linarith)
      (by simp; linarith)).2
    unfold mellin at this
    rw [this, LSeries.term_of_ne_zero hn, neg_neg, Riesz.cpow_inv_sq hn, smul_eq_mul,
      Complex.cpow_add _ _ hn', Complex.cpow_one]
    field_simp
  unfold mellin
  rw [hpt, ← integral_tsum_of_summable_integral_norm hint hsum]
  simp_rw [hval]
  rw [tsum_mul_left]
  rfl

lemma abs_exp_sub_one_le' (y : ℝ) : |Real.exp y - 1| ≤ |y| * Real.exp |y| := by
  rcases le_total 0 y with hy | hy
  · have h1 : 1 ≤ Real.exp y := Real.one_le_exp hy
    have h2 : 1 - y ≤ Real.exp (-y) := by linarith [Real.add_one_le_exp (-y)]
    have h3 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
    rw [abs_of_nonneg (by linarith), abs_of_nonneg hy]
    nlinarith [Real.exp_pos y]
  · have h1 : Real.exp y ≤ 1 := Real.exp_le_one_iff.mpr hy
    have h2 : 1 + y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
    rw [abs_of_nonpos (by linarith), abs_of_nonpos hy]
    have : 1 ≤ Real.exp (-y) := Real.one_le_exp (by linarith)
    nlinarith

lemma continuous_Hm : Continuous Hm := by
  rw [continuous_iff_continuousAt]
  intro x0
  set T := |x0| + 1 with hT
  have hcont : ContinuousOn Hm (Set.Ioo (-T) T) := by
    unfold Hm
    refine continuousOn_tsum (u := fun n : ℕ => T * Real.exp T * (1 / (n : ℝ) ^ 2))
      (fun n => ?_) ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left _) ?_
    · exact (continuous_const.mul (by fun_prop)).continuousOn
    · intro n x hx
      have hxT : |x| ≤ T := (abs_lt.2 ⟨hx.1, hx.2⟩).le
      have hμ : |(μ n : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1
      have hu : |x / (n : ℝ) ^ 2| ≤ T / (n : ℝ) ^ 2 := by
        rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < (n:ℝ)^2)]
        exact div_le_div_of_nonneg_right hxT (by positivity)
      have huT : T / (n : ℝ) ^ 2 ≤ T := div_le_self (by positivity) hn2
      have he := abs_exp_sub_one_le' (-(x / (n : ℝ) ^ 2))
      rw [abs_neg] at he
      have he2 : |x / (n : ℝ) ^ 2| * Real.exp |x / (n : ℝ) ^ 2| ≤ T / (n : ℝ) ^ 2 * Real.exp T :=
        mul_le_mul hu (Real.exp_le_exp.2 (hu.trans huT)) (by positivity) (by positivity)
      have h1 : |(μ n : ℝ)| / n ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      rw [Real.norm_eq_abs, abs_mul, abs_div, Nat.abs_cast]
      calc |(μ n : ℝ)| / n * |Real.exp (-(x / (n : ℝ) ^ 2)) - 1|
          ≤ 1 * (T / (n : ℝ) ^ 2 * Real.exp T) :=
            mul_le_mul h1 (he.trans he2) (abs_nonneg _) zero_le_one
        _ = T * Real.exp T * (1 / (n : ℝ) ^ 2) := by ring
  exact hcont.continuousAt (Ioo_mem_nhds (by linarith [neg_abs_le x0]) (by linarith [le_abs_self x0]))

lemma abs_Hm_le_mul {x : ℝ} (hx : 0 ≤ x) :
    |Hm x| ≤ x * ∑' n : ℕ, 1 / (n : ℝ) ^ 2 := by
  have hs := Real.summable_one_div_nat_pow.mpr one_lt_two
  have e : x * ∑' n : ℕ, 1 / (n : ℝ) ^ 2 = ∑' n : ℕ, x * (1 / (n : ℝ) ^ 2) := tsum_mul_left.symm
  rw [e, ← Real.norm_eq_abs]
  unfold Hm
  refine tsum_of_norm_bounded (hs.mul_left x).hasSum fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hμ : |(μ n : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
  have hu : 0 ≤ x / (n : ℝ) ^ 2 := by positivity
  have he := (abs_exp_neg_sub_one_le hu).trans (min_le_left _ _)
  rw [Real.norm_eq_abs, abs_mul, abs_div, Nat.abs_cast]
  have h1 : |(μ n : ℝ)| / n ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  calc |(μ n : ℝ)| / n * |Real.exp (-(x / (n : ℝ) ^ 2)) - 1| ≤ 1 * (x / (n : ℝ) ^ 2) :=
        mul_le_mul h1 he (abs_nonneg _) zero_le_one
    _ = x * (1 / (n : ℝ) ^ 2) := by ring

/-- **Hardy–Littlewood, the bound ⇒ RH (ε-form).** -/
theorem riemannHypothesis_of_hl_bound
    (hb : ∀ ε > 0, hl =O[atTop] fun x : ℝ => x ^ (-(1 : ℝ) / 4 + ε)) : RiemannHypothesis := by
  refine LeanClassics.Nyman.riemannHypothesis_of_strip fun ρ hρ1 hρ2 hz => ?_
  set ε := (ρ.re - 1 / 2) / 4 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hε1 : ε < 1 / 8 := by rw [hε]; linarith
  set U : Set ℂ := {s | -(1 / 4) + ε < s.re} ∩ {s | s.re < 1} with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hUc : IsPreconnected U :=
    (convex_halfSpace_re_gt _ |>.inter (convex_halfSpace_re_lt _)).isPreconnected
  have hloc : LocallyIntegrableOn (fun x : ℝ => hl x) (Set.Ioi 0) := by
    have : Continuous fun x : ℝ => hl x := by
      simp_rw [hl_eq]; exact Complex.continuous_ofReal.comp continuous_Hm
    exact this.continuousOn.locallyIntegrableOn measurableSet_Ioi
  have htop : (fun x : ℝ => hl x) =O[atTop] (· ^ (-((1 : ℝ) / 4 - ε))) := by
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
    obtain ⟨hs1, hs2⟩ : -(1 / 4) + ε < s.re ∧ s.re < 1 := hs
    exact mellin_differentiableAt_of_isBigO_rpow hloc htop (by simp; linarith)
      hbot (by simp; linarith)
  set Φ : ℂ → ℂ := fun s => riemannZeta₁ (2 * s + 1) * mellin (fun x : ℝ => hl x) (-s) +
    2 * Complex.Gamma (1 - s) with hΦ
  have hΓd : ∀ s ∈ U, DifferentiableAt ℂ Complex.Gamma (1 - s) := by
    intro s hs
    obtain ⟨hs1, hs2⟩ : -(1 / 4) + ε < s.re ∧ s.re < 1 := hs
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

/-- **Hardy–Littlewood's criterion (1918), ε-form**: RH ⇔
`∑_{k ≥ 1} (−x)^k/(k! ζ(2k+1)) = O(x^{−1/4+ε})` for every ε > 0. (Hardy and Littlewood state
the bound `O(x^{−1/4})`; this file proves the ε-form only.) -/
theorem riemannHypothesis_iff_hl_bound :
    RiemannHypothesis ↔ ∀ ε > 0, hl =O[atTop] fun x : ℝ => x ^ (-(1 : ℝ) / 4 + ε) :=
  ⟨hl_bound_of_riemannHypothesis, riemannHypothesis_of_hl_bound⟩

end LeanClassics.HardyLittlewood
