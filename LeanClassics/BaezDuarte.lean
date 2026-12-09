/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/BaezDuarte.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import LeanClassics.Riesz

open Filter Asymptotics Finset Topology
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Nat

/-!
# Báez-Duarte's criterion (2003), both ways

`riemannHypothesis_iff_baezDuarte_bound`: RH holds iff
`c_k = ∑_{j=0}^k (−1)^j C(k,j)/ζ(2j+2) = O(k^{−3/4+ε})` as `k → ∞`, for every ε > 0.
(`riemannZeta` is Mathlib's.)

* `c_eq`: expanding `1/ζ(2j+2) = ∑ μ(n) n^{−2j−2}` and summing the binomial,
  `c_k = ∑_n μ(n)/n² · (1 − 1/n²)^k`.
* `c_bound_of_riemannHypothesis`: RH gives `|M(n)| ≤ K n^θ` (θ = 1/2 + 2ε), and Abel summation
  against `g_k(1/n²)`, `g_k(u) = u(1 − u)^k`, gives `|c_{m+1}| ≤ 11664 K m^{θ/2 − 1}` for `m ≥ 1`.
* `G_eq`: Riesz's Möbius form is the Poisson average of `c_k`:
  `∑ μ(n) (x/n²) e^{−x/n²} = x e^{−x} ∑_k c_k x^k/k!`.
* `riemannHypothesis_of_baezDuarte_bound`: `|c_k| ≤ K (k+1)^{−a}` makes that average
  `O(x^{−a})`, so Riesz's function is `O(x^{1−a})` and Riesz's criterion gives RH.
-/

noncomputable section

namespace LeanClassics.BaezDuarte

/-- Báez-Duarte's sequence `c_k = ∑_{j=0}^k (−1)^j C(k,j)/ζ(2j+2)`. -/
def c (k : ℕ) : ℂ :=
  ∑ j ∈ range (k + 1), (-1 : ℂ) ^ j * (k.choose j : ℂ) / riemannZeta (2 * j + 2)

/-- `g_k(u) = u (1 − u)^k`. -/
def g (k : ℕ) (u : ℝ) : ℝ := u * (1 - u) ^ k

/-- The Möbius form `∑ μ(n) g_k(1/n²)`. -/
def D (k : ℕ) : ℝ := ∑' n : ℕ, (μ n : ℝ) * g k (1 / (n : ℝ) ^ 2)

/-! ### `c_k` as a Möbius sum -/

lemma inv_sq_mem (n : ℕ) : 0 ≤ 1 / (n : ℝ) ^ 2 ∧ 1 / (n : ℝ) ^ 2 ≤ 1 := by
  refine ⟨by positivity, ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
  exact (div_le_one (by linarith)).mpr this

lemma g_nonneg (k : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : 0 ≤ g k u :=
  mul_nonneg hu0 (pow_nonneg (by linarith) _)

lemma g_le (k : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : g k u ≤ u := by
  unfold g
  have : (1 - u) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  nlinarith

lemma abs_mu_le (n : ℕ) : |(μ n : ℝ)| ≤ 1 := by
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)

lemma summable_D (k : ℕ) : Summable fun n : ℕ => (μ n : ℝ) * g k (1 / (n : ℝ) ^ 2) := by
  refine Summable.of_norm_bounded (Real.summable_one_div_nat_pow.mpr one_lt_two) fun n => ?_
  obtain ⟨h0, h1⟩ := inv_sq_mem n
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (g_nonneg k h0 h1)]
  calc |(μ n : ℝ)| * g k (1 / (n : ℝ) ^ 2) ≤ 1 * (1 / (n : ℝ) ^ 2) :=
        mul_le_mul (abs_mu_le n) (g_le k h0 h1) (g_nonneg k h0 h1) zero_le_one
    _ = 1 / (n : ℝ) ^ 2 := one_mul _

lemma summable_mu (j : ℕ) : Summable fun n : ℕ => (μ n : ℂ) / (n : ℂ) ^ (2 * j + 2) := by
  refine Summable.of_norm_bounded (Real.summable_one_div_nat_pow.mpr one_lt_two) fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hμ : ‖(μ n : ℂ)‖ ≤ 1 := by
    rw [show ((μ n : ℤ) : ℂ) = ((μ n : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_eq_abs]
    exact abs_mu_le n
  have hpow : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 * j + 2) := pow_le_pow_right₀ hn1 (by omega)
  rw [norm_div, norm_pow, Complex.norm_natCast, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [norm_nonneg (μ n : ℂ), pow_pos (by linarith : (0:ℝ) < n) 2]

lemma c_eq (k : ℕ) : c k = (D k : ℂ) := by
  have step1 : c k = ∑ j ∈ range (k + 1), ∑' n : ℕ,
      (-1 : ℂ) ^ j * (k.choose j : ℂ) * ((μ n : ℂ) / (n : ℂ) ^ (2 * j + 2)) := by
    unfold c
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [tsum_mul_left, ← Riesz.inv_zeta, div_eq_mul_inv]
  rw [step1, ← Summable.tsum_finsetSum (fun j _ => (summable_mu j).mul_left _)]
  unfold D
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hb : ((1 : ℂ) - 1 / (n : ℂ) ^ 2) ^ k =
      ∑ j ∈ range (k + 1), (-(1 / (n : ℂ) ^ 2)) ^ j * 1 ^ (k - j) * (k.choose j : ℂ) := by
    rw [← add_pow]; ring
  have : (((μ n : ℝ) * g k (1 / (n : ℝ) ^ 2) : ℝ) : ℂ) =
      (μ n : ℂ) * (1 / (n : ℂ) ^ 2) * ((1 : ℂ) - 1 / (n : ℂ) ^ 2) ^ k := by
    simp only [g]; push_cast; ring
  rw [this, hb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [neg_pow (1 / (n : ℂ) ^ 2), div_pow, one_pow, one_pow, ← pow_mul]
  field_simp
  ring

/-! ### RH ⇒ the bound, by Abel summation -/

lemma hasDerivAt_g (k : ℕ) (t : ℝ) :
    HasDerivAt (g (k + 1)) ((1 - t) ^ (k + 1) - (k + 1) * t * (1 - t) ^ k) t := by
  have h1 := ((hasDerivAt_id t).const_sub (1 : ℝ)).pow (k + 1)
  have := (hasDerivAt_id t).mul h1
  refine this.congr_deriv ?_
  simp only [id, Pi.pow_apply, Nat.add_sub_cancel]
  push_cast; ring

lemma abs_deriv_g_le {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |(1 - t) ^ (k + 1) - (k + 1) * t * (1 - t) ^ k| ≤ 81 / (1 + k * t) ^ 2 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set w : ℝ := k * t with hw
  have hw0 : 0 ≤ w := by positivity
  have e : (1 - t) ^ (k + 1) - (k + 1) * t * (1 - t) ^ k = (1 - t) ^ k * (1 - (k + 2) * t) := by
    ring
  rw [e, abs_mul, abs_of_nonneg (pow_nonneg (by linarith) _)]
  have h1 : |1 - (k + 2) * t| ≤ 1 + 3 * w := by
    rw [abs_le]; constructor <;> nlinarith
  have h2 : (1 - t) ^ k ≤ Real.exp (-w) := by
    have : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
    calc (1 - t) ^ k ≤ Real.exp (-t) ^ k := pow_le_pow_left₀ (by linarith) this k
      _ = Real.exp (-w) := by rw [← Real.exp_nat_mul, hw]; ring_nf
  have hc := Riesz.cube_le_exp hw0
  have hpos : 0 < Real.exp w := Real.exp_pos w
  rw [Real.exp_neg] at h2
  rw [le_div_iff₀ (by positivity)]
  calc (1 - t) ^ k * |1 - (k + 2) * t| * (1 + w) ^ 2
      ≤ (Real.exp w)⁻¹ * (3 * (1 + w)) * (1 + w) ^ 2 := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul h2 (h1.trans (by linarith)) (abs_nonneg _)
          (by positivity)) (by positivity)
    _ = 3 * (1 + w) ^ 3 / Real.exp w := by ring
    _ ≤ 81 := by rw [div_le_iff₀ hpos]; linarith

/-- `|g_{k+1}(1/(n+1)²) − g_{k+1}(1/n²)| ≤ 3888 n / (n² + k)²`. -/
lemma abs_g_sub_le {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn : 1 ≤ n) :
    |g (k + 1) (1 / ((n + 1 : ℕ) : ℝ) ^ 2) - g (k + 1) (1 / (n : ℝ) ^ 2)| ≤
      3888 * n / ((n : ℝ) ^ 2 + k) ^ 2 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  set v := 1 / ((n + 1 : ℕ) : ℝ) ^ 2 with hv
  set u := 1 / (n : ℝ) ^ 2 with hu
  have hv0 : 0 ≤ v := by positivity
  have hu1 : u ≤ 1 := (inv_sq_mem n).2
  have hvu : v ≤ u := by
    rw [hv, hu]; push_cast
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (f := g (k + 1))
    (f' := fun t => (1 - t) ^ (k + 1) - (k + 1) * t * (1 - t) ^ k) (C := 81 / (1 + k * v) ^ 2)
    (fun t _ => (hasDerivAt_g k t).hasDerivWithinAt) (fun t ht => by
      rw [Real.norm_eq_abs]
      refine (abs_deriv_g_le hk (hv0.trans ht.1) (ht.2.le.trans hu1)).trans ?_
      gcongr; exact ht.1) u ⟨hvu, le_rfl⟩
  rw [Real.norm_eq_abs, abs_sub_comm] at hmvt
  refine hmvt.trans ?_
  have hnp : (0 : ℝ) < n := by linarith
  have hduv : u - v ≤ 3 / (n : ℝ) ^ 3 := by
    rw [hu, hv]; push_cast
    rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
      (by positivity)]
    nlinarith [pow_pos hnp 2, pow_pos hnp 3, pow_pos hnp 4, pow_pos hnp 5]
  have h1v : ((n : ℝ) ^ 2 + k) / (4 * (n : ℝ) ^ 2) ≤ 1 + k * v := by
    rw [hv]; push_cast
    rw [div_le_iff₀ (by positivity)]
    have : (k : ℝ) * (1 / ((n : ℝ) + 1) ^ 2) * (4 * (n : ℝ) ^ 2) ≥ k := by
      have hq : ((n : ℝ) + 1) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
      rw [ge_iff_le, mul_one_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hq hk0]
    nlinarith
  have hsq : (((n : ℝ) ^ 2 + k) / (4 * (n : ℝ) ^ 2)) ^ 2 ≤ (1 + k * v) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1v 2
  have hA : 81 / (1 + k * v) ^ 2 ≤ 81 * (16 * (n : ℝ) ^ 4) / ((n : ℝ) ^ 2 + k) ^ 2 := by
    calc 81 / (1 + k * v) ^ 2 ≤ 81 / (((n : ℝ) ^ 2 + k) / (4 * (n : ℝ) ^ 2)) ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
      _ = _ := by field_simp; ring
  calc 81 / (1 + k * v) ^ 2 * (u - v)
      ≤ 81 * (16 * (n : ℝ) ^ 4) / ((n : ℝ) ^ 2 + k) ^ 2 * (3 / (n : ℝ) ^ 3) :=
        mul_le_mul hA hduv (by linarith) (by positivity)
    _ = 3888 * n / ((n : ℝ) ^ 2 + k) ^ 2 := by field_simp; ring

/-- With `|M(n)| ≤ K n^θ` for all `n`, `|D(k+1)| ≤ 11664 K k^{θ/2} / k` for `k ≥ 1`. -/
lemma abs_D_le {θ K : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hK0 : 0 ≤ K)
    (hK : ∀ n : ℕ, |∑ d ∈ Ioc 0 n, (μ d : ℝ)| ≤ K * (n : ℝ) ^ θ) {k : ℕ} (hk : 1 ≤ k) :
    |D (k + 1)| ≤ 11664 * K * (k : ℝ) ^ (θ / 2) / k := by
  have hx : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hx0 : (0 : ℝ) < k := by linarith
  set a : ℕ → ℝ := fun n => (μ n : ℝ) with ha
  set b : ℕ → ℝ := fun n => g (k + 1) (1 / (n : ℝ) ^ 2) with hb
  have hP : Tendsto (fun N => ∑ n ∈ range (N + 1), a n * b n) atTop (𝓝 (D (k + 1))) :=
    ((summable_D (k + 1)).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have hA : ∀ n, |∑ m ∈ range (n + 1), a m| ≤ K * (n : ℝ) ^ θ := fun n => by
    rw [← LeanClassics.MoebiusSeries.icc_eq_range _ (by simp [ha]), LiouvilleRH.icc_eq]
    exact hK n
  set B : ℝ := 3888 * K * (3 * (k : ℝ) ^ (θ / 2)) / k with hB
  have hbound : ∀ N : ℕ, 1 ≤ N →
      |∑ n ∈ range (N + 1), a n * b n| ≤ K * (N : ℝ) ^ (-(2 - θ)) + B := by
    intro N hN
    have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hN0 : (0 : ℝ) < N := by linarith
    rw [LeanClassics.MoebiusDivN.abel a b N]
    have hbd : |(∑ m ∈ range (N + 1), a m) * b N| ≤ K * (N : ℝ) ^ (-(2 - θ)) := by
      obtain ⟨h0, h1⟩ := inv_sq_mem N
      rw [abs_mul, abs_of_nonneg (g_nonneg _ h0 h1)]
      have e : (N : ℝ) ^ (-(2 - θ)) = (N : ℝ) ^ θ / (N : ℝ) ^ 2 := by
        rw [show -(2 - θ) = θ - 2 by ring, Real.rpow_sub hN0, Real.rpow_two]
      rw [e]
      calc |∑ m ∈ range (N + 1), a m| * b N ≤ K * (N : ℝ) ^ θ * (1 / (N : ℝ) ^ 2) :=
            mul_le_mul (hA N) (g_le _ h0 h1) (g_nonneg _ h0 h1) (by positivity)
        _ = K * ((N : ℝ) ^ θ / (N : ℝ) ^ 2) := by ring
    set f : ℕ → ℝ := fun n => 3888 * K * ((n : ℝ) ^ (1 + θ) / ((n : ℝ) ^ 2 + k) ^ 2) with hf
    have hterm : ∀ n ∈ range N,
        |(∑ m ∈ range (n + 1), a m) * (b (n + 1) - b n)| ≤ f n := by
      intro n _
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp only [ha, hf, zero_add, Finset.range_one, Finset.sum_singleton,
          ArithmeticFunction.map_zero, Int.cast_zero, zero_mul, abs_zero]
        positivity
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hd := abs_g_sub_le hk hn
      rw [abs_mul]
      have e : (n : ℝ) ^ (1 + θ) = (n : ℝ) * (n : ℝ) ^ θ := by
        rw [Real.rpow_add (by linarith), Real.rpow_one]
      calc |∑ m ∈ range (n + 1), a m| * |b (n + 1) - b n|
          ≤ K * (n : ℝ) ^ θ * (3888 * n / ((n : ℝ) ^ 2 + k) ^ 2) :=
            mul_le_mul (hA n) (by simpa [hb] using hd) (abs_nonneg _) (by positivity)
        _ = f n := by rw [hf]; dsimp only; rw [e]; ring
    have hsum : ∑ n ∈ range N, f n = ∑ n ∈ Ioo 0 N, f n := by
      refine (Finset.sum_subset (fun n hn => by
        simp only [Finset.mem_Ioo] at hn; simp only [Finset.mem_range]; omega) ?_).symm
      intro n hn hn'
      have : n = 0 := by simp only [Finset.mem_range, Finset.mem_Ioo] at hn hn'; omega
      subst this
      simp [hf, Real.zero_rpow (by linarith : (1 : ℝ) + θ ≠ 0)]
    have hS := Riesz.sum_le hx hθ0 hθ1 N
    have hfs : ∑ n ∈ Ioo 0 N, f n ≤ B := by
      have e : ∑ n ∈ Ioo 0 N, f n = 3888 * K / k *
          ∑ n ∈ Ioo 0 N, (k : ℝ) * (n : ℝ) ^ (1 + θ) / ((n : ℝ) ^ 2 + k) ^ 2 := by
        rw [hf, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        field_simp
      rw [e, hB]
      calc 3888 * K / k * ∑ n ∈ Ioo 0 N, (k : ℝ) * (n : ℝ) ^ (1 + θ) / ((n : ℝ) ^ 2 + k) ^ 2
          ≤ 3888 * K / k * (3 * (k : ℝ) ^ (θ / 2)) := mul_le_mul_of_nonneg_left hS (by positivity)
        _ = _ := by ring
    calc |(∑ m ∈ range (N + 1), a m) * b N -
          ∑ n ∈ range N, (∑ m ∈ range (n + 1), a m) * (b (n + 1) - b n)|
        ≤ |(∑ m ∈ range (N + 1), a m) * b N| +
          |∑ n ∈ range N, (∑ m ∈ range (n + 1), a m) * (b (n + 1) - b n)| := abs_sub _ _
      _ ≤ K * (N : ℝ) ^ (-(2 - θ)) + ∑ n ∈ range N, f n := by
          gcongr
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
      _ ≤ K * (N : ℝ) ^ (-(2 - θ)) + B := by rw [hsum]; linarith
  have hlim : Tendsto (fun N : ℕ => K * (N : ℝ) ^ (-(2 - θ)) + B) atTop (𝓝 (K * 0 + B)) :=
    (((tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < 2 - θ)).comp
      tendsto_natCast_atTop_atTop).const_mul K).add_const B
  rw [mul_zero, zero_add] at hlim
  have := le_of_tendsto_of_tendsto hP.abs hlim
    (eventually_atTop.2 ⟨1, fun N hN => hbound N hN⟩)
  calc |D (k + 1)| ≤ B := this
    _ = 11664 * K * (k : ℝ) ^ (θ / 2) / k := by rw [hB]; ring

/-- **Báez-Duarte (2003), RH ⇒ the bound**: under RH, `c_k = O(k^{−3/4+ε})`. -/
theorem c_bound_of_riemannHypothesis (hRH : RiemannHypothesis) :
    ∀ ε > 0, c =O[atTop] fun k : ℕ => (k : ℝ) ^ (-(3 : ℝ) / 4 + ε) := by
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
      |∑ d ∈ Ioc 0 m, (μ d : ℝ)| ≤ C * (m : ℝ) ^ ((1 : ℝ) / 2 + 2 * ε') := by
    filter_upwards [hC] with m hm
    rwa [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), LiouvilleRH.icc_eq] at hm
  obtain ⟨K, hK0, hK⟩ := LiouvilleRH.global_bound (G := fun m => ∑ d ∈ Ioc 0 m, (μ d : ℝ))
    (by positivity) (by simp) hev
  refine IsBigO.of_bound (23328 * K) ?_
  filter_upwards [eventually_ge_atTop 2] with k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  rw [c_eq, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  refine (abs_D_le (θ := 1 / 2 + 2 * ε') (by positivity) (by linarith) hK0 hK hm).trans ?_
  -- m^{θ/2}/m = m^{−3/4+ε'} ≤ 2 (m+1)^{−3/4+ε'} ≤ 2 (m+1)^{−3/4+ε}
  set e := -(3 : ℝ) / 4 + ε' with he
  have he0 : e ≤ 0 := by rw [he]; linarith
  have h1 : (m : ℝ) ^ ((1 / 2 + 2 * ε') / 2) / m = (m : ℝ) ^ e := by
    rw [he, show -(3 : ℝ) / 4 + ε' = (1 / 2 + 2 * ε') / 2 - 1 by ring, Real.rpow_sub hm0,
      Real.rpow_one]
  have h2 : (m : ℝ) ^ e ≤ 2 * ((m + 1 : ℕ) : ℝ) ^ e := by
    have hle : (((m + 1 : ℕ) : ℝ) / 2) ≤ m := by push_cast; linarith
    have := Real.rpow_le_rpow_of_nonpos (by positivity) hle he0
    rw [Real.div_rpow (by positivity) (by norm_num)] at this
    have h2e : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ e := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (show (-1 : ℝ) ≤ e by rw [he]; linarith)
      rwa [Real.rpow_neg_one, ← one_div] at this
    refine this.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have : 0 ≤ ((m + 1 : ℕ) : ℝ) ^ e := by positivity
    nlinarith
  have h3 : ((m + 1 : ℕ) : ℝ) ^ e ≤ ((m + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 4 + ε) :=
    Real.rpow_le_rpow_of_exponent_le (by push_cast; linarith) (by rw [he]; linarith)
  calc 11664 * K * (m : ℝ) ^ ((1 / 2 + 2 * ε') / 2) / m
      = 11664 * K * ((m : ℝ) ^ ((1 / 2 + 2 * ε') / 2) / m) := by ring
    _ = 11664 * K * (m : ℝ) ^ e := by rw [h1]
    _ ≤ 11664 * K * (2 * ((m + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 4 + ε)) :=
        mul_le_mul_of_nonneg_left (h2.trans (by linarith)) (by positivity)
    _ = 23328 * K * ((m + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 4 + ε) := by ring

/-! ### The bound ⇒ RH, through Riesz's criterion -/

lemma exp_eq_tsum (y : ℝ) : Real.exp y = ∑' k : ℕ, y ^ k / (k ! : ℝ) := by
  rw [Real.exp_eq_exp_ℝ, (NormedSpace.expSeries_div_hasSum_exp y).tsum_eq]

lemma hasSum_exp (y : ℝ) : HasSum (fun k : ℕ => y ^ k / (k ! : ℝ)) (Real.exp y) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp y

/-- Riesz's Möbius form is the Poisson average of the `c_k`:
`∑ μ(n) (x/n²) e^{−x/n²} = x e^{−x} ∑_k D(k) x^k/k!`. -/
lemma G_eq (x : ℝ) :
    Riesz.G x = x * Real.exp (-x) * ∑' k : ℕ, D k * x ^ k / (k ! : ℝ) := by
  set F : ℕ → ℕ → ℝ := fun k n => (μ n : ℝ) * g k (1 / (n : ℝ) ^ 2) * (x ^ k / (k ! : ℝ))
    with hF
  have hsum : Summable (Function.uncurry F) := by
    have hf : Summable fun k : ℕ => ‖|x| ^ k / (k ! : ℝ)‖ := by
      simpa only [Real.norm_eq_abs] using (Real.summable_pow_div_factorial |x|).abs
    have hg : Summable fun n : ℕ => ‖1 / (n : ℝ) ^ 2‖ := by
      simp only [Real.norm_eq_abs]
      refine (Real.summable_one_div_nat_pow.mpr one_lt_two).congr fun n => ?_
      rw [abs_of_nonneg (by positivity)]
    refine Summable.of_norm_bounded (summable_mul_of_summable_norm hf hg) fun ⟨k, n⟩ => ?_
    obtain ⟨h0, h1⟩ := inv_sq_mem n
    simp only [hF, Function.uncurry_apply_pair, norm_mul, Real.norm_eq_abs]
    rw [abs_of_nonneg (g_nonneg k h0 h1), abs_div, abs_pow, Nat.abs_cast]
    calc |(μ n : ℝ)| * g k (1 / (n : ℝ) ^ 2) * (|x| ^ k / (k ! : ℝ))
        ≤ 1 * (1 / (n : ℝ) ^ 2) * (|x| ^ k / (k ! : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (abs_mu_le n) (g_le k h0 h1)
            (g_nonneg k h0 h1) zero_le_one) (by positivity)
      _ = |x| ^ k / (k ! : ℝ) * (1 / (n : ℝ) ^ 2) := by ring
  have step1 : ∑' k : ℕ, D k * x ^ k / (k ! : ℝ) = ∑' k : ℕ, ∑' n : ℕ, F k n := by
    refine tsum_congr fun k => ?_
    rw [hF, mul_div_assoc, D, tsum_mul_right]
  rw [step1, ← hsum.tsum_comm, ← tsum_mul_left, Riesz.G]
  refine tsum_congr fun n => ?_
  have inner : ∑' k : ℕ, F k n =
      (μ n : ℝ) * (1 / (n : ℝ) ^ 2) * Real.exp (x * (1 - 1 / (n : ℝ) ^ 2)) := by
    rw [exp_eq_tsum, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [hF]; simp only [g]; rw [mul_pow]; ring
  rw [inner]
  have e : Real.exp (-x) * Real.exp (x * (1 - 1 / (n : ℝ) ^ 2)) = Real.exp (-(x / (n : ℝ) ^ 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  simp only [Riesz.h]
  calc (μ n : ℝ) * (x / (n : ℝ) ^ 2 * Real.exp (-(x / (n : ℝ) ^ 2)))
      = x * (μ n : ℝ) * (1 / (n : ℝ) ^ 2) *
        (Real.exp (-x) * Real.exp (x * (1 - 1 / (n : ℝ) ^ 2))) := by rw [e]; ring
    _ = _ := by ring

/-- `(k+1)^{−a} ≤ (x/2)^{−a} + 2^{x/2} 2^{−(k+1)}`. -/
lemma rpow_le_split {a x : ℝ} (ha : 0 ≤ a) (hx : 0 < x) (k : ℕ) :
    ((k : ℝ) + 1) ^ (-a) ≤ (x / 2) ^ (-a) + Real.exp (x / 2 * Real.log 2) * (1 / 2) ^ (k + 1) := by
  by_cases h : x / 2 ≤ (k : ℝ) + 1
  · have := Real.rpow_le_rpow_of_nonpos (by positivity) h (by linarith : -a ≤ 0)
    have : 0 ≤ Real.exp (x / 2 * Real.log 2) * (1 / 2 : ℝ) ^ (k + 1) := by positivity
    linarith
  · push Not at h
    have h1 : ((k : ℝ) + 1) ^ (-a) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])
        (by linarith)
    have h2 : (1 / 2 : ℝ) ^ (k + 1) = Real.exp (-(((k : ℝ) + 1) * Real.log 2)) := by
      rw [show -(((k : ℝ) + 1) * Real.log 2) = ((k + 1 : ℕ) : ℝ) * (-Real.log 2) by
        push_cast; ring, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num), one_div]
    have h3 : 1 ≤ Real.exp (x / 2 * Real.log 2) * (1 / 2) ^ (k + 1) := by
      rw [h2, ← Real.exp_add]
      refine Real.one_le_exp ?_
      have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      nlinarith
    have : 0 ≤ (x / 2) ^ (-a) := by positivity
    linarith

/-- With `|D k| ≤ K (k+1)^{−a}` for all `k` (`0 ≤ a ≤ 1`), `|G(x)| ≤ 6 K x^{1−a}` for `x ≥ 1`. -/
lemma abs_G_le {a K : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hK0 : 0 ≤ K)
    (hK : ∀ k : ℕ, |D k| ≤ K * ((k : ℝ) + 1) ^ (-a)) {x : ℝ} (hx : 1 ≤ x) :
    |Riesz.G x| ≤ 6 * K * x ^ (1 - a) := by
  have hx0 : 0 < x := by linarith
  set E := Real.exp (x / 2 * Real.log 2) with hE
  have hB : HasSum (fun k : ℕ => K * ((x / 2) ^ (-a) * (x ^ k / (k ! : ℝ)) +
      E * (1 / 2) * ((x / 2) ^ k / (k ! : ℝ))))
      (K * ((x / 2) ^ (-a) * Real.exp x + E * (1 / 2) * Real.exp (x / 2))) :=
    (((hasSum_exp x).mul_left _).add ((hasSum_exp (x / 2)).mul_left _)).mul_left K
  have hT : ‖∑' k : ℕ, D k * x ^ k / (k ! : ℝ)‖ ≤
      K * ((x / 2) ^ (-a) * Real.exp x + E * (1 / 2) * Real.exp (x / 2)) := by
    refine tsum_of_norm_bounded hB fun k => ?_
    have hxk : 0 ≤ x ^ k / (k ! : ℝ) := by positivity
    rw [Real.norm_eq_abs, mul_div_assoc, abs_mul, abs_of_nonneg hxk]
    have hs := rpow_le_split ha0 hx0 k
    calc |D k| * (x ^ k / (k ! : ℝ)) ≤ K * ((k : ℝ) + 1) ^ (-a) * (x ^ k / (k ! : ℝ)) :=
          mul_le_mul_of_nonneg_right (hK k) hxk
      _ ≤ K * ((x / 2) ^ (-a) + E * (1 / 2) ^ (k + 1)) * (x ^ k / (k ! : ℝ)) := by
          gcongr
      _ = _ := by
          rw [show (x / 2) ^ k = x ^ k * (1 / 2) ^ k by rw [div_eq_mul_one_div x, mul_pow]]
          ring
  rw [G_eq, abs_mul, abs_of_nonneg (by positivity)]
  rw [Real.norm_eq_abs] at hT
  have hc : Real.log 2 ≤ 3 / 4 := by linarith [Real.log_two_lt_d9]
  -- x e^{−x} (x/2)^{−a} e^x = 2^a x^{1−a}
  have h1 : (x / 2) ^ (-a) = 2 ^ a * x ^ (-a) := by
    rw [Real.div_rpow hx0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      div_inv_eq_mul, mul_comm]
  have h2a : (2 : ℝ) ^ a ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ha1
  have hxa : x * x ^ (-a) = x ^ (1 - a) := by
    rw [sub_eq_add_neg, Real.rpow_add hx0, Real.rpow_one]
  have hx1a : 1 ≤ x ^ (1 - a) := Real.one_le_rpow hx (by linarith)
  -- x e^{−x} E e^{x/2}/2 = x e^{−cx}/2 ≤ 4, c = (1 − log 2)/2 ≥ 1/8
  have h3 : x * Real.exp (-x) * (E * (1 / 2) * Real.exp (x / 2)) ≤ 4 := by
    have e : Real.exp (-x) * (E * Real.exp (x / 2)) = Real.exp (-((1 - Real.log 2) / 2 * x)) := by
      rw [hE, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hcx : (1 - Real.log 2) / 2 * x ≤ Real.exp ((1 - Real.log 2) / 2 * x) := by
      linarith [Real.add_one_le_exp ((1 - Real.log 2) / 2 * x)]
    have hpos := Real.exp_pos ((1 - Real.log 2) / 2 * x)
    have : x * Real.exp (-((1 - Real.log 2) / 2 * x)) ≤ 8 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hpos]
      nlinarith
    calc x * Real.exp (-x) * (E * (1 / 2) * Real.exp (x / 2))
        = x * (Real.exp (-x) * (E * Real.exp (x / 2))) / 2 := by ring
      _ = x * Real.exp (-((1 - Real.log 2) / 2 * x)) / 2 := by rw [e]
      _ ≤ 4 := by linarith
  have hmain : x * Real.exp (-x) * ((x / 2) ^ (-a) * Real.exp x) ≤ 2 * x ^ (1 - a) := by
    have : x * Real.exp (-x) * ((x / 2) ^ (-a) * Real.exp x) = 2 ^ a * (x * x ^ (-a)) := by
      rw [h1, show x * Real.exp (-x) * (2 ^ a * x ^ (-a) * Real.exp x) =
        2 ^ a * (x * x ^ (-a)) * (Real.exp (-x) * Real.exp x) by ring, ← Real.exp_add]
      simp
    rw [this, hxa]
    exact mul_le_mul_of_nonneg_right h2a (by positivity)
  calc x * Real.exp (-x) * |∑' k : ℕ, D k * x ^ k / (k ! : ℝ)|
      ≤ x * Real.exp (-x) * (K * ((x / 2) ^ (-a) * Real.exp x + E * (1 / 2) * Real.exp (x / 2))) :=
        mul_le_mul_of_nonneg_left hT (by positivity)
    _ = K * (x * Real.exp (-x) * ((x / 2) ^ (-a) * Real.exp x) +
          x * Real.exp (-x) * (E * (1 / 2) * Real.exp (x / 2))) := by ring
    _ ≤ K * (2 * x ^ (1 - a) + 4 * x ^ (1 - a)) :=
        mul_le_mul_of_nonneg_left (add_le_add hmain (h3.trans (by linarith))) hK0
    _ = 6 * K * x ^ (1 - a) := by ring

/-- `m^e ≤ 2 (m+1)^e` for `m ≥ 1`, `−1 ≤ e ≤ 0`. -/
lemma rpow_le_two_mul {m : ℕ} (hm : 1 ≤ m) {e : ℝ} (he0 : e ≤ 0) (he1 : -1 ≤ e) :
    (m : ℝ) ^ e ≤ 2 * ((m : ℝ) + 1) ^ e := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hle : ((m : ℝ) + 1) / 2 ≤ m := by linarith
  have := Real.rpow_le_rpow_of_nonpos (by positivity) hle he0
  rw [Real.div_rpow (by positivity) (by norm_num)] at this
  have h2e : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ e := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) he1
    rwa [Real.rpow_neg_one, ← one_div] at this
  refine this.trans ?_
  rw [div_le_iff₀ (by positivity)]
  have : 0 ≤ ((m : ℝ) + 1) ^ e := by positivity
  nlinarith

/-- **Báez-Duarte (2003), the bound ⇒ RH.** -/
theorem riemannHypothesis_of_c_bound
    (hb : ∀ ε > 0, c =O[atTop] fun k : ℕ => (k : ℝ) ^ (-(3 : ℝ) / 4 + ε)) :
    RiemannHypothesis := by
  refine Riesz.riemannHypothesis_of_riesz_bound fun ε hε => ?_
  set ε' := min ε (1 / 8) with hε'
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  have hε'1 : ε' ≤ 1 / 8 := min_le_right _ _
  have hε'2 : ε' ≤ ε := min_le_left _ _
  set a := (3 : ℝ) / 4 - ε' with ha
  have ha0 : 0 ≤ a := by rw [ha]; linarith
  have ha1 : a ≤ 1 := by rw [ha]; linarith
  obtain ⟨C, hC⟩ := (hb ε' hε'0).bound
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hC
  set C' := max C 0 with hC'
  set K := 2 * C' + ∑ k ∈ range (k₀ + 1), |D k| * ((k : ℝ) + 1) ^ a with hKdef
  have hS0 : 0 ≤ ∑ k ∈ range (k₀ + 1), |D k| * ((k : ℝ) + 1) ^ a :=
    Finset.sum_nonneg fun k _ => by positivity
  have hK0 : 0 ≤ K := by rw [hKdef]; have := le_max_right C 0; positivity
  have hK : ∀ k : ℕ, |D k| ≤ K * ((k : ℝ) + 1) ^ (-a) := by
    intro k
    have hp : 0 < ((k : ℝ) + 1) ^ (-a) := by positivity
    by_cases hk : k₀ < k ∧ 1 ≤ k
    · have h := hk₀ k hk.1.le
      rw [c_eq, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity),
        show -(3 : ℝ) / 4 + ε' = -a by rw [ha]; ring] at h
      have h2 := rpow_le_two_mul hk.2 (by linarith : -a ≤ 0) (by linarith : -1 ≤ -a)
      calc |D k| ≤ C * (k : ℝ) ^ (-a) := h
        _ ≤ C' * (k : ℝ) ^ (-a) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ C' * (2 * ((k : ℝ) + 1) ^ (-a)) :=
            mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
        _ ≤ K * ((k : ℝ) + 1) ^ (-a) := by
            rw [hKdef]; nlinarith
    · have hkr : k ∈ range (k₀ + 1) := by
        rw [Finset.mem_range]; by_contra h; push Not at h
        apply hk; constructor <;> omega
      have hsingle := Finset.single_le_sum (f := fun k : ℕ => |D k| * ((k : ℝ) + 1) ^ a)
        (fun k _ => by positivity) hkr
      have e : |D k| = |D k| * ((k : ℝ) + 1) ^ a * ((k : ℝ) + 1) ^ (-a) := by
        rw [mul_assoc, ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, mul_one]
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ hp.le
      have := le_max_right C 0
      rw [hKdef]; linarith
  refine IsBigO.of_bound (6 * K) ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  rw [Riesz.riesz_eq, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  refine (abs_G_le ha0 ha1 hK0 hK hx).trans ?_
  have : x ^ (1 - a) ≤ x ^ ((1 : ℝ) / 4 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hx (by rw [ha]; linarith)
  exact mul_le_mul_of_nonneg_left this (by positivity)

/-- **Báez-Duarte's criterion (2003)**: RH ⇔ `c_k = ∑_{j=0}^k (−1)^j C(k,j)/ζ(2j+2) =
O(k^{−3/4+ε})` for every ε > 0. -/
theorem riemannHypothesis_iff_c_bound :
    RiemannHypothesis ↔ ∀ ε > 0, c =O[atTop] fun k : ℕ => (k : ℝ) ^ (-(3 : ℝ) / 4 + ε) :=
  ⟨c_bound_of_riemannHypothesis, riemannHypothesis_of_c_bound⟩

end LeanClassics.BaezDuarte
