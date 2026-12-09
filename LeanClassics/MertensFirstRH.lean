/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/MertensFirstRH.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import LeanClassics.VonMangoldtDivN
import LeanClassics.PiCriterion

/-!
# RH ⇔ ∑_{p ≤ N} log p/p = log N + E + O(N^{−1/2+ε})

`riemannHypothesis_iff_sum_log_prime_div`: RH holds iff
`∑_{p ≤ N} log p/p − log N − E = O(N^{−1/2+ε})` for every `ε > 0`, where
`E = −γ − ∑_{n ≥ 1} (Λ(n) − w(n))/n`, `w(n) = log n` for prime `n` and `0` otherwise, so the series
runs over the prime powers `p^k`, `k ≥ 2` (classically it equals `∑_p log p/(p(p − 1))`; that
regrouping is not proved here).

Write `b(n) = w(n) − 1`, so `∑_{n ≤ N} b(n) = θ(N) − N` and
`∑_{p ≤ N} log p/p = m(N) + H_N` with `m(N) = ∑_{n ≤ N} b(n)/n`.
* (⇒) Under RH, `θ(N) − N = O(N^θ)` for every `θ > 1/2` (`PiCriterion`), so `m(N) → L` and
  `VonMangoldtDivN`'s Abel summation gives `m(N) − L = O(N^{−1/2+ε})`. The partial sums of the
  nonnegative series `∑ (Λ(n) − w(n))/n` are `m_Λ(N) − m(N)`, which converge to `−2γ − L`
  (`VonMangoldtDivN.limit_eq`), so `L = −2γ − ∑ (Λ(n) − w(n))/n = E − γ`, and
  `H_N − log N − γ = O(1/N)`.
* (⇐) `m(N) − (E − γ) = O(N^{−1/2+ε})`; adding `γ − E` to `b(1)` and summing by parts against
  `n^{1−σ}` makes `∑ b(n)/n^σ` converge for every `σ > 1/2`, so `θ(N) − N = O(N^{1/2+ε})`
  (`LiouvilleSeries.bound_iff_series_converges`), which is the θ criterion
  (`PiCriterion.riemannHypothesis_iff_theta_bound`).
-/

open Filter Topology Asymptotics
open scoped ArithmeticFunction.vonMangoldt

noncomputable section

namespace LeanClassics.MertensFirstRH

open LiouvilleSeries (S A S_eq)
open VonMangoldtDivN (S_one_isBigO converges_of_isBigO harmonic_isBigO)

/-- `w(n) = log n` for prime `n`, `0` otherwise. -/
def w (n : ℕ) : ℝ := if n.Prime then Real.log n else 0

/-- `b(n) = w(n) − 1` for `n ≥ 1`, `b(0) = 0`. -/
def b (n : ℕ) : ℝ := if n = 0 then 0 else w n - 1

lemma b_zero : b 0 = 0 := by simp [b]

/-- `d(n) = (Λ(n) − w(n))/n`, supported on the prime powers `p^k`, `k ≥ 2`. -/
def d (n : ℕ) : ℝ := (Λ n - w n) / n

/-- The constant `E = −γ − ∑_{n ≥ 1} (Λ(n) − w(n))/n`. -/
def E : ℝ := -Real.eulerMascheroniConstant - ∑' n, d n

lemma w_le (n : ℕ) : w n ≤ Λ n := by
  unfold w
  split_ifs with hp
  · rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
  · exact ArithmeticFunction.vonMangoldt_nonneg

lemma d_nonneg (n : ℕ) : 0 ≤ d n :=
  div_nonneg (sub_nonneg.2 (w_le n)) (Nat.cast_nonneg n)

lemma sum_Icc_w (N : ℕ) : ∑ n ∈ Finset.Icc 1 N, w n = Chebyshev.theta N := by
  have hI : Finset.Ioc 0 N = Finset.Icc 1 N := by ext k; simp; omega
  rw [Chebyshev.theta, Nat.floor_natCast, Finset.sum_filter, hI]
  rfl

lemma A_b (N : ℕ) : A b N = Chebyshev.theta N - N := by
  rw [← LiouvilleSeries.A_eq_icc b b_zero]
  have h : ∀ n ∈ Finset.Icc 1 N, b n = w n - 1 := fun n hn => by
    have : n ≠ 0 := by simp at hn; omega
    simp [b, this]
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, sum_Icc_w]
  simp

/-- `∑_{p ≤ N} log p/p = ∑_{n ≤ N} b(n)/n + H_N`. -/
lemma sum_eq (N : ℕ) :
    ∑ p ∈ Finset.Icc 1 N with p.Prime, Real.log p / p = S b 1 N + harmonic N := by
  rw [← LiouvilleSeries.S_eq_icc b b_zero, harmonic_eq_sum_Icc, Finset.sum_filter]
  push_cast
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : n ≠ 0 := by simp at hn; omega
  simp only [b, w, hn0, if_false, Real.rpow_one]
  split_ifs <;> ring

/-- `∑_{n ≤ N} (Λ(n) − w(n))/n = m_Λ(N) − m(N)`. -/
lemma sum_d (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), d n = S VonMangoldtDivN.a 1 N - S b 1 N := by
  simp only [S, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [d]
  have hn0 : n ≠ 0 := hn.ne'
  simp only [d, VonMangoldtDivN.a, b, hn0, if_false, Real.rpow_neg_one]
  rw [div_eq_mul_inv]; ring

/-- Under RH, `θ(n) − n = O(n^θ)` for every `θ > 1/2`. -/
lemma A_b_eventually (hRH : RiemannHypothesis) {θ : ℝ} (hθ : 1 / 2 < θ) :
    ∃ C, ∀ᶠ n : ℕ in atTop, |A b n| ≤ C * (n : ℝ) ^ θ := by
  obtain ⟨C, hC⟩ := ((PiCriterion.theta_bound_of_riemannHypothesis hRH (θ - 1 / 2)
    (by linarith)).comp_tendsto tendsto_natCast_atTop_atTop).bound
  refine ⟨C, ?_⟩
  filter_upwards [hC] with n hn
  have e : (1 : ℝ) / 2 + (θ - 1 / 2) = θ := by ring
  simp only [Function.comp, Real.norm_eq_abs, e] at hn
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ θ)] at hn
  rw [A_b]; exact hn

/-- `f` with `L` removed at `n = 1`. -/
def shift (f : ℕ → ℝ) (L : ℝ) (n : ℕ) : ℝ := f n - if n = 1 then L else 0

lemma S_shift (f : ℕ → ℝ) (L : ℝ) {N : ℕ} (hN : 1 ≤ N) : S (shift f L) 1 N = S f 1 N - L := by
  simp only [S, shift, sub_mul, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single 1 (fun k _ hk => by simp [hk])
    (fun h => absurd (Finset.mem_range.2 (by omega)) h)]
  simp

lemma A_shift (f : ℕ → ℝ) (L : ℝ) {N : ℕ} (hN : 1 ≤ N) : A (shift f L) N = A f N - L := by
  simp only [A, shift, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single 1 (fun k _ hk => by simp [hk])
    (fun h => absurd (Finset.mem_range.2 (by omega)) h)]
  simp

/-- Abel summation with the limit removed: if `A f(n) = O(n^θ)` for every `θ > 1/2` and
`∑ f(n)/n → L`, then `∑_{n ≤ N} f(n)/n − L = O(N^{−1/2+ε})`. -/
lemma R_isBigO (f : ℕ → ℝ)
    (hA : ∀ θ : ℝ, 1 / 2 < θ → ∃ C, ∀ᶠ n : ℕ in atTop, |A f n| ≤ C * (n : ℝ) ^ θ)
    {L : ℝ} (hL : Tendsto (S f 1) atTop (𝓝 L)) {ε : ℝ} (hε : 0 < ε) :
    (fun N : ℕ => S f 1 N - L) =O[atTop] fun N : ℕ => (N : ℝ) ^ (-(1 : ℝ) / 2 + ε) := by
  have hA' : ∀ θ : ℝ, 1 / 2 < θ → ∃ C, ∀ᶠ n : ℕ in atTop, |A (shift f L) n| ≤ C * (n : ℝ) ^ θ := by
    intro θ hθ
    obtain ⟨C, hC⟩ := hA θ hθ
    refine ⟨C + |L|, ?_⟩
    filter_upwards [hC, eventually_ge_atTop 1] with n hn hn1
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have h1 : 1 ≤ (n : ℝ) ^ θ := Real.one_le_rpow hn1' (by linarith)
    rw [A_shift f L hn1]
    have i1 := abs_sub (A f n) L
    have i2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg L)
    nlinarith
  have hS : Tendsto (S (shift f L) 1) atTop (𝓝 0) := by
    have : Tendsto (fun N => S f 1 N - L) atTop (𝓝 0) := by simpa using hL.sub_const L
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [S_shift f L hN]
  refine (S_one_isBigO (shift f L) hA' hS hε).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [S_shift f L hN]

/-- **Under RH, `∑_{p ≤ N} log p/p = log N + E + O(N^{−1/2+ε})`** for every `ε > 0`. -/
theorem sum_log_prime_div_of_riemannHypothesis (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    (fun N : ℕ => ∑ p ∈ Finset.Icc 1 N with p.Prime, Real.log p / p - Real.log N - E) =O[atTop]
      fun N : ℕ => (N : ℝ) ^ (-(1 : ℝ) / 2 + ε) := by
  obtain ⟨Lψ, hLψ⟩ := VonMangoldtDivN.exists_limit hRH
  have hLψγ := VonMangoldtDivN.limit_eq hRH hLψ
  obtain ⟨C, hC⟩ := A_b_eventually hRH (θ := 3 / 4) (by norm_num)
  obtain ⟨L, hL⟩ := LiouvilleSeries.converges_of_bound b (σ := 1) (by norm_num) (by norm_num) hC
  -- the prime-power series
  have hd : HasSum d (Lψ - L) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg d_nonneg, ← Filter.tendsto_add_atTop_iff_nat 1]
    exact (hLψ.sub hL).congr fun N => (sum_d N).symm
  have hLE : L + Real.eulerMascheroniConstant = E := by
    rw [E, hd.tsum_eq, hLψγ]; ring
  refine ((R_isBigO b (fun θ hθ => A_b_eventually hRH hθ) hL hε).add
    (harmonic_isBigO hε)).congr' (Eventually.of_forall fun N => ?_) EventuallyEq.rfl
  dsimp only
  rw [sum_eq, ← hLE]
  ring

/-- `θ(N) − N = O(N^θ)` on the integers gives `θ(x) − x = O(x^θ)` on the reals. -/
lemma theta_real {θ : ℝ} (hθ : 0 ≤ θ)
    (h : (fun N : ℕ => Chebyshev.theta N - N) =O[atTop] fun N : ℕ => (N : ℝ) ^ θ) :
    (fun x : ℝ => Chebyshev.theta x - x) =O[atTop] fun x : ℝ => x ^ θ := by
  have h1 := h.comp_tendsto (tendsto_nat_floor_atTop (α := ℝ))
  have h2 : (fun x : ℝ => ((⌊x⌋₊ : ℕ) : ℝ) ^ θ) =O[atTop] fun x : ℝ => x ^ θ := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity), one_mul]
    exact Real.rpow_le_rpow (by positivity) (Nat.floor_le hx) hθ
  have h3 : (fun x : ℝ => ((⌊x⌋₊ : ℕ) : ℝ) - x) =O[atTop] fun x : ℝ => x ^ θ := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with x hx
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), one_mul]
    have i1 := Nat.floor_le (by linarith : (0 : ℝ) ≤ x)
    have i2 := Nat.lt_floor_add_one x
    have i3 := Real.one_le_rpow hx hθ
    rw [abs_le]; constructor <;> linarith
  refine ((h1.trans h2).add h3).congr' (Eventually.of_forall fun x => ?_) EventuallyEq.rfl
  simp only [Function.comp]
  rw [← Chebyshev.theta_eq_theta_coe_floor]; ring

/-- **`∑_{p ≤ N} log p/p = log N + E + O(N^{−1/2+ε})` for every `ε > 0` implies RH.** -/
theorem riemannHypothesis_of_sum_log_prime_div
    (h : ∀ ε : ℝ, 0 < ε → (fun N : ℕ => ∑ p ∈ Finset.Icc 1 N with p.Prime, Real.log p / p -
      Real.log N - E) =O[atTop] fun N : ℕ => (N : ℝ) ^ (-(1 : ℝ) / 2 + ε)) :
    RiemannHypothesis := by
  set K := E - Real.eulerMascheroniConstant with hK
  set c : ℕ → ℝ := shift b K with hc
  have hc0 : c 0 = 0 := by simp [hc, shift, b_zero]
  have hcS : ∀ N, 1 ≤ N → ∑ n ∈ Finset.Icc 1 N, c n / n = S b 1 N - K := by
    intro N hN
    rw [← S_shift b K hN, ← LiouvilleSeries.S_eq_icc c hc0]
    simp [Real.rpow_one]
  have hcO : ∀ ε : ℝ, 0 < ε → (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, c n / n) =O[atTop]
      fun N : ℕ => (N : ℝ) ^ (-(1 : ℝ) / 2 + ε) := by
    intro ε hε
    refine ((h ε hε).sub (harmonic_isBigO hε)).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [hcS N hN, sum_eq, hK]; ring
  have hAc := (LiouvilleSeries.bound_iff_series_converges c hc0).2
    fun σ hσ => converges_of_isBigO c hc0 hcO hσ
  have hθN : ∀ ε : ℝ, 0 < ε → (fun N : ℕ => Chebyshev.theta N - N) =O[atTop]
      fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
    intro ε hε
    have hconst : (fun _ : ℕ => K) =O[atTop] fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
      refine IsBigO.of_bound |K| ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
      have i1 := Real.one_le_rpow hN1 (show 0 ≤ (1 : ℝ) / 2 + ε by linarith)
      have i2 := mul_le_mul_of_nonneg_left i1 (abs_nonneg K)
      have i3 := le_abs_self K
      linarith
    refine ((hAc ε hε).add hconst).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [LiouvilleSeries.A_eq_icc c hc0, hc, A_shift b K hN, A_b]; ring
  exact PiCriterion.riemannHypothesis_iff_theta_bound.2 fun ε hε =>
    theta_real (by linarith) (hθN ε hε)

/-- **RH ⇔ `∑_{p ≤ N} log p/p = log N + E + O(N^{−1/2+ε})` for every `ε > 0`**, with
`E = −γ − ∑_{n ≥ 1} (Λ(n) − w(n))/n`. -/
theorem riemannHypothesis_iff_sum_log_prime_div :
    RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε →
      (fun N : ℕ => ∑ p ∈ Finset.Icc 1 N with p.Prime, Real.log p / p - Real.log N - E) =O[atTop]
        fun N : ℕ => (N : ℝ) ^ (-(1 : ℝ) / 2 + ε) :=
  ⟨fun hRH _ hε => sum_log_prime_div_of_riemannHypothesis hRH hε,
    riemannHypothesis_of_sum_log_prime_div⟩

end LeanClassics.MertensFirstRH
