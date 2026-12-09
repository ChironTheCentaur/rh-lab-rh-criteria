/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/MoebiusDivN.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
RH holds iff m(N) = ∑_{n ≤ N} μ(n)/n = O(N^{−1/2+ε}) for every ε > 0.

* (⇒) Under RH, |M(n)| ≤ C n^θ with θ = 1/2 + e, e = min ε (1/4) (`MoebiusLSeries.mertens_eventually`).
  Abel summation gives m(N') − m(N) = M(N')/N' − M(N)/N + ∑_{N ≤ n < N'} M(n)/(n(n+1)), and
  n^θ/(n(n+1)) ≤ (2/a)(n^{−a} − (n+1)^{−a}) with a = 1 − θ, so the sum telescopes to at most
  (2C/a) N^{−a}. Letting N' → ∞ with von Mangoldt's m(N') → 0 (`MoebiusSum`) and M(N')/N' → 0
  gives |m(N)| ≤ (C + 2C/a) N^{−1/2+e}.
* (⇐) For σ > 1/2, Abel summation against b(k) = k^{1−σ} gives
  ∑_{n ≤ N} μ(n)/n^σ = m(N) N^{1−σ} − ∑_{n<N} m(n)((n+1)^{1−σ} − n^{1−σ}); with ε = (σ − 1/2)/2 the
  terms are O(n^{−1−ε}), so the series converges, and Littlewood's criterion (`MoebiusSeries`)
  gives RH.
-/
import LeanClassics.MoebiusLSeries
import LeanClassics.MoebiusSum

open Filter Topology Asymptotics
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace LeanClassics.MoebiusDivN

open MoebiusSeries

/-- m(N) = ∑_{1 ≤ n ≤ N} μ(n)/n. -/
def m (N : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) / n

lemma m_eq (N : ℕ) : m N = S 1 N := by
  rw [m, ← S_eq_icc]; simp [Real.rpow_one]

/-- a (x+1)^{−a−1} ≤ x^{−a} − (x+1)^{−a}. -/
lemma rpow_neg_sub_ge {x a : ℝ} (hx : 0 < x) (ha : 0 ≤ a) :
    a * (x + 1) ^ (-a - 1) ≤ x ^ (-a) - (x + 1) ^ (-a) := by
  have hx1 : 0 < x + 1 := by linarith
  set L := Real.log (x + 1) - Real.log x with hL
  have hlog : 1 / (x + 1) ≤ L := by
    rw [hL, ← Real.log_div hx1.ne' hx.ne']
    have := Real.one_sub_inv_le_log_of_pos (show 0 < (x + 1) / x by positivity)
    have h' : 1 - ((x + 1) / x)⁻¹ = 1 / (x + 1) := by field_simp; ring
    linarith
  have h1 : x ^ (-a) = (x + 1) ^ (-a) * Real.exp (a * L) := by
    rw [Real.rpow_def_of_pos hx1, Real.rpow_def_of_pos hx, ← Real.exp_add]
    congr 1; rw [hL]; ring
  have h2 : (x + 1) ^ (-a - 1) = (x + 1) ^ (-a) * (1 / (x + 1)) := by
    rw [Real.rpow_sub hx1, Real.rpow_one]; ring
  rw [h1, h2]
  have hexp := Real.add_one_le_exp (a * L)
  have hxs : 0 ≤ (x + 1) ^ (-a) := by positivity
  have h3 : (x + 1) ^ (-a) * (a * (1 / (x + 1))) ≤ (x + 1) ^ (-a) * (Real.exp (a * L) - 1) :=
    mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_left hlog ha]) hxs
  nlinarith [h3]

/-- x^θ (x^{−1} − (x+1)^{−1}) ≤ (2/(1−θ)) (x^{−(1−θ)} − (x+1)^{−(1−θ)}) for x ≥ 1, 0 ≤ θ < 1. -/
lemma term_le {x θ : ℝ} (hx : 1 ≤ x) (hθ0 : 0 ≤ θ) (hθ : θ < 1) :
    x ^ θ * (x ^ (-1 : ℝ) - (x + 1) ^ (-1 : ℝ)) ≤
      2 / (1 - θ) * (x ^ (-(1 - θ)) - (x + 1) ^ (-(1 - θ))) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x + 1 := by linarith
  have ha : 0 < 1 - θ := by linarith
  have hge := rpow_neg_sub_ge hx0 ha.le
  have he : (x + 1) ^ (-(1 - θ) - 1) = (x + 1) ^ θ * (1 / (x + 1) ^ 2) := by
    rw [show -(1 - θ) - 1 = θ + -(2 : ℝ) by ring, Real.rpow_add hx1, Real.rpow_neg hx1.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  have hid : x ^ (-1 : ℝ) - (x + 1) ^ (-1 : ℝ) = 1 / (x * (x + 1)) := by
    rw [Real.rpow_neg_one, Real.rpow_neg_one]; field_simp; ring
  have hd : x ^ (-1 : ℝ) - (x + 1) ^ (-1 : ℝ) ≤ 2 * (1 / (x + 1) ^ 2) := by
    rw [hid, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hdnn : 0 ≤ x ^ (-1 : ℝ) - (x + 1) ^ (-1 : ℝ) := by rw [hid]; positivity
  calc x ^ θ * (x ^ (-1 : ℝ) - (x + 1) ^ (-1 : ℝ))
      ≤ (x + 1) ^ θ * (2 * (1 / (x + 1) ^ 2)) :=
        mul_le_mul (Real.rpow_le_rpow hx0.le (by linarith) hθ0) hd hdnn (by positivity)
    _ = 2 * (x + 1) ^ (-(1 - θ) - 1) := by rw [he]; ring
    _ ≤ 2 / (1 - θ) * (x ^ (-(1 - θ)) - (x + 1) ^ (-(1 - θ))) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ ha]
        nlinarith [hge]

lemma sum_Ico_telescope (f : ℕ → ℝ) {N N' : ℕ} (h : N ≤ N') :
    ∑ n ∈ Finset.Ico N N', (f n - f (n + 1)) = f N - f N' := by
  induction N', h using Nat.le_induction with
  | base => simp
  | succ N' hN ih =>
    rw [Finset.sum_Ico_succ_top hN, ih]; ring

/-- Under RH, `∑_{n ≤ N} μ(n)/n = O(N^{−1/2+ε})`. -/
theorem sum_moebius_div_isBigO_of_riemannHypothesis (hRH : RiemannHypothesis) {ε : ℝ}
    (hε : 0 < ε) : m =O[atTop] fun N : ℕ => (N : ℝ) ^ (-(1 : ℝ) / 2 + ε) := by
  set e := min ε (1 / 4) with he
  have he0 : 0 < e := lt_min hε (by norm_num)
  have he1 : e ≤ 1 / 4 := min_le_right _ _
  have heε : e ≤ ε := min_le_left _ _
  set θ : ℝ := 1 / 2 + e with hθ
  set a : ℝ := 1 - θ with ha
  have ha0 : 0 < a := by rw [ha, hθ]; linarith
  have hθ0 : 0 ≤ θ := by rw [hθ]; linarith
  have hθ1 : θ < 1 := by rw [hθ]; linarith
  obtain ⟨C, hC⟩ := MoebiusLSeries.mertens_eventually hRH (show 1 / 2 < θ by rw [hθ]; linarith)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hC
  set C' := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  set N₁ := max N₀ 1 with hN₁
  have hMb : ∀ n, N₁ ≤ n → |M n| ≤ C' * (n : ℝ) ^ θ := fun n hn =>
    (hN₀ n (le_trans (le_max_left _ _) hn)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hpos : ∀ n, N₁ ≤ n → (0 : ℝ) < n := fun n hn => by
    have : 1 ≤ n := le_trans (le_max_right _ _) hn
    exact_mod_cast this
  -- the boundary term
  have hbd : ∀ n, N₁ ≤ n → |M n * (n : ℝ) ^ (-(1 : ℝ))| ≤ C' * (n : ℝ) ^ (-a) := by
    intro n hn
    have hn0 := hpos n hn
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (-(1 : ℝ)))]
    calc |M n| * (n : ℝ) ^ (-(1 : ℝ)) ≤ C' * (n : ℝ) ^ θ * (n : ℝ) ^ (-(1 : ℝ)) :=
          mul_le_mul_of_nonneg_right (hMb n hn) (by positivity)
      _ = C' * (n : ℝ) ^ (-a) := by
          rw [mul_assoc, ← Real.rpow_add hn0]; congr 2; rw [ha]; ring
  -- the summed terms
  set t : ℕ → ℝ := fun n => M n * ((n : ℝ) ^ (-(1 : ℝ)) - ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ))) with ht
  have htb : ∀ n, N₁ ≤ n →
      |t n| ≤ 2 * C' / a * ((n : ℝ) ^ (-a) - ((n + 1 : ℕ) : ℝ) ^ (-a)) := by
    intro n hn
    have hn0 := hpos n hn
    have hn1 : (1 : ℝ) ≤ n := by
      have : 1 ≤ n := le_trans (le_max_right _ _) hn
      exact_mod_cast this
    have hc : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    have hdnn : 0 ≤ (n : ℝ) ^ (-(1 : ℝ)) - ((n : ℝ) + 1) ^ (-(1 : ℝ)) :=
      sub_nonneg.2 (Real.rpow_le_rpow_of_nonpos hn0 (by linarith) (by norm_num))
    have hk := term_le hn1 hθ0 hθ1
    rw [← ha] at hk
    simp only [ht, hc]
    rw [abs_mul, abs_of_nonneg hdnn]
    calc |M n| * ((n : ℝ) ^ (-(1 : ℝ)) - ((n : ℝ) + 1) ^ (-(1 : ℝ)))
        ≤ C' * (n : ℝ) ^ θ * ((n : ℝ) ^ (-(1 : ℝ)) - ((n : ℝ) + 1) ^ (-(1 : ℝ))) :=
          mul_le_mul_of_nonneg_right (hMb n hn) hdnn
      _ = C' * ((n : ℝ) ^ θ * ((n : ℝ) ^ (-(1 : ℝ)) - ((n : ℝ) + 1) ^ (-(1 : ℝ)))) := by ring
      _ ≤ C' * (2 / a * ((n : ℝ) ^ (-a) - ((n : ℝ) + 1) ^ (-a))) :=
          mul_le_mul_of_nonneg_left hk hC'0
      _ = 2 * C' / a * ((n : ℝ) ^ (-a) - ((n : ℝ) + 1) ^ (-a)) := by ring
  have htail : ∀ N N', N₁ ≤ N → N ≤ N' →
      |∑ n ∈ Finset.Ico N N', t n| ≤ 2 * C' / a * (N : ℝ) ^ (-a) := by
    intro N N' hN hNN'
    have h1 := Finset.abs_sum_le_sum_abs t (Finset.Ico N N')
    have h2 : ∑ n ∈ Finset.Ico N N', |t n| ≤
        ∑ n ∈ Finset.Ico N N', 2 * C' / a * ((n : ℝ) ^ (-a) - ((n + 1 : ℕ) : ℝ) ^ (-a)) :=
      Finset.sum_le_sum fun n hn => htb n (le_trans hN (Finset.mem_Ico.1 hn).1)
    rw [← Finset.mul_sum,
      sum_Ico_telescope (fun n : ℕ => (n : ℝ) ^ (-a)) hNN'] at h2
    have h3 : 0 ≤ (N' : ℝ) ^ (-a) := by positivity
    have h4 : 0 ≤ 2 * C' / a := by positivity
    nlinarith
  -- m → 0 and the boundary term → 0
  have hS : Tendsto (S 1) atTop (𝓝 0) := by
    have := MoebiusSum.tendsto_sum_moebius_div
    refine this.congr fun N => ?_
    rw [← m_eq]; rfl
  have hB : Tendsto (fun N : ℕ => |M N * (N : ℝ) ^ (-(1 : ℝ))|) atTop (𝓝 0) := by
    have hg : Tendsto (fun n : ℕ => C' * (n : ℝ) ^ (-a)) atTop (𝓝 0) := by
      have := ((tendsto_rpow_neg_atTop ha0).comp tendsto_natCast_atTop_atTop).const_mul C'
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hg
    filter_upwards [eventually_ge_atTop N₁] with n hn
    exact hbd n hn
  -- the bound at each N ≥ N₁
  have hmain : ∀ N, N₁ ≤ N → |S 1 N| ≤ (C' + 2 * C' / a) * (N : ℝ) ^ (-a) := by
    intro N hN
    have hlim : Tendsto (fun N' : ℕ => |S 1 N'| + |M N' * (N' : ℝ) ^ (-(1 : ℝ))| +
        (C' * (N : ℝ) ^ (-a) + 2 * C' / a * (N : ℝ) ^ (-a))) atTop
        (𝓝 (0 + 0 + (C' * (N : ℝ) ^ (-a) + 2 * C' / a * (N : ℝ) ^ (-a)))) := by
      refine ((?_ : Tendsto _ _ (𝓝 (0 : ℝ))).add hB).add tendsto_const_nhds
      simpa using hS.abs
    have key : ∀ᶠ N' : ℕ in atTop, |S 1 N| ≤ |S 1 N'| + |M N' * (N' : ℝ) ^ (-(1 : ℝ))| +
        (C' * (N : ℝ) ^ (-a) + 2 * C' / a * (N : ℝ) ^ (-a)) := by
      filter_upwards [eventually_ge_atTop N] with N' hN'
      have hid : S 1 N = S 1 N' - M N' * (N' : ℝ) ^ (-(1 : ℝ)) + M N * (N : ℝ) ^ (-(1 : ℝ)) -
          ∑ n ∈ Finset.Ico N N', t n := by
        have e1 := S_eq 1 N
        have e2 := S_eq 1 N'
        have e3 := Finset.sum_range_add_sum_Ico t hN'
        simp only [ht] at e3
        linarith
      rw [hid]
      have i1 := abs_sub (S 1 N' - M N' * (N' : ℝ) ^ (-(1 : ℝ)) + M N * (N : ℝ) ^ (-(1 : ℝ)))
        (∑ n ∈ Finset.Ico N N', t n)
      have i2 := abs_add_le (S 1 N' - M N' * (N' : ℝ) ^ (-(1 : ℝ))) (M N * (N : ℝ) ^ (-(1 : ℝ)))
      have i3 := abs_sub (S 1 N') (M N' * (N' : ℝ) ^ (-(1 : ℝ)))
      have i4 := hbd N hN
      have i5 := htail N N' hN hN'
      linarith
    have := ge_of_tendsto hlim key
    linarith
  refine IsBigO.of_bound (C' + 2 * C' / a) ?_
  filter_upwards [eventually_ge_atTop N₁] with N hN
  have hN1 : (1 : ℝ) ≤ N := by
    have : 1 ≤ N := le_trans (le_max_right _ _) hN
    exact_mod_cast this
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), m_eq]
  refine (hmain N hN).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact Real.rpow_le_rpow_of_exponent_le hN1 (by rw [ha, hθ]; linarith)

/-- Abel summation: ∑_{k ≤ N} a_k b_k = A(N) b(N) − ∑_{n<N} A(n)(b(n+1) − b(n)). -/
lemma abel (a b : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), a k * b k =
      (∑ k ∈ Finset.range (N + 1), a k) * b N -
        ∑ n ∈ Finset.range N, (∑ k ∈ Finset.range (n + 1), a k) * (b (n + 1) - b n) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : ∑ k ∈ Finset.range (N + 1 + 1), a k * b k =
        ∑ k ∈ Finset.range (N + 1), a k * b k + a (N + 1) * b (N + 1) := Finset.sum_range_succ _ _
    have h2 : ∑ k ∈ Finset.range (N + 1 + 1), a k =
        ∑ k ∈ Finset.range (N + 1), a k + a (N + 1) := Finset.sum_range_succ _ _
    have h3 : ∑ n ∈ Finset.range (N + 1), (∑ k ∈ Finset.range (n + 1), a k) * (b (n + 1) - b n) =
        ∑ n ∈ Finset.range N, (∑ k ∈ Finset.range (n + 1), a k) * (b (n + 1) - b n) +
          (∑ k ∈ Finset.range (N + 1), a k) * (b (N + 1) - b N) := Finset.sum_range_succ _ _
    rw [h1, h2, h3]
    linear_combination ih

/-- |(x+1)^p − x^p| ≤ |p| x^{p−1} for x ≥ 1 and p ≤ 1. -/
lemma abs_rpow_succ_sub_le {x p : ℝ} (hx : 1 ≤ x) (hp : p ≤ 1) :
    |(x + 1) ^ p - x ^ p| ≤ |p| * x ^ (p - 1) := by
  have hx0 : 0 < x := by linarith
  rcases le_total 0 p with hp0 | hp0
  · have hmono : x ^ p ≤ (x + 1) ^ p := Real.rpow_le_rpow hx0.le (by linarith) hp0
    rw [abs_of_nonneg (sub_nonneg.2 hmono), abs_of_nonneg hp0]
    have hx' : 0 < 1 / x := by positivity
    have hs : (-1 : ℝ) ≤ 1 / x := by linarith
    have hb := rpow_one_add_le_one_add_mul_self hs hp0 hp
    have h1 : (x + 1) ^ p = x ^ p * (1 + 1 / x) ^ p := by
      rw [← Real.mul_rpow hx0.le (by positivity)]; congr 1; field_simp
    have h2 : x ^ (p - 1) = x ^ p * (1 / x) := by rw [Real.rpow_sub_one hx0.ne']; ring
    rw [h1, h2]
    have := mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hx0.le p)
    nlinarith
  · have hmono : (x + 1) ^ p ≤ x ^ p := Real.rpow_le_rpow_of_nonpos hx0 (by linarith) hp0
    rw [abs_of_nonpos (sub_nonpos.2 hmono), abs_of_nonpos hp0]
    have := rpow_neg_sub_le hx0 (show 0 ≤ -p by linarith)
    simp only [neg_neg] at this
    linarith

lemma converges_of_isBigO
    (h : ∀ ε : ℝ, 0 < ε → m =O[atTop] fun N : ℕ => (N : ℝ) ^ (-(1 : ℝ) / 2 + ε))
    {σ : ℝ} (hσ : 1 / 2 < σ) : ∃ L : ℝ,
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) / (n : ℝ) ^ σ) atTop (𝓝 L) := by
  set ε : ℝ := (σ - 1 / 2) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  obtain ⟨K, hK⟩ := (h ε hε0).bound
  have hm : ∀ᶠ n : ℕ in atTop, |m n| ≤ K * (n : ℝ) ^ (-(1 : ℝ) / 2 + ε) := by
    filter_upwards [hK] with n hn
    rwa [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hn
  set p : ℝ := 1 - σ with hp
  set b : ℕ → ℝ := fun k => (k : ℝ) ^ p with hb
  set g : ℕ → ℝ := fun n => m n * (b (n + 1) - b n) with hg
  have hA : ∀ n, ∑ k ∈ Finset.range (n + 1), (μ k : ℝ) / k = m n := fun n => by
    rw [m, icc_eq_range _ (by simp)]
  have hid : ∀ N, ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) / (n : ℝ) ^ σ =
      m N * b N - ∑ n ∈ Finset.range N, g n := by
    intro N
    rw [icc_eq_range _ (by simp)]
    have hterm : ∀ k ∈ Finset.range (N + 1),
        (μ k : ℝ) / (k : ℝ) ^ σ = (μ k : ℝ) / k * b k := by
      intro k _
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
        simp only [hb, hp]
        rw [Real.rpow_sub hk0, Real.rpow_one]
        have : (0 : ℝ) < (k : ℝ) ^ σ := by positivity
        field_simp
    rw [Finset.sum_congr rfl hterm, abel, hA]
    simp only [hg, hA]
  have hsum : Summable g := by
    refine Summable.of_norm_bounded_eventually
      (g := fun n : ℕ => K * |p| * (n : ℝ) ^ (-1 - ε)) ?_ ?_
    · exact (Real.summable_nat_rpow.2 (by linarith)).mul_left _
    · rw [Nat.cofinite_eq_atTop]
      filter_upwards [hm, eventually_ge_atTop 1] with n hn hn1
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
      have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      have hc : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      have hd := abs_rpow_succ_sub_le hn1' (show p ≤ 1 by rw [hp]; linarith)
      simp only [hg, hb, hc]
      rw [Real.norm_eq_abs, abs_mul]
      calc |m n| * |((n : ℝ) + 1) ^ p - (n : ℝ) ^ p|
          ≤ K * (n : ℝ) ^ (-(1 : ℝ) / 2 + ε) * (|p| * (n : ℝ) ^ (p - 1)) :=
            mul_le_mul hn hd (abs_nonneg _) ((abs_nonneg _).trans hn)
        _ = K * |p| * ((n : ℝ) ^ (-(1 : ℝ) / 2 + ε) * (n : ℝ) ^ (p - 1)) := by ring
        _ = K * |p| * (n : ℝ) ^ (-1 - ε) := by
            rw [← Real.rpow_add hn0]; congr 2; rw [hp, hε]; ring
  have hlim1 : Tendsto (fun N : ℕ => m N * b N) atTop (𝓝 0) := by
    have hg' : Tendsto (fun n : ℕ => K * (n : ℝ) ^ (-ε)) atTop (𝓝 0) := by
      have := ((tendsto_rpow_neg_atTop hε0).comp tendsto_natCast_atTop_atTop).const_mul K
      simpa using this
    refine squeeze_zero_norm' ?_ hg'
    filter_upwards [hm, eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    simp only [hb]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ p)]
    calc |m n| * (n : ℝ) ^ p ≤ K * (n : ℝ) ^ (-(1 : ℝ) / 2 + ε) * (n : ℝ) ^ p :=
          mul_le_mul_of_nonneg_right hn (by positivity)
      _ = K * (n : ℝ) ^ (-ε) := by
          rw [mul_assoc, ← Real.rpow_add hn0]; congr 2; rw [hp, hε]; ring
  exact ⟨0 - ∑' n, g n, (hlim1.sub hsum.hasSum.tendsto_sum_nat).congr fun N => (hid N).symm⟩

/-- **RH ⇔ ∑_{n ≤ N} μ(n)/n = O(N^{−1/2+ε})** for every ε > 0. -/
theorem riemannHypothesis_iff_sum_moebius_div_isBigO :
    RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε →
      (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) / n) =O[atTop]
        fun N : ℕ => (N : ℝ) ^ (-(1 : ℝ) / 2 + ε) := by
  refine ⟨fun hRH ε hε => sum_moebius_div_isBigO_of_riemannHypothesis hRH hε, fun h => ?_⟩
  exact MoebiusSeries.riemannHypothesis_iff_moebius_series_converges.2
    fun σ hσ => converges_of_isBigO h hσ

end LeanClassics.MoebiusDivN
