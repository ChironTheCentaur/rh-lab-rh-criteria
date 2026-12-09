/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/UnifyLiouvilleDiv.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
∑_{n ≤ N} λ(n)/n on every line Re s = b, for every real b:

* `tendsto_sum_liouville_div`: ∑_{n ≥ 1} λ(n)/n = 0 unconditionally, as the limit of the partial sums. With
  λ = q * μ (q = indicator of the squares, `LiouvilleRH.liouville_eq`), ℓ(N) = ∑_{d ≤ N} q(d)/d · m(N/d) with
  m(x) = ∑_{k ≤ x} μ(k)/k; m is bounded and tends to 0 (von Mangoldt, `MoebiusSum`) and ∑ q(d)/d = ∑ 1/k² < ∞, so
  Tannery's theorem gives ℓ(N) → 0. (The library had this only under RH, `LiouvilleDivN.tendsto_S_one`.)
* `zeroFreeRight_iff_sum_liouville_div_isBigO`: ζ has no zero with Re s > b iff ℓ(N) = O(N^{b−1+ε}) for every
  ε > 0. (⇒) for 1/2 ≤ b < 1: the telescoping argument of `MoebiusDivN` for a general sequence
  (`S_one_isBigO_of_bound`) from the Liouville bound on the line b (`UnifyArith`); for b ≥ 1, ℓ is bounded.
  (⇐) Abel summation (`converges_of_S_one_isBigO`) makes ∑ λ(n)/n^σ converge for σ > b
  (`UnifySeries.zeroFreeRight_iff_liouville_series_converges`); b < 0 by `UnifySeries.zeroFreeRight_of_mono`.
At b = 1/2 it is re-derived in `UnifyAll` and checked `rfl`-identical to `LiouvilleDivN`'s statement.
-/
import LeanClassics.UnifySeries
import LeanClassics.LiouvilleDivN

open Filter Topology Asymptotics Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace LeanClassics.UnifyLiouvilleDiv

open LeanClassics.SBMGen LeanClassics.Abscissa
open LiouvilleSeries (S A S_eq)
open MoebiusDivN (term_le sum_Ico_telescope abs_rpow_succ_sub_le abel)

/-! ### ∑ λ(n)/n = 0 -/

/-- n ↦ f(n)/n as a real arithmetic function. -/
def divN (f : ArithmeticFunction ℤ) : ArithmeticFunction ℝ := ⟨fun n => (f n : ℝ) / n, by simp⟩

lemma divN_apply (f : ArithmeticFunction ℤ) (n : ℕ) : divN f n = (f n : ℝ) / n := rfl

lemma divN_mul (f g : ArithmeticFunction ℤ) : divN (f * g) = divN f * divN g := by
  ext n
  simp only [divN_apply, mul_apply]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨hxn, hn⟩ := Nat.mem_divisorsAntidiagonal.1 hx
  have h1 : (x.1 : ℝ) ≠ 0 := by
    have : x.1 ≠ 0 := fun h => hn (by rw [← hxn, h, zero_mul])
    exact_mod_cast this
  have h2 : (x.2 : ℝ) ≠ 0 := by
    have : x.2 ≠ 0 := fun h => hn (by rw [← hxn, h, mul_zero])
    exact_mod_cast this
  rw [← hxn]
  push_cast
  field_simp

/-- m(N) = ∑_{k ≤ N} μ(k)/k. -/
abbrev mm (N : ℕ) : ℝ := ∑ k ∈ Ioc 0 N, (μ k : ℝ) / k

lemma ell_eq (N : ℕ) : ∑ n ∈ Icc 1 N, (liouville n : ℝ) / n =
    ∑ d ∈ Ioc 0 N, (LiouvilleRH.q d : ℝ) / d * mm (N / d) := by
  rw [LiouvilleRH.icc_eq]
  have h := sum_Ioc_mul_eq_sum_sum (divN LiouvilleRH.q) (divN (μ : ArithmeticFunction ℤ)) N
  rw [← divN_mul, ← LiouvilleRH.liouville_eq] at h
  simpa only [divN_apply] using h

/-- **∑_{n ≥ 1} λ(n)/n = 0**, unconditionally, as the limit of the partial sums. -/
theorem tendsto_sum_liouville_div :
    Tendsto (fun N : ℕ => ∑ n ∈ Icc 1 N, (liouville n : ℝ) / n) atTop (𝓝 0) := by
  have hm : Tendsto mm atTop (𝓝 0) := by
    refine MoebiusSum.tendsto_sum_moebius_div.congr fun N => ?_
    rw [LiouvilleRH.icc_eq]
  obtain ⟨B, hB'⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _ hm)
  have hB : ∀ n, |mm n| ≤ B := fun n => by simpa [Real.norm_eq_abs] using hB' _ (Set.mem_range_self n)
  set f : ℕ → ℕ → ℝ := fun N d =>
    if d ≤ N then (LiouvilleRH.q d : ℝ) / d * mm (N / d) else 0 with hf
  have hsum : ∀ N, ∑ n ∈ Icc 1 N, (liouville n : ℝ) / n = ∑' d, f N d := by
    intro N
    rw [ell_eq, tsum_eq_sum (s := range (N + 1)) (fun d hd => by
      simp only [Finset.mem_range, not_lt] at hd
      simp only [hf]; rw [if_neg (by omega)])]
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    simp only [hf, Nat.cast_zero, div_zero, zero_mul, ite_self, zero_add]
    rw [show Ico (0 + 1) (N + 1) = Ioc 0 N by ext; simp; omega]
    exact Finset.sum_congr rfl fun d hd => by rw [if_pos (Finset.mem_Ioc.1 hd).2]
  have hQ := LiouvilleRH.q_support
  have hsq := LiouvilleRH.summable_square_support hQ (θ := 1) (by norm_num)
  have hlim : Tendsto (fun N => ∑' d, f N d) atTop (𝓝 (∑' _d : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun d => B * (|(LiouvilleRH.q d : ℝ)| *
      (d : ℝ) ^ (-(1 : ℝ)))) (hsq.mul_left B) (fun d => ?_) (Eventually.of_forall fun N d => ?_)
    · rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp [hf]
      have hdiv : Tendsto (fun N : ℕ => N / d) atTop atTop :=
        tendsto_atTop_atTop.2 fun K => ⟨K * d, fun N hN => (Nat.le_div_iff_mul_le hd).2 hN⟩
      have h := (hm.comp hdiv).const_mul ((LiouvilleRH.q d : ℝ) / d)
      rw [mul_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop d] with N hN
      simp only [hf, Function.comp, if_pos hN]
    · simp only [hf]
      split_ifs
      · rcases Nat.eq_zero_or_pos d with rfl | hd
        · simp
        have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
        have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
        rw [Real.norm_eq_abs, abs_mul, abs_div, Nat.abs_cast, Real.rpow_neg_one]
        calc |(LiouvilleRH.q d : ℝ)| / d * |mm (N / d)| ≤ |(LiouvilleRH.q d : ℝ)| / d * B :=
              mul_le_mul_of_nonneg_left (hB _) (by positivity)
          _ = B * (|(LiouvilleRH.q d : ℝ)| * (d : ℝ)⁻¹) := by ring
      · rw [norm_zero]
        have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
        positivity
  rw [tsum_zero] at hlim
  exact hlim.congr fun N => (hsum N).symm

/-! ### Abel summation for a general sequence (a(0) = 0) -/

section General

variable (a : ℕ → ℝ) (h0 : a 0 = 0)

/-- If |A(n)| ≤ C n^θ eventually (0 ≤ θ < 1) and ∑ a(n)/n → 0, then ∑_{n ≤ N} a(n)/n = O(N^{θ−1})
(`UnifySeries.m_isBigO_of_mertens` for a general sequence). -/
theorem S_one_isBigO_of_bound {θ C : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hC : ∀ᶠ n : ℕ in atTop, |A a n| ≤ C * (n : ℝ) ^ θ) (hS : Tendsto (S a 1) atTop (𝓝 0)) :
    S a 1 =O[atTop] fun N : ℕ => (N : ℝ) ^ (θ - 1) := by
  set e : ℝ := 1 - θ with he
  have he0 : 0 < e := by rw [he]; linarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hC
  set C' := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  set N₁ := max N₀ 1 with hN₁
  have hMb : ∀ n, N₁ ≤ n → |A a n| ≤ C' * (n : ℝ) ^ θ := fun n hn =>
    (hN₀ n (le_trans (le_max_left _ _) hn)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hpos : ∀ n, N₁ ≤ n → (0 : ℝ) < n := fun n hn => by
    have : 1 ≤ n := le_trans (le_max_right _ _) hn
    exact_mod_cast this
  have hbd : ∀ n, N₁ ≤ n → |A a n * (n : ℝ) ^ (-(1 : ℝ))| ≤ C' * (n : ℝ) ^ (-e) := by
    intro n hn
    have hn0 := hpos n hn
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (-(1 : ℝ)))]
    calc |A a n| * (n : ℝ) ^ (-(1 : ℝ)) ≤ C' * (n : ℝ) ^ θ * (n : ℝ) ^ (-(1 : ℝ)) :=
          mul_le_mul_of_nonneg_right (hMb n hn) (by positivity)
      _ = C' * (n : ℝ) ^ (-e) := by
          rw [mul_assoc, ← Real.rpow_add hn0]; congr 2; rw [he]; ring
  set t : ℕ → ℝ := fun n => A a n * ((n : ℝ) ^ (-(1 : ℝ)) - ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ))) with ht
  have htb : ∀ n, N₁ ≤ n →
      |t n| ≤ 2 * C' / e * ((n : ℝ) ^ (-e) - ((n + 1 : ℕ) : ℝ) ^ (-e)) := by
    intro n hn
    have hn0 := hpos n hn
    have hn1 : (1 : ℝ) ≤ n := by
      have : 1 ≤ n := le_trans (le_max_right _ _) hn
      exact_mod_cast this
    have hc : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    have hdnn : 0 ≤ (n : ℝ) ^ (-(1 : ℝ)) - ((n : ℝ) + 1) ^ (-(1 : ℝ)) :=
      sub_nonneg.2 (Real.rpow_le_rpow_of_nonpos hn0 (by linarith) (by norm_num))
    have hk := term_le hn1 hθ0 hθ1
    rw [← he] at hk
    simp only [ht, hc]
    rw [abs_mul, abs_of_nonneg hdnn]
    calc |A a n| * ((n : ℝ) ^ (-(1 : ℝ)) - ((n : ℝ) + 1) ^ (-(1 : ℝ)))
        ≤ C' * (n : ℝ) ^ θ * ((n : ℝ) ^ (-(1 : ℝ)) - ((n : ℝ) + 1) ^ (-(1 : ℝ))) :=
          mul_le_mul_of_nonneg_right (hMb n hn) hdnn
      _ = C' * ((n : ℝ) ^ θ * ((n : ℝ) ^ (-(1 : ℝ)) - ((n : ℝ) + 1) ^ (-(1 : ℝ)))) := by ring
      _ ≤ C' * (2 / e * ((n : ℝ) ^ (-e) - ((n : ℝ) + 1) ^ (-e))) :=
          mul_le_mul_of_nonneg_left hk hC'0
      _ = 2 * C' / e * ((n : ℝ) ^ (-e) - ((n : ℝ) + 1) ^ (-e)) := by ring
  have htail : ∀ N N', N₁ ≤ N → N ≤ N' →
      |∑ n ∈ Finset.Ico N N', t n| ≤ 2 * C' / e * (N : ℝ) ^ (-e) := by
    intro N N' hN hNN'
    have h1 := Finset.abs_sum_le_sum_abs t (Finset.Ico N N')
    have h2 : ∑ n ∈ Finset.Ico N N', |t n| ≤
        ∑ n ∈ Finset.Ico N N', 2 * C' / e * ((n : ℝ) ^ (-e) - ((n + 1 : ℕ) : ℝ) ^ (-e)) :=
      Finset.sum_le_sum fun n hn => htb n (le_trans hN (Finset.mem_Ico.1 hn).1)
    rw [← Finset.mul_sum,
      sum_Ico_telescope (fun n : ℕ => (n : ℝ) ^ (-e)) hNN'] at h2
    have h3 : 0 ≤ (N' : ℝ) ^ (-e) := by positivity
    have h4 : 0 ≤ 2 * C' / e := by positivity
    nlinarith
  have hB : Tendsto (fun N : ℕ => |A a N * (N : ℝ) ^ (-(1 : ℝ))|) atTop (𝓝 0) := by
    have hg : Tendsto (fun n : ℕ => C' * (n : ℝ) ^ (-e)) atTop (𝓝 0) := by
      have := ((tendsto_rpow_neg_atTop he0).comp tendsto_natCast_atTop_atTop).const_mul C'
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hg
    filter_upwards [eventually_ge_atTop N₁] with n hn
    exact hbd n hn
  have hmain : ∀ N, N₁ ≤ N → |S a 1 N| ≤ (C' + 2 * C' / e) * (N : ℝ) ^ (-e) := by
    intro N hN
    have hlim : Tendsto (fun N' : ℕ => |S a 1 N'| + |A a N' * (N' : ℝ) ^ (-(1 : ℝ))| +
        (C' * (N : ℝ) ^ (-e) + 2 * C' / e * (N : ℝ) ^ (-e))) atTop
        (𝓝 (0 + 0 + (C' * (N : ℝ) ^ (-e) + 2 * C' / e * (N : ℝ) ^ (-e)))) := by
      refine ((?_ : Tendsto _ _ (𝓝 (0 : ℝ))).add hB).add tendsto_const_nhds
      simpa using hS.abs
    have key : ∀ᶠ N' : ℕ in atTop, |S a 1 N| ≤ |S a 1 N'| + |A a N' * (N' : ℝ) ^ (-(1 : ℝ))| +
        (C' * (N : ℝ) ^ (-e) + 2 * C' / e * (N : ℝ) ^ (-e)) := by
      filter_upwards [eventually_ge_atTop N] with N' hN'
      have hid : S a 1 N = S a 1 N' - A a N' * (N' : ℝ) ^ (-(1 : ℝ)) + A a N * (N : ℝ) ^ (-(1 : ℝ)) -
          ∑ n ∈ Finset.Ico N N', t n := by
        have e1 := S_eq a 1 N
        have e2 := S_eq a 1 N'
        have e3 := Finset.sum_range_add_sum_Ico t hN'
        simp only [ht] at e3
        linarith
      rw [hid]
      have i1 := abs_sub (S a 1 N' - A a N' * (N' : ℝ) ^ (-(1 : ℝ)) + A a N * (N : ℝ) ^ (-(1 : ℝ)))
        (∑ n ∈ Finset.Ico N N', t n)
      have i2 := abs_add_le (S a 1 N' - A a N' * (N' : ℝ) ^ (-(1 : ℝ))) (A a N * (N : ℝ) ^ (-(1 : ℝ)))
      have i3 := abs_sub (S a 1 N') (A a N' * (N' : ℝ) ^ (-(1 : ℝ)))
      have i4 := hbd N hN
      have i5 := htail N N' hN hN'
      linarith
    have := ge_of_tendsto hlim key
    linarith
  refine IsBigO.of_bound (C' + 2 * C' / e) ?_
  filter_upwards [eventually_ge_atTop N₁] with N hN
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), show θ - 1 = -e by rw [he]; ring]
  exact hmain N hN

include h0 in
/-- If ∑_{n ≤ N} a(n)/n = O(N^{b−1+ε}) for every ε > 0, with b ≥ 0, then ∑ a(n)/n^σ converges for every σ > b. -/
theorem converges_of_S_one_isBigO {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ ε : ℝ, 0 < ε → S a 1 =O[atTop] fun N : ℕ => (N : ℝ) ^ (b - 1 + ε))
    {σ : ℝ} (hσ : b < σ) : ∃ L : ℝ, Tendsto (S a σ) atTop (𝓝 L) := by
  set ε : ℝ := (σ - b) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  obtain ⟨K, hK⟩ := (h ε hε0).bound
  have hm : ∀ᶠ n : ℕ in atTop, |S a 1 n| ≤ K * (n : ℝ) ^ (b - 1 + ε) := by
    filter_upwards [hK] with n hn
    rwa [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hn
  set p : ℝ := 1 - σ with hp
  set w : ℕ → ℝ := fun k => (k : ℝ) ^ p with hw
  set g : ℕ → ℝ := fun n => S a 1 n * (w (n + 1) - w n) with hg
  set c : ℕ → ℝ := fun k => a k * (k : ℝ) ^ (-(1 : ℝ)) with hc
  have hA : ∀ n, ∑ k ∈ Finset.range (n + 1), c k = S a 1 n := fun n => rfl
  have hid : ∀ N, S a σ N = S a 1 N * w N - ∑ n ∈ Finset.range N, g n := by
    intro N
    have hterm : ∀ k ∈ Finset.range (N + 1), a k * (k : ℝ) ^ (-σ) = c k * w k := by
      intro k _
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [hc, h0]
      · have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
        simp only [hc, hw, hp]
        rw [mul_assoc, ← Real.rpow_add hk0]
        congr 2; ring
    rw [show S a σ N = ∑ k ∈ Finset.range (N + 1), a k * (k : ℝ) ^ (-σ) from rfl,
      Finset.sum_congr rfl hterm, abel, hA]
    simp only [hg, hA]
  have hsum : Summable g := by
    refine Summable.of_norm_bounded_eventually
      (g := fun n : ℕ => K * |p| * (n : ℝ) ^ (-1 - ε)) ?_ ?_
    · exact (Real.summable_nat_rpow.2 (by linarith)).mul_left _
    · rw [Nat.cofinite_eq_atTop]
      filter_upwards [hm, eventually_ge_atTop 1] with n hn hn1
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
      have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      have hc' : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      have hd := abs_rpow_succ_sub_le hn1' (show p ≤ 1 by rw [hp]; linarith)
      simp only [hg, hw, hc']
      rw [Real.norm_eq_abs, abs_mul]
      calc |S a 1 n| * |((n : ℝ) + 1) ^ p - (n : ℝ) ^ p|
          ≤ K * (n : ℝ) ^ (b - 1 + ε) * (|p| * (n : ℝ) ^ (p - 1)) :=
            mul_le_mul hn hd (abs_nonneg _) ((abs_nonneg _).trans hn)
        _ = K * |p| * ((n : ℝ) ^ (b - 1 + ε) * (n : ℝ) ^ (p - 1)) := by ring
        _ = K * |p| * (n : ℝ) ^ (-1 - ε) := by
            rw [← Real.rpow_add hn0]; congr 2; rw [hp, hε]; ring
  have hlim1 : Tendsto (fun N : ℕ => S a 1 N * w N) atTop (𝓝 0) := by
    have hg' : Tendsto (fun n : ℕ => K * (n : ℝ) ^ (-ε)) atTop (𝓝 0) := by
      have := ((tendsto_rpow_neg_atTop hε0).comp tendsto_natCast_atTop_atTop).const_mul K
      simpa using this
    refine squeeze_zero_norm' ?_ hg'
    filter_upwards [hm, eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    simp only [hw]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ p)]
    calc |S a 1 n| * (n : ℝ) ^ p ≤ K * (n : ℝ) ^ (b - 1 + ε) * (n : ℝ) ^ p :=
          mul_le_mul_of_nonneg_right hn (by positivity)
      _ = K * (n : ℝ) ^ (-ε) := by
          rw [mul_assoc, ← Real.rpow_add hn0]; congr 2; rw [hp, hε]; ring
  exact ⟨0 - ∑' n, g n, (hlim1.sub hsum.hasSum.tendsto_sum_nat).congr fun N => (hid N).symm⟩

end General

/-! ### The criterion -/

local notation "lam" => fun n : ℕ => (liouville n : ℝ)

lemma S_one_eq (N : ℕ) : ∑ n ∈ Icc 1 N, (liouville n : ℝ) / n = S lam 1 N := by
  rw [← LiouvilleSeries.S_eq_icc (fun n : ℕ => (liouville n : ℝ)) (by simp)]
  simp [Real.rpow_one]

/-- **∑_{n ≤ N} λ(n)/n = O(N^{b−1+ε}) for every ε > 0 iff ζ has no zero with Re s > b**, for every real b. -/
theorem zeroFreeRight_iff_sum_liouville_div_isBigO (b : ℝ) :
    ZeroFreeRight b ↔ ∀ ε : ℝ, 0 < ε →
      (fun N : ℕ => ∑ n ∈ Icc 1 N, (liouville n : ℝ) / n) =O[atTop]
        fun N : ℕ => (N : ℝ) ^ (b - 1 + ε) := by
  simp_rw [S_one_eq]
  have hS : Tendsto (S lam 1) atTop (𝓝 0) :=
    tendsto_sum_liouville_div.congr fun N => S_one_eq N
  constructor
  · intro h ε hε
    have hb := half_le_of_zeroFreeRight h
    rcases lt_or_ge b 1 with hb1 | hb1
    · set e := min ε ((1 - b) / 2) with he
      have he0 : 0 < e := lt_min hε (by linarith)
      have heε : e ≤ ε := min_le_left _ _
      have he1 : e ≤ (1 - b) / 2 := min_le_right _ _
      obtain ⟨C, hC⟩ := ((UnifyArith.zeroFreeRight_iff_liouville_bound b).1 h e he0).bound
      have hM : ∀ᶠ n : ℕ in atTop, |A lam n| ≤ C * (n : ℝ) ^ (b + e) := by
        filter_upwards [hC] with n hn
        rwa [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity),
          LiouvilleSeries.A_eq_icc (fun n : ℕ => (liouville n : ℝ)) (by simp)] at hn
      refine (S_one_isBigO_of_bound lam (by linarith) (by linarith) hM hS).trans ?_
      refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    · refine hS.isBigO_one ℝ |>.trans ?_
      refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      rw [one_mul, norm_one, Real.norm_of_nonneg (by positivity)]
      exact Real.one_le_rpow hN1 (by linarith)
  · intro h
    refine UnifySeries.zeroFreeRight_of_mono (X := fun b => ∀ ε : ℝ, 0 < ε →
      S lam 1 =O[atTop] fun N : ℕ => (N : ℝ) ^ (b - 1 + ε)) (fun b b' hbb' h ε hε => ?_)
      (fun b' hb' _ h => (UnifySeries.zeroFreeRight_iff_liouville_series_converges b').2
        fun σ hσ => ?_) h
    · refine (h ε hε).trans (IsBigO.of_bound 1 ?_)
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    · obtain ⟨L, hL⟩ := converges_of_S_one_isBigO lam (by simp) hb' h hσ
      exact ⟨L, hL.congr fun N => (LiouvilleSeries.S_eq_icc lam (by simp) σ N).symm⟩

end LeanClassics.UnifyLiouvilleDiv
