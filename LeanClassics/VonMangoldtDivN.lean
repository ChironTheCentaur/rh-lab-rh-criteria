/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/VonMangoldtDivN.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import LeanClassics.VonKoch
import LeanClassics.LiouvilleDivN

/-!
# RH ⇔ ∑_{n ≤ N} Λ(n)/n = log N − γ + O(N^{−1/2+ε})

`riemannHypothesis_iff_sum_vonMangoldt_div`: RH holds iff
`∑_{n ≤ N} Λ(n)/n − log N + γ = O(N^{−1/2+ε})` for every `ε > 0` (Mathlib's `vonMangoldt` and
`eulerMascheroniConstant`).

Write `a(n) = Λ(n) − 1`, so `A(N) = ∑_{n ≤ N} a(n) = ψ(N) − N` and
`∑_{n ≤ N} Λ(n)/n = m(N) + H_N` with `m(N) = ∑_{n ≤ N} a(n)/n`; `0 ≤ H_N − log N − γ ≤ 1/N`.
* (⇒) Under RH, `A(N) = O(N^θ)` for every `θ > 1/2` (von Koch, `VonKoch`), so `m(N)` converges to
  some `L` (`LiouvilleSeries.converges_of_bound`), and `LiouvilleDivN`'s Abel summation, applied to
  `a` with `L` removed at `n = 1`, gives `m(N) − L = O(N^{−1/2+ε})`.
* The constant. With `R(n) = m(n) − L` and `|R(n)| ≤ K n^{−1/4}`, summation by parts gives
  `∑_{n ≤ N} a(n)/n^{1+δ} − L = R(N)N^{−δ} + ∑_{1 ≤ n < N} R(n)(n^{−δ} − (n+1)^{−δ})`, so
  `|∑ a(n)/n^{1+δ} − L| ≤ δ K ∑ n^{−5/4}`. The left series is `−ζ'/ζ(1+δ) − ζ(1+δ)`, and with
  `ζ₁ = (s − 1)ζ`, `ζ'/ζ + 1/(s − 1) = ζ₁'/ζ₁ → γ` (Mathlib's `deriv_riemannZeta₁_one`) and
  `ζ − 1/(s − 1) → γ` (`tendsto_riemannZeta_sub_one_div`). Hence `L = −2γ`.
* (⇐) Removing the bounded `H_N − log N − γ` leaves `m(N) + 2γ = O(N^{−1/2+ε})`; adding `2γ` to
  `a(1)` and summing by parts against `n^{1−σ}` makes `∑ a(n)/n^σ` converge for every `σ > 1/2`,
  so `A(N) = O(N^{1/2+ε})` (`LiouvilleSeries.bound_iff_series_converges`), which is the ψ criterion
  (`VonKoch.riemannHypothesis_iff_psi_bound`).
-/

open Filter Topology Asymptotics
open scoped ArithmeticFunction.vonMangoldt

noncomputable section

namespace LeanClassics.VonMangoldtDivN

open LiouvilleSeries (S A S_eq)
open MoebiusDivN (term_le sum_Ico_telescope abs_rpow_succ_sub_le)

/-! ### Abel summation for a general sequence -/

section General

variable (c : ℕ → ℝ)

/-- If `A c(n) = O(n^θ)` for every `θ > 1/2` and `∑ c(n)/n → 0`, then
`∑_{n ≤ N} c(n)/n = O(N^{−1/2+ε})` (the argument of `LiouvilleDivN`). -/
lemma S_one_isBigO
    (hA : ∀ θ : ℝ, 1 / 2 < θ → ∃ C, ∀ᶠ n : ℕ in atTop, |A c n| ≤ C * (n : ℝ) ^ θ)
    (hS : Tendsto (S c 1) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    S c 1 =O[atTop] fun N : ℕ => (N : ℝ) ^ (-(1 : ℝ) / 2 + ε) := by
  set e := min ε (1 / 4) with he
  have he0 : 0 < e := lt_min hε (by norm_num)
  have he1 : e ≤ 1 / 4 := min_le_right _ _
  have heε : e ≤ ε := min_le_left _ _
  set θ : ℝ := 1 / 2 + e with hθ
  set a : ℝ := 1 - θ with ha
  have ha0 : 0 < a := by rw [ha, hθ]; linarith
  have hθ0 : 0 ≤ θ := by rw [hθ]; linarith
  have hθ1 : θ < 1 := by rw [hθ]; linarith
  obtain ⟨C, hC⟩ := hA θ (show 1 / 2 < θ by rw [hθ]; linarith)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hC
  set C' := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  set N₁ := max N₀ 1 with hN₁
  have hMb : ∀ n, N₁ ≤ n → |A c n| ≤ C' * (n : ℝ) ^ θ := fun n hn =>
    (hN₀ n (le_trans (le_max_left _ _) hn)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hpos : ∀ n, N₁ ≤ n → (0 : ℝ) < n := fun n hn => by
    have : 1 ≤ n := le_trans (le_max_right _ _) hn
    exact_mod_cast this
  have hbd : ∀ n, N₁ ≤ n → |A c n * (n : ℝ) ^ (-(1 : ℝ))| ≤ C' * (n : ℝ) ^ (-a) := by
    intro n hn
    have hn0 := hpos n hn
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (-(1 : ℝ)))]
    calc |A c n| * (n : ℝ) ^ (-(1 : ℝ)) ≤ C' * (n : ℝ) ^ θ * (n : ℝ) ^ (-(1 : ℝ)) :=
          mul_le_mul_of_nonneg_right (hMb n hn) (by positivity)
      _ = C' * (n : ℝ) ^ (-a) := by
          rw [mul_assoc, ← Real.rpow_add hn0]; congr 2; rw [ha]; ring
  set t : ℕ → ℝ := fun n => A c n * ((n : ℝ) ^ (-(1 : ℝ)) - ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ))) with ht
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
    calc |A c n| * ((n : ℝ) ^ (-(1 : ℝ)) - ((n : ℝ) + 1) ^ (-(1 : ℝ)))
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
  have hB : Tendsto (fun N : ℕ => |A c N * (N : ℝ) ^ (-(1 : ℝ))|) atTop (𝓝 0) := by
    have hg : Tendsto (fun n : ℕ => C' * (n : ℝ) ^ (-a)) atTop (𝓝 0) := by
      have := ((tendsto_rpow_neg_atTop ha0).comp tendsto_natCast_atTop_atTop).const_mul C'
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hg
    filter_upwards [eventually_ge_atTop N₁] with n hn
    exact hbd n hn
  have hmain : ∀ N, N₁ ≤ N → |S c 1 N| ≤ (C' + 2 * C' / a) * (N : ℝ) ^ (-a) := by
    intro N hN
    have hlim : Tendsto (fun N' : ℕ => |S c 1 N'| + |A c N' * (N' : ℝ) ^ (-(1 : ℝ))| +
        (C' * (N : ℝ) ^ (-a) + 2 * C' / a * (N : ℝ) ^ (-a))) atTop
        (𝓝 (0 + 0 + (C' * (N : ℝ) ^ (-a) + 2 * C' / a * (N : ℝ) ^ (-a)))) := by
      refine ((?_ : Tendsto _ _ (𝓝 (0 : ℝ))).add hB).add tendsto_const_nhds
      simpa using hS.abs
    have key : ∀ᶠ N' : ℕ in atTop, |S c 1 N| ≤ |S c 1 N'| + |A c N' * (N' : ℝ) ^ (-(1 : ℝ))| +
        (C' * (N : ℝ) ^ (-a) + 2 * C' / a * (N : ℝ) ^ (-a)) := by
      filter_upwards [eventually_ge_atTop N] with N' hN'
      have hid : S c 1 N = S c 1 N' - A c N' * (N' : ℝ) ^ (-(1 : ℝ)) + A c N * (N : ℝ) ^ (-(1 : ℝ)) -
          ∑ n ∈ Finset.Ico N N', t n := by
        have e1 := S_eq c 1 N
        have e2 := S_eq c 1 N'
        have e3 := Finset.sum_range_add_sum_Ico t hN'
        simp only [ht] at e3
        linarith
      rw [hid]
      have i1 := abs_sub (S c 1 N' - A c N' * (N' : ℝ) ^ (-(1 : ℝ)) + A c N * (N : ℝ) ^ (-(1 : ℝ)))
        (∑ n ∈ Finset.Ico N N', t n)
      have i2 := abs_add_le (S c 1 N' - A c N' * (N' : ℝ) ^ (-(1 : ℝ))) (A c N * (N : ℝ) ^ (-(1 : ℝ)))
      have i3 := abs_sub (S c 1 N') (A c N' * (N' : ℝ) ^ (-(1 : ℝ)))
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
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  refine (hmain N hN).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact Real.rpow_le_rpow_of_exponent_le hN1 (by rw [ha, hθ]; linarith)

/-- If `∑_{n ≤ N} c(n)/n = O(N^{−1/2+ε})` for every `ε > 0`, then `∑ c(n)/n^σ` converges for every
`σ > 1/2` (the argument of `LiouvilleDivN`). -/
lemma converges_of_isBigO (h0 : c 0 = 0)
    (h : ∀ ε : ℝ, 0 < ε → (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, c n / n) =O[atTop]
      fun N : ℕ => (N : ℝ) ^ (-(1 : ℝ) / 2 + ε))
    {σ : ℝ} (hσ : 1 / 2 < σ) : ∃ L : ℝ,
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, c n / (n : ℝ) ^ σ) atTop (𝓝 L) := by
  set ell : ℕ → ℝ := fun N => ∑ n ∈ Finset.Icc 1 N, c n / n with hell
  set ε : ℝ := (σ - 1 / 2) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  obtain ⟨K, hK⟩ := (h ε hε0).bound
  have hm : ∀ᶠ n : ℕ in atTop, |ell n| ≤ K * (n : ℝ) ^ (-(1 : ℝ) / 2 + ε) := by
    filter_upwards [hK] with n hn
    rwa [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hn
  set p : ℝ := 1 - σ with hp
  set b : ℕ → ℝ := fun k => (k : ℝ) ^ p with hb
  set g : ℕ → ℝ := fun n => ell n * (b (n + 1) - b n) with hg
  have hA : ∀ n, ∑ k ∈ Finset.range (n + 1), c k / k = ell n := fun n => by
    simp only [hell]; rw [MoebiusSeries.icc_eq_range _ (by simp [h0])]
  have hid : ∀ N, ∑ n ∈ Finset.Icc 1 N, c n / (n : ℝ) ^ σ =
      ell N * b N - ∑ n ∈ Finset.range N, g n := by
    intro N
    rw [MoebiusSeries.icc_eq_range _ (by simp [h0])]
    have hterm : ∀ k ∈ Finset.range (N + 1),
        c k / (k : ℝ) ^ σ = c k / k * b k := by
      intro k _
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [h0]
      · have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
        simp only [hb, hp]
        rw [Real.rpow_sub hk0, Real.rpow_one]
        have : (0 : ℝ) < (k : ℝ) ^ σ := by positivity
        field_simp
    rw [Finset.sum_congr rfl hterm, MoebiusDivN.abel, hA]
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
      calc |ell n| * |((n : ℝ) + 1) ^ p - (n : ℝ) ^ p|
          ≤ K * (n : ℝ) ^ (-(1 : ℝ) / 2 + ε) * (|p| * (n : ℝ) ^ (p - 1)) :=
            mul_le_mul hn hd (abs_nonneg _) ((abs_nonneg _).trans hn)
        _ = K * |p| * ((n : ℝ) ^ (-(1 : ℝ) / 2 + ε) * (n : ℝ) ^ (p - 1)) := by ring
        _ = K * |p| * (n : ℝ) ^ (-1 - ε) := by
            rw [← Real.rpow_add hn0]; congr 2; rw [hp, hε]; ring
  have hlim1 : Tendsto (fun N : ℕ => ell N * b N) atTop (𝓝 0) := by
    have hg' : Tendsto (fun n : ℕ => K * (n : ℝ) ^ (-ε)) atTop (𝓝 0) := by
      have := ((tendsto_rpow_neg_atTop hε0).comp tendsto_natCast_atTop_atTop).const_mul K
      simpa using this
    refine squeeze_zero_norm' ?_ hg'
    filter_upwards [hm, eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    simp only [hb]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ p)]
    calc |ell n| * (n : ℝ) ^ p ≤ K * (n : ℝ) ^ (-(1 : ℝ) / 2 + ε) * (n : ℝ) ^ p :=
          mul_le_mul_of_nonneg_right hn (by positivity)
      _ = K * (n : ℝ) ^ (-ε) := by
          rw [mul_assoc, ← Real.rpow_add hn0]; congr 2; rw [hp, hε]; ring
  exact ⟨0 - ∑' n, g n, (hlim1.sub hsum.hasSum.tendsto_sum_nat).congr fun N => (hid N).symm⟩

end General

/-! ### The constant: `ζ'/ζ(s) + 1/(s − 1) → γ` -/

lemma tendsto_logDeriv_add :
    Tendsto (fun s : ℂ => deriv riemannZeta s / riemannZeta s + (s - 1)⁻¹) (𝓝[≠] 1)
      (𝓝 (Real.eulerMascheroniConstant : ℂ)) := by
  set h := riemannZeta₁ with hh
  have hcont : ContinuousAt (fun s => deriv h s / h s) 1 :=
    (differentiable_riemannZeta₁.deriv.continuous.continuousAt).div
      differentiable_riemannZeta₁.continuous.continuousAt (by simp [hh])
  have hlim : Tendsto (fun s => deriv h s / h s) (𝓝[≠] 1) (𝓝 (Real.eulerMascheroniConstant : ℂ)) := by
    have := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {(1 : ℂ)}ᶜ))
    simpa [hh] using this
  refine hlim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds riemannZeta₁_ne_zero_of_near_one, self_mem_nhdsWithin]
    with s hs hs1
  have hs1' : s ≠ 1 := hs1
  have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1'
  rw [deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hs1', riemannZeta_eq_inv_sub_mul hs1']
  simp only [hh]
  field_simp
  ring

/-- `−ζ'/ζ(σ) − ζ(σ) → −2γ` as `σ → 1⁺`. -/
lemma tendsto_D_zeta :
    Tendsto (fun δ : ℝ => (-deriv riemannZeta ((1 + δ : ℝ) : ℂ) / riemannZeta ((1 + δ : ℝ) : ℂ) -
      riemannZeta ((1 + δ : ℝ) : ℂ)).re) (𝓝[>] 0) (𝓝 (-2 * Real.eulerMascheroniConstant)) := by
  have hmap : Tendsto (fun δ : ℝ => ((1 + δ : ℝ) : ℂ)) (𝓝[>] 0) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun δ : ℝ => ((1 + δ : ℝ) : ℂ)) (𝓝 0) (𝓝 ((1 + 0 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hδ' : (0 : ℝ) < δ := hδ
      intro h1
      have := congrArg Complex.re h1
      simp at this
      linarith
  have h1 := tendsto_logDeriv_add.comp hmap
  have h2 := tendsto_riemannZeta_sub_one_div.comp hmap
  have h3 := ((h1.neg).sub h2)
  have h4 := (Complex.continuous_re.tendsto _).comp h3
  have hval : (-(Real.eulerMascheroniConstant : ℂ) - (Real.eulerMascheroniConstant : ℂ)).re =
      -2 * Real.eulerMascheroniConstant := by simp; ring
  rw [hval] at h4
  refine h4.congr fun δ => ?_
  simp only [Function.comp]
  congr 1
  ring

/-! ### The sequence `Λ(n) − 1` -/

/-- `a(n) = Λ(n) − 1` for `n ≥ 1`, `a(0) = 0`. -/
def a (n : ℕ) : ℝ := if n = 0 then 0 else Λ n - 1

lemma a_zero : a 0 = 0 := by simp [a]

lemma A_a (N : ℕ) : A a N = Chebyshev.psi N - N := by
  rw [← LiouvilleSeries.A_eq_icc a a_zero]
  have hI : Finset.Ioc 0 N = Finset.Icc 1 N := by ext k; simp; omega
  have h : ∀ n ∈ Finset.Icc 1 N, a n = Λ n - 1 := fun n hn => by
    have : n ≠ 0 := by simp at hn; omega
    simp [a, this]
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, Chebyshev.psi, Nat.floor_natCast, hI]
  simp

/-- `∑_{n ≤ N} Λ(n)/n = ∑_{n ≤ N} a(n)/n + H_N`. -/
lemma sum_eq (N : ℕ) : ∑ n ∈ Finset.Icc 1 N, Λ n / (n : ℝ) = S a 1 N + harmonic N := by
  rw [← LiouvilleSeries.S_eq_icc a a_zero, harmonic_eq_sum_Icc]
  push_cast
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : n ≠ 0 := by simp at hn; omega
  simp only [a, hn0, if_false, Real.rpow_one]
  ring

/-- `0 ≤ H_N − log N − γ ≤ 1/N`. -/
lemma harmonic_sub_log_le {N : ℕ} (hN : 1 ≤ N) :
    |(harmonic N : ℝ) - Real.log N - Real.eulerMascheroniConstant| ≤ (N : ℝ) ^ (-(1 : ℝ)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant N
  have h2 := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' N
  simp only [Real.eulerMascheroniSeq, Real.eulerMascheroniSeq', show N ≠ 0 by omega,
    if_false] at h1 h2
  have h3 : Real.log (N + 1) - Real.log N ≤ (N : ℝ) ^ (-(1 : ℝ)) := by
    rw [← Real.log_div (by positivity) hN0.ne', Real.rpow_neg_one]
    have := Real.log_le_sub_one_of_pos (show 0 < ((N : ℝ) + 1) / N by positivity)
    have e : ((N : ℝ) + 1) / N - 1 = (N : ℝ)⁻¹ := by field_simp; ring
    linarith
  rw [abs_le]; constructor <;> linarith

lemma harmonic_isBigO {ε : ℝ} (hε : 0 < ε) :
    (fun N : ℕ => (harmonic N : ℝ) - Real.log N - Real.eulerMascheroniConstant) =O[atTop]
      fun N : ℕ => (N : ℝ) ^ (-(1 : ℝ) / 2 + ε) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), one_mul]
  exact (harmonic_sub_log_le hN).trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))

/-- Under RH, `A(n) = ψ(n) − n = O(n^θ)` for every `θ > 1/2` (von Koch). -/
lemma A_a_eventually (hRH : RiemannHypothesis) {θ : ℝ} (hθ : 1 / 2 < θ) :
    ∃ C, ∀ᶠ n : ℕ in atTop, |A a n| ≤ C * (n : ℝ) ^ θ := by
  obtain ⟨C, hC⟩ := ((VonKoch.psi_bound_of_riemannHypothesis hRH (θ - 1 / 2)
    (by linarith)).comp_tendsto tendsto_natCast_atTop_atTop).bound
  refine ⟨C, ?_⟩
  filter_upwards [hC] with n hn
  have e : (1 : ℝ) / 2 + (θ - 1 / 2) = θ := by ring
  simp only [Function.comp, Real.norm_eq_abs, e] at hn
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ θ)] at hn
  rw [A_a]; exact hn

/-- Under RH, `∑ a(n)/n` converges. -/
lemma exists_limit (hRH : RiemannHypothesis) : ∃ L, Tendsto (S a 1) atTop (𝓝 L) := by
  obtain ⟨C, hC⟩ := A_a_eventually hRH (θ := 3 / 4) (by norm_num)
  exact LiouvilleSeries.converges_of_bound a (by norm_num) (by norm_num) hC

/-- `a` with `L` removed at `n = 1`. -/
def c (L : ℝ) (n : ℕ) : ℝ := a n - if n = 1 then L else 0

lemma S_c (L : ℝ) {N : ℕ} (hN : 1 ≤ N) : S (c L) 1 N = S a 1 N - L := by
  simp only [S, c, sub_mul, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single 1 (fun k _ hk => by simp [hk])
    (fun h => absurd (Finset.mem_range.2 (by omega)) h)]
  simp

lemma A_c (L : ℝ) {N : ℕ} (hN : 1 ≤ N) : A (c L) N = A a N - L := by
  simp only [A, c, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single 1 (fun k _ hk => by simp [hk])
    (fun h => absurd (Finset.mem_range.2 (by omega)) h)]
  simp

/-- Under RH, `∑_{n ≤ N} a(n)/n − L = O(N^{−1/2+ε})`. -/
lemma R_isBigO (hRH : RiemannHypothesis) {L : ℝ} (hL : Tendsto (S a 1) atTop (𝓝 L)) {ε : ℝ}
    (hε : 0 < ε) :
    (fun N : ℕ => S a 1 N - L) =O[atTop] fun N : ℕ => (N : ℝ) ^ (-(1 : ℝ) / 2 + ε) := by
  have hA : ∀ θ : ℝ, 1 / 2 < θ → ∃ C, ∀ᶠ n : ℕ in atTop, |A (c L) n| ≤ C * (n : ℝ) ^ θ := by
    intro θ hθ
    obtain ⟨C, hC⟩ := A_a_eventually hRH hθ
    refine ⟨C + |L|, ?_⟩
    filter_upwards [hC, eventually_ge_atTop 1] with n hn hn1
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have h1 : 1 ≤ (n : ℝ) ^ θ := Real.one_le_rpow hn1' (by linarith)
    rw [A_c L hn1]
    have i1 := abs_sub (A a n) L
    have i2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg L)
    nlinarith
  have hS : Tendsto (S (c L) 1) atTop (𝓝 0) := by
    have : Tendsto (fun N => S a 1 N - L) atTop (𝓝 0) := by simpa using hL.sub_const L
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [S_c L hN]
  refine (S_one_isBigO (c L) hA hS hε).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [S_c L hN]

/-- An eventual bound by `n^{−e}` is a bound for all `n ≥ 1`. -/
lemma global_bound {f : ℕ → ℝ} {e : ℝ} (h : f =O[atTop] fun n : ℕ => (n : ℝ) ^ (-e)) :
    ∃ K, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n → |f n| ≤ K * (n : ℝ) ^ (-e) := by
  obtain ⟨C, hC⟩ := h.bound
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hC
  have hS0 : 0 ≤ ∑ k ∈ Finset.range N₀, |f k| * (k : ℝ) ^ e :=
    Finset.sum_nonneg fun k _ => by positivity
  refine ⟨max C 0 + ∑ k ∈ Finset.range N₀, |f k| * (k : ℝ) ^ e,
    add_nonneg (le_max_right _ _) hS0, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) ^ (-e) := by positivity
  have hm : 0 ≤ max C 0 * (n : ℝ) ^ (-e) := mul_nonneg (le_max_right _ _) hp.le
  rcases le_or_gt N₀ n with h1 | h1
  · have h2 := hN₀ n h1
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hp.le] at h2
    have h3 : C * (n : ℝ) ^ (-e) ≤ max C 0 * (n : ℝ) ^ (-e) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le
    have h4 : 0 ≤ (∑ k ∈ Finset.range N₀, |f k| * (k : ℝ) ^ e) * (n : ℝ) ^ (-e) :=
      mul_nonneg hS0 hp.le
    nlinarith
  · have hmem : |f n| * (n : ℝ) ^ e ≤ ∑ k ∈ Finset.range N₀, |f k| * (k : ℝ) ^ e :=
      Finset.single_le_sum (f := fun k : ℕ => |f k| * (k : ℝ) ^ e) (fun k _ => by positivity)
        (Finset.mem_range.2 h1)
    have hid : |f n| = |f n| * (n : ℝ) ^ e * (n : ℝ) ^ (-e) := by
      rw [mul_assoc, ← Real.rpow_add hn0]; simp
    rw [hid]
    have h5 := mul_le_mul_of_nonneg_right hmem hp.le
    nlinarith

/-! ### Identifying the limit through the Dirichlet series at `σ → 1⁺` -/

/-- `D(δ) = Re ∑ a(n)/n^{1+δ}`. -/
def D (δ : ℝ) : ℝ := (LSeries Psi.a ((1 + δ : ℝ) : ℂ)).re

lemma hasSum_D {δ : ℝ} (hδ : 0 < δ) :
    HasSum (fun n : ℕ => a n / (n : ℝ) ^ (1 + δ)) (D δ) := by
  set s : ℂ := ((1 + δ : ℝ) : ℂ) with hs'
  have hs : 1 < s.re := by simp [s]; linarith
  have hsum : LSeriesSummable Psi.a s := by
    have : Psi.a = (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) - 1 := by funext n; simp [Psi.a]
    rw [this]; exact (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).sub (LSeriesSummable_one_iff.mpr hs)
  have h : HasSum _ (LSeries Psi.a s).re := Complex.hasSum_re hsum.LSeriesHasSum
  rw [show D δ = (LSeries Psi.a s).re from rfl]
  convert h using 1
  funext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [a]
  have hn0 : n ≠ 0 := hn.ne'
  rw [LSeries.term_of_ne_zero hn0]
  have hc : (n : ℂ) ^ s = (((n : ℝ) ^ (1 + δ) : ℝ) : ℂ) := by
    rw [hs', Complex.ofReal_cpow (Nat.cast_nonneg n)]; simp
  rw [hc]
  simp [a, hn0, Psi.a, Complex.div_ofReal_re]

lemma D_eq {δ : ℝ} (hδ : 0 < δ) :
    D δ = (-deriv riemannZeta ((1 + δ : ℝ) : ℂ) / riemannZeta ((1 + δ : ℝ) : ℂ) -
      riemannZeta ((1 + δ : ℝ) : ℂ)).re := by
  rw [D, Psi.LSeries_a (by simp; linarith)]

lemma D_sub_le {L K : ℝ} (hK0 : 0 ≤ K)
    (hR : ∀ n : ℕ, 1 ≤ n → |S a 1 n - L| ≤ K * (n : ℝ) ^ (-(1 / 4 : ℝ))) {δ : ℝ} (hδ : 0 < δ) :
    |D δ - L| ≤ δ * K * ∑' n : ℕ, (n : ℝ) ^ (-(5 / 4 : ℝ)) := by
  set R : ℕ → ℝ := fun n => S a 1 n - L with hRdef
  set b : ℕ → ℝ := fun n => (n : ℝ) ^ (-δ) with hb
  set P : ℕ → ℝ := fun N => ∑ n ∈ Finset.range (N + 1), a n / (n : ℝ) ^ (1 + δ) with hP
  have hid : ∀ N, 1 ≤ N →
      P N - L = R N * b N + ∑ n ∈ Finset.Ico 1 N, R n * (b n - b (n + 1)) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp [hP, hRdef, hb, S, a, Finset.sum_range_succ]
    | succ N hN ih =>
      have hN0 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have hP1 : P (N + 1) = P N + a (N + 1) / ((N + 1 : ℕ) : ℝ) ^ (1 + δ) := by
        simp only [hP]; rw [Finset.sum_range_succ _ (N + 1)]
      have hS1 : S a 1 (N + 1) = S a 1 N + a (N + 1) * ((N + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)) := by
        simp only [S]; rw [Finset.sum_range_succ _ (N + 1)]
      have hterm : a (N + 1) / ((N + 1 : ℕ) : ℝ) ^ (1 + δ) =
          a (N + 1) * ((N + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)) * b (N + 1) := by
        simp only [hb]
        rw [mul_assoc, ← Real.rpow_add hN0, div_eq_mul_inv, ← Real.rpow_neg hN0.le]
        congr 2; ring
      rw [Finset.sum_Ico_succ_top hN, hP1]
      simp only [hRdef] at ih ⊢
      rw [hS1, hterm]
      linear_combination ih
  have hZs : Summable (fun n : ℕ => (n : ℝ) ^ (-(5 / 4 : ℝ))) :=
    Real.summable_nat_rpow.2 (by norm_num)
  set Z := ∑' n : ℕ, (n : ℝ) ^ (-(5 / 4 : ℝ)) with hZ
  have hsumb : ∀ N, |∑ n ∈ Finset.Ico 1 N, R n * (b n - b (n + 1))| ≤ δ * K * Z := by
    intro N
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ n ∈ Finset.Ico 1 N, |R n * (b n - b (n + 1))|
        ≤ ∑ n ∈ Finset.Ico 1 N, δ * K * (n : ℝ) ^ (-(5 / 4 : ℝ)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : 1 ≤ n := (Finset.mem_Ico.1 hn).1
          have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
          have hn0 : (0 : ℝ) < n := by linarith
          have hd := abs_rpow_succ_sub_le hn1' (show -δ ≤ 1 by linarith)
          rw [abs_neg, abs_of_pos hδ] at hd
          have hc : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
          have hd' : |b n - b (n + 1)| ≤ δ * (n : ℝ) ^ (-δ - 1) := by
            simp only [hb]; rw [abs_sub_comm, hc]; exact hd
          rw [abs_mul]
          calc |R n| * |b n - b (n + 1)|
              ≤ K * (n : ℝ) ^ (-(1 / 4 : ℝ)) * (δ * (n : ℝ) ^ (-δ - 1)) :=
                mul_le_mul (hR n hn1) hd' (abs_nonneg _) (by positivity)
            _ = δ * K * (n : ℝ) ^ (-(1 / 4 : ℝ) + (-δ - 1)) := by
                rw [Real.rpow_add hn0]; ring
            _ ≤ δ * K * (n : ℝ) ^ (-(5 / 4 : ℝ)) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le hn1' (by linarith)) (by positivity)
      _ = δ * K * ∑ n ∈ Finset.Ico 1 N, (n : ℝ) ^ (-(5 / 4 : ℝ)) := by rw [Finset.mul_sum]
      _ ≤ δ * K * Z :=
          mul_le_mul_of_nonneg_left (hZs.sum_le_tsum _ (fun n _ => by positivity))
            (by positivity)
  have hPt : Tendsto P atTop (𝓝 (D δ)) := by
    have := (hasSum_D hδ).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    exact this
  have hbd : ∀ N, 1 ≤ N → |P N - L| ≤ K * (N : ℝ) ^ (-(1 / 4 : ℝ)) + δ * K * Z := by
    intro N hN
    rw [hid N hN]
    refine (abs_add_le _ _).trans (add_le_add ?_ (hsumb N))
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ b N)]
    have hb1 : b N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
    calc |R N| * b N ≤ (K * (N : ℝ) ^ (-(1 / 4 : ℝ))) * 1 :=
          mul_le_mul (hR N hN) hb1 (by positivity) (by positivity)
      _ = _ := mul_one _
  have h0 : Tendsto (fun N : ℕ => K * (N : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_natCast_atTop_atTop).const_mul K
  have hlimR := h0.add_const (δ * K * Z)
  have := le_of_tendsto_of_tendsto ((hPt.sub_const L).abs) hlimR (eventually_atTop.2 ⟨1, hbd⟩)
  linarith

lemma tendsto_D {L K : ℝ} (hK0 : 0 ≤ K)
    (hR : ∀ n : ℕ, 1 ≤ n → |S a 1 n - L| ≤ K * (n : ℝ) ^ (-(1 / 4 : ℝ))) :
    Tendsto D (𝓝[>] 0) (𝓝 L) := by
  set Z := ∑' n : ℕ, (n : ℝ) ^ (-(5 / 4 : ℝ))
  have h0 : Tendsto (fun δ : ℝ => δ * K * Z) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun δ : ℝ => δ * K * Z) (𝓝 0) (𝓝 (0 * K * Z)) :=
      ((continuous_id.mul continuous_const).mul continuous_const).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  rw [Real.norm_eq_abs]; exact D_sub_le hK0 hR hδ

/-- Under RH, `∑_{n ≥ 1} (Λ(n) − 1)/n = −2γ`. -/
lemma limit_eq (hRH : RiemannHypothesis) {L : ℝ} (hL : Tendsto (S a 1) atTop (𝓝 L)) :
    L = -2 * Real.eulerMascheroniConstant := by
  have h := R_isBigO hRH hL (ε := 1 / 4) (by norm_num)
  rw [show -(1 : ℝ) / 2 + 1 / 4 = -(1 / 4) by norm_num] at h
  obtain ⟨K, hK0, hK⟩ := global_bound h
  have h1 := tendsto_D hK0 hK
  have h2 : Tendsto D (𝓝[>] 0) (𝓝 (-2 * Real.eulerMascheroniConstant)) := by
    refine tendsto_D_zeta.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (D_eq hδ).symm
  exact tendsto_nhds_unique h1 h2

/-! ### The theorem -/

/-- **Under RH, `∑_{n ≤ N} Λ(n)/n = log N − γ + O(N^{−1/2+ε})`** for every `ε > 0`. -/
theorem sum_vonMangoldt_div_of_riemannHypothesis (hRH : RiemannHypothesis) {ε : ℝ}
    (hε : 0 < ε) :
    (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, Λ n / (n : ℝ) - Real.log N +
      Real.eulerMascheroniConstant) =O[atTop] fun N : ℕ => (N : ℝ) ^ (-(1 : ℝ) / 2 + ε) := by
  obtain ⟨L, hL⟩ := exists_limit hRH
  have hLγ := limit_eq hRH hL
  refine ((R_isBigO hRH hL hε).add (harmonic_isBigO hε)).congr'
    (Eventually.of_forall fun N => ?_) EventuallyEq.rfl
  simp only [sum_eq, hLγ]
  ring

/-- `ψ(N) − N = O(N^θ)` on the integers gives `ψ(x) − x = O(x^θ)` on the reals. -/
lemma psi_real {θ : ℝ} (hθ : 0 ≤ θ)
    (h : (fun N : ℕ => Chebyshev.psi N - N) =O[atTop] fun N : ℕ => (N : ℝ) ^ θ) :
    (fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => x ^ θ := by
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
  have : Chebyshev.psi ((⌊x⌋₊ : ℕ) : ℝ) = Chebyshev.psi x := by
    simp [Chebyshev.psi, Nat.floor_natCast]
  rw [this]; ring

/-- **`∑_{n ≤ N} Λ(n)/n = log N − γ + O(N^{−1/2+ε})` for every `ε > 0` implies RH.** -/
theorem riemannHypothesis_of_sum_vonMangoldt_div
    (h : ∀ ε : ℝ, 0 < ε → (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, Λ n / (n : ℝ) - Real.log N +
      Real.eulerMascheroniConstant) =O[atTop] fun N : ℕ => (N : ℝ) ^ (-(1 : ℝ) / 2 + ε)) :
    RiemannHypothesis := by
  set γ := Real.eulerMascheroniConstant with hγ
  set c : ℕ → ℝ := fun n => a n + if n = 1 then 2 * γ else 0 with hc
  have hc0 : c 0 = 0 := by simp [hc, a_zero]
  have hcS : ∀ N, 1 ≤ N → ∑ n ∈ Finset.Icc 1 N, c n / n = S a 1 N + 2 * γ := by
    intro N hN
    rw [← LiouvilleSeries.S_eq_icc a a_zero]
    simp only [hc, add_div, Finset.sum_add_distrib, Real.rpow_one]
    congr 1
    rw [Finset.sum_eq_single 1 (fun k _ hk => by simp [hk])
      (fun h1 => absurd (Finset.mem_Icc.2 ⟨le_rfl, hN⟩) h1)]
    simp
  have hcO : ∀ ε : ℝ, 0 < ε → (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, c n / n) =O[atTop]
      fun N : ℕ => (N : ℝ) ^ (-(1 : ℝ) / 2 + ε) := by
    intro ε hε
    refine ((h ε hε).sub (harmonic_isBigO hε)).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [hcS N hN, sum_eq]; ring
  have hAc := (LiouvilleSeries.bound_iff_series_converges c hc0).2
    fun σ hσ => converges_of_isBigO c hc0 hcO hσ
  have hψN : ∀ ε : ℝ, 0 < ε → (fun N : ℕ => Chebyshev.psi N - N) =O[atTop]
      fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
    intro ε hε
    have hconst : (fun _ : ℕ => 2 * γ) =O[atTop] fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
      refine IsBigO.of_bound |2 * γ| ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
      have i1 := Real.one_le_rpow hN1 (show 0 ≤ (1 : ℝ) / 2 + ε by linarith)
      have i2 := mul_le_mul_of_nonneg_left i1 (abs_nonneg (2 * γ))
      linarith
    refine ((hAc ε hε).sub hconst).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hsplit : ∑ n ∈ Finset.Icc 1 N, c n = A a N + 2 * γ := by
      rw [← LiouvilleSeries.A_eq_icc a a_zero]
      simp only [hc, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single 1 (fun k _ hk => by simp [hk])
        (fun h1 => absurd (Finset.mem_Icc.2 ⟨le_rfl, hN⟩) h1)]
      simp
    rw [hsplit, A_a]; ring
  exact VonKoch.riemannHypothesis_iff_psi_bound.2 fun ε hε => psi_real (by linarith) (hψN ε hε)

/-- **RH ⇔ `∑_{n ≤ N} Λ(n)/n = log N − γ + O(N^{−1/2+ε})` for every `ε > 0`.** -/
theorem riemannHypothesis_iff_sum_vonMangoldt_div :
    RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε →
      (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, Λ n / (n : ℝ) - Real.log N +
        Real.eulerMascheroniConstant) =O[atTop] fun N : ℕ => (N : ℝ) ^ (-(1 : ℝ) / 2 + ε) :=
  ⟨fun hRH _ hε => sum_vonMangoldt_div_of_riemannHypothesis hRH hε,
    riemannHypothesis_of_sum_vonMangoldt_div⟩

end LeanClassics.VonMangoldtDivN
