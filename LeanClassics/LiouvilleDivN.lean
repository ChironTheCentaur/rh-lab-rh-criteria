/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/LiouvilleDivN.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import LeanClassics.LiouvilleLSeries
import LeanClassics.MoebiusDivN

open Filter Topology Asymptotics
open scoped ArithmeticFunction.Moebius
open ArithmeticFunction (liouville)

/-!
# RH ⇔ ∑_{n ≤ N} λ(n)/n = O(N^{−1/2+ε})

`riemannHypothesis_iff_sum_liouville_div_isBigO`: RH holds iff
`ℓ(N) = ∑_{n ≤ N} λ(n)/n = O(N^{−1/2+ε})` for every ε > 0 (Mathlib's `liouville`).

* `tendsto_S_one`: under RH, `ℓ(N) → 0`. `LiouvilleLSeries.tendsto_Sc` gives `ℓ(N) → F(1)`, and
  `ζ₁(s)F(s) = (s − 1)ζ(2s)` on Re s > 1/2 (identity theorem, as in `LiouvilleLSeries.F_eq`) with
  `ζ₁(1) = 1` gives `F(1) = 0`.
* (⇒) is then `MoebiusDivN`'s argument with λ for μ: Abel summation with `L(n) = O(n^{1/2+e})`
  (`LiouvilleLSeries.liouville_eventually`) bounds `ℓ(N) − ℓ(N')` by a telescoping sum.
* (⇐) Abel summation against `k^{1−σ}` makes `∑ λ(n)/n^σ` converge for every σ > 1/2, and
  `LiouvilleSeries` gives RH.
-/

noncomputable section

namespace LeanClassics.LiouvilleDivN

open LiouvilleSeries (S A S_eq)
open MoebiusDivN (term_le sum_Ico_telescope abs_rpow_succ_sub_le)

/-- `λ` as a real sequence. -/
abbrev lam (n : ℕ) : ℝ := (liouville n : ℝ)

/-- ℓ(N) = ∑_{1 ≤ n ≤ N} λ(n)/n. -/
def ell (N : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 N, (liouville n : ℝ) / n

lemma ell_eq (N : ℕ) : ell N = S lam 1 N := by
  rw [ell, ← LiouvilleSeries.S_eq_icc lam (by simp)]; simp [Real.rpow_one]

/-- Under RH, `F(1) = 0`. -/
lemma F_one (hRH : RiemannHypothesis) : LiouvilleLSeries.F 1 = 0 := by
  set U : Set ℂ := {z | 1 / 2 < z.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt _).isPreconnected
  have hz2 : ∀ z ∈ U, DifferentiableAt ℂ (fun z : ℂ => riemannZeta (2 * z)) z := by
    intro z hz
    have hz' : 1 / 2 < z.re := hz
    have h2 : 2 * z ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    exact (differentiableAt_riemannZeta h2).comp z (differentiableAt_id.const_mul 2)
  set Φ : ℂ → ℂ := fun z => riemannZeta₁ z * LiouvilleLSeries.F z - (z - 1) * riemannZeta (2 * z)
    with hΦ
  have hΦd : DifferentiableOn ℂ Φ U := fun z hz =>
    (((differentiable_riemannZeta₁ z).differentiableWithinAt.mul
      (LiouvilleLSeries.F_differentiableOn hRH z hz)).sub
      ((differentiableAt_id.sub_const 1).mul (hz2 z hz)).differentiableWithinAt)
  have hV : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have hΦ0 : Φ =ᶠ[𝓝 (2 : ℂ)] 0 := by
    filter_upwards [hV] with z hz
    have hz1 : 1 < z.re := hz
    have hz1' : z ≠ 1 := by rintro rfl; simp at hz1
    have hne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1'
    have hζ := riemannZeta_ne_zero_of_one_lt_re hz1
    have hF : LiouvilleLSeries.F z = riemannZeta (2 * z) / riemannZeta z :=
      tendsto_nhds_unique (LiouvilleLSeries.tendsto_Sc hRH (by linarith))
        (LiouvilleLSeries.tendsto_Sc_of_one_lt hz1)
    have hζ1' : riemannZeta₁ z = (z - 1) * riemannZeta z := by
      rw [riemannZeta_eq_inv_sub_mul hz1']; field_simp
    simp only [hΦ, Pi.zero_apply, hF, hζ1']
    field_simp
    ring
  have hEq := (hΦd.analyticOnNhd hUo).eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc
    (show (2 : ℂ) ∈ U by show (1 : ℝ) / 2 < (2 : ℂ).re; norm_num) hΦ0
  have hval := hEq (show (1 : ℂ) ∈ U by show (1 : ℝ) / 2 < (1 : ℂ).re; norm_num)
  simpa [hΦ, riemannZeta₁_one] using hval

/-- Under RH, `ℓ(N) → 0`. -/
lemma tendsto_S_one (hRH : RiemannHypothesis) : Tendsto (S lam 1) atTop (𝓝 0) := by
  have h := LiouvilleLSeries.tendsto_Sc hRH (s := 1) (by norm_num)
  rw [F_one hRH] at h
  have hre := (Complex.continuous_re.tendsto _).comp h
  rw [Complex.zero_re] at hre
  refine hre.congr fun N => ?_
  simp only [Function.comp, LiouvilleLSeries.Sc, S, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [← Complex.ofReal_natCast, show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow hk0.le, ← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Under RH, `∑_{n ≤ N} λ(n)/n = O(N^{−1/2+ε})`. -/
theorem sum_liouville_div_isBigO_of_riemannHypothesis (hRH : RiemannHypothesis) {ε : ℝ}
    (hε : 0 < ε) : ell =O[atTop] fun N : ℕ => (N : ℝ) ^ (-(1 : ℝ) / 2 + ε) := by
  set e := min ε (1 / 4) with he
  have he0 : 0 < e := lt_min hε (by norm_num)
  have he1 : e ≤ 1 / 4 := min_le_right _ _
  have heε : e ≤ ε := min_le_left _ _
  set θ : ℝ := 1 / 2 + e with hθ
  set a : ℝ := 1 - θ with ha
  have ha0 : 0 < a := by rw [ha, hθ]; linarith
  have hθ0 : 0 ≤ θ := by rw [hθ]; linarith
  have hθ1 : θ < 1 := by rw [hθ]; linarith
  obtain ⟨C, hC⟩ := LiouvilleLSeries.liouville_eventually hRH (show 1 / 2 < θ by rw [hθ]; linarith)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hC
  set C' := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  set N₁ := max N₀ 1 with hN₁
  have hMb : ∀ n, N₁ ≤ n → |A lam n| ≤ C' * (n : ℝ) ^ θ := fun n hn =>
    (hN₀ n (le_trans (le_max_left _ _) hn)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hpos : ∀ n, N₁ ≤ n → (0 : ℝ) < n := fun n hn => by
    have : 1 ≤ n := le_trans (le_max_right _ _) hn
    exact_mod_cast this
  -- the boundary term
  have hbd : ∀ n, N₁ ≤ n → |A lam n * (n : ℝ) ^ (-(1 : ℝ))| ≤ C' * (n : ℝ) ^ (-a) := by
    intro n hn
    have hn0 := hpos n hn
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (-(1 : ℝ)))]
    calc |A lam n| * (n : ℝ) ^ (-(1 : ℝ)) ≤ C' * (n : ℝ) ^ θ * (n : ℝ) ^ (-(1 : ℝ)) :=
          mul_le_mul_of_nonneg_right (hMb n hn) (by positivity)
      _ = C' * (n : ℝ) ^ (-a) := by
          rw [mul_assoc, ← Real.rpow_add hn0]; congr 2; rw [ha]; ring
  -- the summed terms
  set t : ℕ → ℝ := fun n => A lam n * ((n : ℝ) ^ (-(1 : ℝ)) - ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ))) with ht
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
    calc |A lam n| * ((n : ℝ) ^ (-(1 : ℝ)) - ((n : ℝ) + 1) ^ (-(1 : ℝ)))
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
  have hS : Tendsto (S lam 1) atTop (𝓝 0) := tendsto_S_one hRH
  have hB : Tendsto (fun N : ℕ => |A lam N * (N : ℝ) ^ (-(1 : ℝ))|) atTop (𝓝 0) := by
    have hg : Tendsto (fun n : ℕ => C' * (n : ℝ) ^ (-a)) atTop (𝓝 0) := by
      have := ((tendsto_rpow_neg_atTop ha0).comp tendsto_natCast_atTop_atTop).const_mul C'
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hg
    filter_upwards [eventually_ge_atTop N₁] with n hn
    exact hbd n hn
  -- the bound at each N ≥ N₁
  have hmain : ∀ N, N₁ ≤ N → |S lam 1 N| ≤ (C' + 2 * C' / a) * (N : ℝ) ^ (-a) := by
    intro N hN
    have hlim : Tendsto (fun N' : ℕ => |S lam 1 N'| + |A lam N' * (N' : ℝ) ^ (-(1 : ℝ))| +
        (C' * (N : ℝ) ^ (-a) + 2 * C' / a * (N : ℝ) ^ (-a))) atTop
        (𝓝 (0 + 0 + (C' * (N : ℝ) ^ (-a) + 2 * C' / a * (N : ℝ) ^ (-a)))) := by
      refine ((?_ : Tendsto _ _ (𝓝 (0 : ℝ))).add hB).add tendsto_const_nhds
      simpa using hS.abs
    have key : ∀ᶠ N' : ℕ in atTop, |S lam 1 N| ≤ |S lam 1 N'| + |A lam N' * (N' : ℝ) ^ (-(1 : ℝ))| +
        (C' * (N : ℝ) ^ (-a) + 2 * C' / a * (N : ℝ) ^ (-a)) := by
      filter_upwards [eventually_ge_atTop N] with N' hN'
      have hid : S lam 1 N = S lam 1 N' - A lam N' * (N' : ℝ) ^ (-(1 : ℝ)) + A lam N * (N : ℝ) ^ (-(1 : ℝ)) -
          ∑ n ∈ Finset.Ico N N', t n := by
        have e1 := S_eq lam 1 N
        have e2 := S_eq lam 1 N'
        have e3 := Finset.sum_range_add_sum_Ico t hN'
        simp only [ht] at e3
        linarith
      rw [hid]
      have i1 := abs_sub (S lam 1 N' - A lam N' * (N' : ℝ) ^ (-(1 : ℝ)) + A lam N * (N : ℝ) ^ (-(1 : ℝ)))
        (∑ n ∈ Finset.Ico N N', t n)
      have i2 := abs_add_le (S lam 1 N' - A lam N' * (N' : ℝ) ^ (-(1 : ℝ))) (A lam N * (N : ℝ) ^ (-(1 : ℝ)))
      have i3 := abs_sub (S lam 1 N') (A lam N' * (N' : ℝ) ^ (-(1 : ℝ)))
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
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), ell_eq]
  refine (hmain N hN).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact Real.rpow_le_rpow_of_exponent_le hN1 (by rw [ha, hθ]; linarith)

lemma converges_of_isBigO'
    (h : ∀ ε : ℝ, 0 < ε → ell =O[atTop] fun N : ℕ => (N : ℝ) ^ (-(1 : ℝ) / 2 + ε))
    {σ : ℝ} (hσ : 1 / 2 < σ) : ∃ L : ℝ,
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (liouville n : ℝ) / (n : ℝ) ^ σ) atTop (𝓝 L) := by
  set ε : ℝ := (σ - 1 / 2) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  obtain ⟨K, hK⟩ := (h ε hε0).bound
  have hm : ∀ᶠ n : ℕ in atTop, |ell n| ≤ K * (n : ℝ) ^ (-(1 : ℝ) / 2 + ε) := by
    filter_upwards [hK] with n hn
    rwa [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hn
  set p : ℝ := 1 - σ with hp
  set b : ℕ → ℝ := fun k => (k : ℝ) ^ p with hb
  set g : ℕ → ℝ := fun n => ell n * (b (n + 1) - b n) with hg
  have hA : ∀ n, ∑ k ∈ Finset.range (n + 1), (liouville k : ℝ) / k = ell n := fun n => by
    rw [ell, MoebiusSeries.icc_eq_range _ (by simp)]
  have hid : ∀ N, ∑ n ∈ Finset.Icc 1 N, (liouville n : ℝ) / (n : ℝ) ^ σ =
      ell N * b N - ∑ n ∈ Finset.range N, g n := by
    intro N
    rw [MoebiusSeries.icc_eq_range _ (by simp)]
    have hterm : ∀ k ∈ Finset.range (N + 1),
        (liouville k : ℝ) / (k : ℝ) ^ σ = (liouville k : ℝ) / k * b k := by
      intro k _
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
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


/-- **RH ⇔ ∑_{n ≤ N} λ(n)/n = O(N^{−1/2+ε})** for every ε > 0. -/
theorem riemannHypothesis_iff_sum_liouville_div_isBigO :
    RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε →
      (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (liouville n : ℝ) / n) =O[atTop]
        fun N : ℕ => (N : ℝ) ^ (-(1 : ℝ) / 2 + ε) := by
  refine ⟨fun hRH ε hε => sum_liouville_div_isBigO_of_riemannHypothesis hRH hε, fun h => ?_⟩
  exact LiouvilleSeries.riemannHypothesis_iff_liouville_series_converges.2
    fun σ hσ => converges_of_isBigO' h hσ

end LeanClassics.LiouvilleDivN
