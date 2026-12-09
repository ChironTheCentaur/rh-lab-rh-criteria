/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/UnifySeries.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
Four more criteria on every line Re s = b, for every real b, for the master statement of `LeanClassics.Unify`:

* `zeroFreeRight_iff_logDeriv_continuation`: ζ has no zero with Re s > b iff ζ'/ζ(s) + 1/(s − 1) continues
  holomorphically from Re s > 1 to Re s > b (`ZetaContinuation`'s identity-theorem argument with the half-plane
  Re s > b; for b ≥ 1 both sides hold).
* `zeroFreeRight_iff_moebius_series_converges`: iff ∑ μ(n)/n^σ converges for every σ > b (Littlewood 1912).
* `zeroFreeRight_iff_liouville_series_converges`: iff ∑ λ(n)/n^σ converges for every σ > b.
  Both by Abel summation (`bound_iff_series_converges_b`, the b-form of `LiouvilleSeries.bound_iff_series_converges`)
  from the Mertens and Liouville bounds on the line b (`Unify`, `UnifyArith`).
* `zeroFreeRight_iff_sum_moebius_div_isBigO`: iff m(N) = ∑_{n ≤ N} μ(n)/n = O(N^{b−1+ε}) for every ε > 0.
  (⇒) for 1/2 ≤ b < 1 is `MoebiusDivN`'s telescoping argument from |M(n)| ≤ C n^θ, θ < 1
  (`m_isBigO_of_mertens`); for b ≥ 1 it is m(N) → 0 (`MoebiusSum`). (⇐) Abel summation makes ∑ μ(n)/n^σ converge
  for σ > b (`converges_of_m_isBigO`).

The criteria below the line 1/2 are handled once by `zeroFreeRight_of_mono`: a condition that weakens as b grows and
implies "no zero right of b" for 0 ≤ b < 1 implies it for every b (for b < 0 it would give no zero right of 0).
At b = 1/2 each statement is the library's (`UnifyAll` re-derives them and checks this by `rfl`).
-/
import LeanClassics.UnifyArith
import LeanClassics.MoebiusDivN
import LeanClassics.LiouvilleSeries

open Complex Filter Topology Asymptotics
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace LeanClassics.UnifySeries

open LeanClassics.SBMGen LeanClassics.Abscissa LeanClassics.Unify

/-- A condition `X b` that weakens as b grows, and gives "no zero right of b" for 0 ≤ b < 1, gives it for every b. -/
lemma zeroFreeRight_of_mono {X : ℝ → Prop} (hmono : ∀ b b' : ℝ, b ≤ b' → X b → X b')
    (hX : ∀ b : ℝ, 0 ≤ b → b < 1 → X b → ZeroFreeRight b) {b : ℝ} (h : X b) : ZeroFreeRight b := by
  rcases le_or_gt 1 b with hb1 | hb1
  · exact zeroFreeRight_of_one_le hb1
  rcases le_or_gt 0 b with hb0 | hb0
  · exact hX b hb0 hb1 h
  · exact absurd (hX 0 le_rfl one_pos (hmono b 0 hb0.le h))
      (not_zeroFreeRight_of_lt_half (by norm_num))

/-! ### ζ'/ζ continuation, every b -/

/-- **ζ'/ζ + 1/(s − 1) continues holomorphically from Re s > 1 to Re s > b iff ζ has no zero with Re s > b**,
for every real b. -/
theorem zeroFreeRight_iff_logDeriv_continuation (b : ℝ) :
    ZeroFreeRight b ↔ ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {s | b < s.re} ∧
      ∀ s : ℂ, 1 < s.re → g s = deriv riemannZeta s / riemannZeta s + (s - 1)⁻¹ := by
  set h := riemannZeta₁ with hh
  have hhA : ∀ z, AnalyticAt ℂ h z := fun z => differentiable_riemannZeta₁.analyticAt z
  -- on Re s > 1: h'/h = ζ'/ζ + 1/(s − 1)
  have key : ∀ z : ℂ, 1 < z.re →
      deriv h z = (deriv riemannZeta z / riemannZeta z + (z - 1)⁻¹) * h z := by
    intro z hz
    have hz1 : z ≠ 1 := by rintro rfl; simp at hz
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hζ : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hz
    have hd := deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hz1
    have hhz : h z = (z - 1) * riemannZeta z := ZetaContinuation.riemannZeta₁_eq hz1
    rw [hd, show riemannZeta₁ = h from rfl, hhz]
    field_simp
    ring
  constructor
  · intro hZ
    refine ⟨fun s => deriv h s / h s, fun s hs => ?_, fun s hs => ?_⟩
    · exact ((hhA s).deriv.differentiableAt.div (hhA s).differentiableAt
        (Abscissa.riemannZeta₁_ne_zero hZ hs)).differentiableWithinAt
    · have hs1 : s ≠ 1 := by rintro rfl; simp at hs
      have hne : h s ≠ 0 := by
        rw [hh, ZetaContinuation.riemannZeta₁_eq hs1]
        exact mul_ne_zero (sub_ne_zero.mpr hs1) (riemannZeta_ne_zero_of_one_lt_re hs)
      simp only
      rw [key s hs]
      field_simp
  · rintro ⟨g, hg, hgeq⟩
    rcases le_or_gt 1 b with hb1 | hb1
    · exact zeroFreeRight_of_one_le hb1
    set U : Set ℂ := {s | b < s.re} with hU
    have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
    have hUc : IsPreconnected U := (convex_halfSpace_re_gt _).isPreconnected
    have h2U : (2 : ℂ) ∈ U := by simp [hU]; linarith
    have hgA : AnalyticOnNhd ℂ g U := hg.analyticOnNhd hUo
    set Φ : ℂ → ℂ := fun z => deriv h z - g z * h z with hΦ
    have hΦA : AnalyticOnNhd ℂ Φ U := fun z hz => (hhA z).deriv.sub ((hgA z hz).mul (hhA z))
    have hΦ0 : Φ =ᶠ[nhds 2] 0 := by
      filter_upwards [ZetaContinuation.one_lt_re_mem_nhds_two] with z hz
      simp only [hΦ, Pi.zero_apply, hgeq z hz, key z hz, sub_self]
    have hEq := hΦA.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc h2U hΦ0
    intro s hz
    by_contra hlt
    push Not at hlt
    have hs : s ∈ U := hlt
    have hs1 : s ≠ 1 := by rintro rfl; exact riemannZeta_one_ne_zero hz
    have hρ : h s = 0 := ZetaContinuation.riemannZeta₁_eq_zero hs1 hz
    have hloc : deriv h =ᶠ[nhds s] h * g := by
      filter_upwards [hUo.mem_nhds hs] with z hz
      have := hEq hz
      simp only [hΦ, Pi.zero_apply, Pi.mul_apply] at this ⊢
      linear_combination this
    have hord := analyticOrderAt_congr hloc
    rw [analyticOrderAt_mul (hhA s) (hgA s hs)] at hord
    have hder := (hhA s).analyticOrderAt_deriv_add_one
    simp only [hρ, sub_zero] at hder
    have hfin : analyticOrderAt h s ≠ ⊤ := by
      refine (AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected (x := 1) (U := Set.univ)
        (fun z _ => hhA z) isPreconnected_univ trivial trivial ?_)
      rw [(hhA 1).analyticOrderAt_eq_zero.mpr (by simp [hh])]
      simp
    have hfin' : analyticOrderAt (deriv h) s ≠ ⊤ := by
      intro htop; rw [htop] at hder; simp at hder; exact hfin hder.symm
    have : analyticOrderAt (deriv h) s + 1 ≤ analyticOrderAt (deriv h) s := by
      calc analyticOrderAt (deriv h) s + 1 = analyticOrderAt h s := hder
        _ ≤ analyticOrderAt h s + analyticOrderAt g s := le_self_add
        _ = analyticOrderAt (deriv h) s := hord.symm
    exact absurd this (not_le.mpr (ENat.lt_add_one_iff hfin' |>.mpr le_rfl))

/-! ### Dirichlet series of μ and λ, every b -/

/-- For a(0) = 0 and b ≥ 0: A(N) = ∑_{n ≤ N} a(n) = O(N^{b+ε}) for every ε > 0 iff ∑ a(n)/n^σ converges for
every σ > b. -/
theorem bound_iff_series_converges_b (a : ℕ → ℝ) (h0 : a 0 = 0) {b : ℝ} (hb : 0 ≤ b) :
    (∀ ε : ℝ, 0 < ε → (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, a n) =O[atTop]
      fun N : ℕ => (N : ℝ) ^ (b + ε)) ↔
    ∀ σ : ℝ, b < σ → ∃ L : ℝ,
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, a n / (n : ℝ) ^ σ) atTop (𝓝 L) := by
  simp only [LiouvilleSeries.A_eq_icc a h0, LiouvilleSeries.S_eq_icc a h0]
  constructor
  · intro h σ hσ
    obtain ⟨C, hC⟩ := (h ((σ - b) / 2) (by linarith)).bound
    refine LiouvilleSeries.converges_of_bound a (θ := b + (σ - b) / 2) (C := C) (by linarith)
      (by linarith) ?_
    filter_upwards [hC] with n hn
    rwa [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hn
  · intro h ε hε
    obtain ⟨L, hL⟩ := h (b + ε) (by linarith)
    obtain ⟨B, hB⟩ := LiouvilleSeries.bound_of_converges a h0 (by linarith) hL
    refine IsBigO.of_bound B (Eventually.of_forall fun N => ?_)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ (b + ε))]
    exact hB N

/-- **Littlewood's series criterion for every real b.** ζ has no zero with Re s > b iff ∑ μ(n)/n^σ converges for
every σ > b. -/
theorem zeroFreeRight_iff_moebius_series_converges (b : ℝ) :
    ZeroFreeRight b ↔ ∀ σ : ℝ, b < σ → ∃ L : ℝ,
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) / (n : ℝ) ^ σ) atTop (𝓝 L) := by
  have key : ∀ b' : ℝ, 0 ≤ b' → (ZeroFreeRight b' ↔ ∀ σ : ℝ, b' < σ → ∃ L : ℝ,
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) / (n : ℝ) ^ σ) atTop (𝓝 L)) := by
    intro b' hb'
    rw [zeroFreeRight_iff_mertens_bound]
    simp_rw [UnifyArith.mertens_real_iff]
    exact bound_iff_series_converges_b (fun n => (μ n : ℝ)) (by simp) hb'
  refine ⟨fun h => (key b (by linarith [half_le_of_zeroFreeRight h])).1 h, fun h => ?_⟩
  exact zeroFreeRight_of_mono (fun _ _ hbb' h σ hσ => h σ (by linarith))
    (fun b' hb' _ h => (key b' hb').2 h) h

/-- **The Liouville series criterion for every real b.** ζ has no zero with Re s > b iff ∑ λ(n)/n^σ converges for
every σ > b. -/
theorem zeroFreeRight_iff_liouville_series_converges (b : ℝ) :
    ZeroFreeRight b ↔ ∀ σ : ℝ, b < σ → ∃ L : ℝ,
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n : ℝ) / (n : ℝ) ^ σ)
        atTop (𝓝 L) := by
  have key : ∀ b' : ℝ, 0 ≤ b' → (ZeroFreeRight b' ↔ ∀ σ : ℝ, b' < σ → ∃ L : ℝ,
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n : ℝ) / (n : ℝ) ^ σ)
        atTop (𝓝 L)) := by
    intro b' hb'
    rw [UnifyArith.zeroFreeRight_iff_liouville_bound]
    exact bound_iff_series_converges_b (fun n => (ArithmeticFunction.liouville n : ℝ)) (by simp) hb'
  refine ⟨fun h => (key b (by linarith [half_le_of_zeroFreeRight h])).1 h, fun h => ?_⟩
  exact zeroFreeRight_of_mono (fun _ _ hbb' h σ hσ => h σ (by linarith))
    (fun b' hb' _ h => (key b' hb').2 h) h

/-! ### m(N) = ∑_{n ≤ N} μ(n)/n, every b -/

open MoebiusSeries (M S S_eq icc_eq_range mertens_cast)
open MoebiusDivN (m m_eq term_le sum_Ico_telescope abel abs_rpow_succ_sub_le)

/-- If |M(n)| ≤ C n^θ eventually, with 0 ≤ θ < 1, then m(N) = O(N^{θ−1}) (`MoebiusDivN`'s argument with θ free). -/
theorem m_isBigO_of_mertens {θ C : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hC : ∀ᶠ n : ℕ in atTop, |M n| ≤ C * (n : ℝ) ^ θ) :
    m =O[atTop] fun N : ℕ => (N : ℝ) ^ (θ - 1) := by
  set a : ℝ := 1 - θ with ha
  have ha0 : 0 < a := by rw [ha]; linarith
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
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), m_eq,
    show θ - 1 = -a by rw [ha]; ring]
  exact hmain N hN

/-- If m(N) = O(N^{b−1+ε}) for every ε > 0, with b ≥ 0, then ∑ μ(n)/n^σ converges for every σ > b
(`MoebiusDivN.converges_of_isBigO` with b free). -/
theorem converges_of_m_isBigO {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ ε : ℝ, 0 < ε → m =O[atTop] fun N : ℕ => (N : ℝ) ^ (b - 1 + ε))
    {σ : ℝ} (hσ : b < σ) : ∃ L : ℝ,
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) / (n : ℝ) ^ σ) atTop (𝓝 L) := by
  set ε : ℝ := (σ - b) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  obtain ⟨K, hK⟩ := (h ε hε0).bound
  have hm : ∀ᶠ n : ℕ in atTop, |m n| ≤ K * (n : ℝ) ^ (b - 1 + ε) := by
    filter_upwards [hK] with n hn
    rwa [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hn
  set p : ℝ := 1 - σ with hp
  set w : ℕ → ℝ := fun k => (k : ℝ) ^ p with hw
  set g : ℕ → ℝ := fun n => m n * (w (n + 1) - w n) with hg
  have hA : ∀ n, ∑ k ∈ Finset.range (n + 1), (μ k : ℝ) / k = m n := fun n => by
    rw [m, icc_eq_range _ (by simp)]
  have hid : ∀ N, ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) / (n : ℝ) ^ σ =
      m N * w N - ∑ n ∈ Finset.range N, g n := by
    intro N
    rw [icc_eq_range _ (by simp)]
    have hterm : ∀ k ∈ Finset.range (N + 1),
        (μ k : ℝ) / (k : ℝ) ^ σ = (μ k : ℝ) / k * w k := by
      intro k _
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
        simp only [hw, hp]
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
      simp only [hg, hw, hc]
      rw [Real.norm_eq_abs, abs_mul]
      calc |m n| * |((n : ℝ) + 1) ^ p - (n : ℝ) ^ p|
          ≤ K * (n : ℝ) ^ (b - 1 + ε) * (|p| * (n : ℝ) ^ (p - 1)) :=
            mul_le_mul hn hd (abs_nonneg _) ((abs_nonneg _).trans hn)
        _ = K * |p| * ((n : ℝ) ^ (b - 1 + ε) * (n : ℝ) ^ (p - 1)) := by ring
        _ = K * |p| * (n : ℝ) ^ (-1 - ε) := by
            rw [← Real.rpow_add hn0]; congr 2; rw [hp, hε]; ring
  have hlim1 : Tendsto (fun N : ℕ => m N * w N) atTop (𝓝 0) := by
    have hg' : Tendsto (fun n : ℕ => K * (n : ℝ) ^ (-ε)) atTop (𝓝 0) := by
      have := ((tendsto_rpow_neg_atTop hε0).comp tendsto_natCast_atTop_atTop).const_mul K
      simpa using this
    refine squeeze_zero_norm' ?_ hg'
    filter_upwards [hm, eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    simp only [hw]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ p)]
    calc |m n| * (n : ℝ) ^ p ≤ K * (n : ℝ) ^ (b - 1 + ε) * (n : ℝ) ^ p :=
          mul_le_mul_of_nonneg_right hn (by positivity)
      _ = K * (n : ℝ) ^ (-ε) := by
          rw [mul_assoc, ← Real.rpow_add hn0]; congr 2; rw [hp, hε]; ring
  exact ⟨0 - ∑' n, g n, (hlim1.sub hsum.hasSum.tendsto_sum_nat).congr fun N => (hid N).symm⟩

/-- **∑_{n ≤ N} μ(n)/n = O(N^{b−1+ε}) for every ε > 0 iff ζ has no zero with Re s > b**, for every real b. -/
theorem zeroFreeRight_iff_sum_moebius_div_isBigO (b : ℝ) :
    ZeroFreeRight b ↔ ∀ ε : ℝ, 0 < ε →
      (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) / n) =O[atTop]
        fun N : ℕ => (N : ℝ) ^ (b - 1 + ε) := by
  constructor
  · intro h ε hε
    have hb := half_le_of_zeroFreeRight h
    rcases lt_or_ge b 1 with hb1 | hb1
    · -- θ = b + e < 1
      set e := min ε ((1 - b) / 2) with he
      have he0 : 0 < e := lt_min hε (by linarith)
      have heε : e ≤ ε := min_le_left _ _
      have he1 : e ≤ (1 - b) / 2 := min_le_right _ _
      obtain ⟨C, hC⟩ := ((zeroFreeRight_iff_mertens_bound b).1 h e he0).bound
      have hM : ∀ᶠ n : ℕ in atTop, |M n| ≤ C * (n : ℝ) ^ (b + e) := by
        filter_upwards [hC] with n hn
        rwa [mertens_cast, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_of_nonneg (by positivity)] at hn
      refine (m_isBigO_of_mertens (by linarith) (by linarith) hM).trans ?_
      refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    · -- m(N) → 0, so m is bounded and N^{b−1+ε} ≥ 1
      refine MoebiusSum.tendsto_sum_moebius_div.isBigO_one ℝ |>.trans ?_
      refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      rw [one_mul, norm_one, Real.norm_of_nonneg (by positivity)]
      exact Real.one_le_rpow hN1 (by linarith)
  · intro h
    refine zeroFreeRight_of_mono (X := fun b => ∀ ε : ℝ, 0 < ε →
      (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) / n) =O[atTop]
        fun N : ℕ => (N : ℝ) ^ (b - 1 + ε)) (fun b b' hbb' h ε hε => ?_)
      (fun b' hb' _ h => (zeroFreeRight_iff_moebius_series_converges b').2
        fun σ hσ => converges_of_m_isBigO hb' h hσ) h
    refine (h ε hε).trans (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)

end LeanClassics.UnifySeries
