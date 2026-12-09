/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/MoebiusLSeries.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
Littlewood (1912): under RH, ∑_{n ≥ 1} μ(n)/n^s converges to 1/ζ(s) for every s with
Re s > 1/2, s ≠ 1; conversely this convergence implies RH. (At s = 1 the series converges to 0,
von Mangoldt's theorem `MoebiusSum`, while Mathlib's `riemannZeta 1` is a finite junk value.)

Proof. Abel summation gives S_s(N) = M(N)N^{−s} + ∑_{n<N} M(n)(n^{−s} − (n+1)^{−s}). Under RH,
|M(n)| ≤ Cn^θ for any θ > 1/2 (`MertensRH`), and |n^{−s} − (n+1)^{−s}| ≤ |s| n^{−Re s − 1} (mean
value bound), so on {σ₀ < Re s, |s| < R} the terms are bounded by a summable sequence independent of
s. Hence F(s) = ∑ M(n)(n^{−s} − (n+1)^{−s}) is holomorphic on Re s > 1/2 (Weierstrass), S_s(N) → F(s)
there, and F = 1/ζ on Re s > 1 (absolute convergence). The identity theorem gives F = (s − 1)/ζ₁(s)
= 1/ζ(s) on Re s > 1/2, s ≠ 1. The converse is `MoebiusSeries` (real σ, with σ = 1 from `MoebiusSum`).
-/
import LeanClassics.MoebiusSeries
import LeanClassics.MoebiusSum

open Complex Filter Topology Asymptotics Set
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace LeanClassics.MoebiusLSeries

open LeanClassics.MoebiusSeries (M)

/-- M(N) in ℂ. -/
def Mc (N : ℕ) : ℂ := ∑ k ∈ Finset.range (N + 1), (μ k : ℂ)

/-- S_s(N) = ∑_{k ≤ N} μ(k) k^{−s}. -/
def Sc (s : ℂ) (N : ℕ) : ℂ := ∑ k ∈ Finset.range (N + 1), (μ k : ℂ) * (k : ℂ) ^ (-s)

/-- The Abel-summed terms M(n)(n^{−s} − (n+1)^{−s}). -/
def T (n : ℕ) (s : ℂ) : ℂ := Mc n * ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s))

/-- Their sum. -/
def F (s : ℂ) : ℂ := ∑' n : ℕ, T n s

lemma Mc_eq (N : ℕ) : Mc N = (M N : ℂ) := by simp [Mc, M]

lemma norm_Mc (N : ℕ) : ‖Mc N‖ = |M N| := by rw [Mc_eq, Complex.norm_real, Real.norm_eq_abs]

lemma icc_eq_Sc (s : ℂ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (μ n : ℂ) / (n : ℂ) ^ s = Sc s N := by
  simp only [Sc]
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega),
    Finset.Ico_add_one_right_eq_Icc]
  simp [Complex.cpow_neg, div_eq_mul_inv]

lemma Sc_eq (s : ℂ) (N : ℕ) : Sc s N = Mc N * (N : ℂ) ^ (-s) + ∑ n ∈ Finset.range N, T n s := by
  induction N with
  | zero => simp [Sc, Mc]
  | succ N ih =>
    have hS : Sc s (N + 1) = Sc s N + (μ (N + 1) : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (-s) := by
      simp only [Sc]; rw [Finset.sum_range_succ _ (N + 1)]
    have hM : Mc (N + 1) = Mc N + (μ (N + 1) : ℂ) := by
      simp only [Mc]; rw [Finset.sum_range_succ _ (N + 1)]
    rw [hS, hM, Finset.sum_range_succ,
      show T N s = Mc N * ((N : ℂ) ^ (-s) - ((N + 1 : ℕ) : ℂ) ^ (-s)) from rfl]
    linear_combination ih

/-- |x^{−s} − (x+1)^{−s}| ≤ |s| x^{−Re s − 1}. -/
lemma cpow_neg_sub_le {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : s ≠ 0) (hσ : -1 ≤ s.re) :
    ‖(x : ℂ) ^ (-s) - ((x + 1 : ℝ) : ℂ) ^ (-s)‖ ≤ ‖s‖ * x ^ (-s.re - 1) := by
  have key := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun y : ℝ => (y : ℂ) ^ (-s))
    (f' := fun y : ℝ => -s * (y : ℂ) ^ (-s - 1)) (a := x) (b := x + 1)
    (C := ‖s‖ * x ^ (-s.re - 1))
    (fun y hy => (hasDerivAt_ofReal_cpow_const
      (show (0 : ℝ) < y by linarith [hy.1]).ne' (neg_ne_zero.2 hs)).hasDerivWithinAt)
    (fun y hy => ?_) (x + 1) ⟨by linarith, le_rfl⟩
  · rw [norm_sub_rev]; simpa using key
  · have hy0 : 0 < y := by linarith [hy.1]
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hy0,
      show (-s - 1).re = -s.re - 1 by simp]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx hy.1 (by linarith))
      (norm_nonneg _)

lemma norm_T_le (n : ℕ) {s : ℂ} (hs0 : s ≠ 0) (hσ : -1 ≤ s.re) :
    ‖T n s‖ ≤ |M n| * (‖s‖ * (n : ℝ) ^ (-s.re - 1)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [T, Mc, M]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have := cpow_neg_sub_le hn0 hs0 hσ
  push_cast at this
  rw [T, norm_mul, norm_Mc]
  push_cast
  exact mul_le_mul_of_nonneg_left this (abs_nonneg _)

lemma T_bound {σ₀ R : ℝ} (hσ₀ : 0 < σ₀) (n : ℕ) {s : ℂ}
    (hs : s ∈ {z : ℂ | σ₀ < z.re ∧ ‖z‖ < R}) :
    ‖T n s‖ ≤ |M n| * (R * (n : ℝ) ^ (-σ₀ - 1)) := by
  obtain ⟨hre, hR⟩ := hs
  have hs0 : s ≠ 0 := fun h => by simp [h] at hre; linarith
  refine (norm_T_le n hs0 (by linarith)).trans ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [M]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact mul_le_mul_of_nonneg_left (mul_le_mul hR.le
    (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) (by positivity)
    ((norm_nonneg _).trans hR.le)) (abs_nonneg _)

lemma T_differentiable (n : ℕ) : Differentiable ℂ (T n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : T 0 = fun _ => 0 := by funext s; simp [T, Mc]
    rw [this]; exact differentiable_const _
  intro s
  have h1 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h2 : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  exact (differentiableAt_const _).mul ((differentiableAt_id.neg.const_cpow (Or.inl h1)).sub
    (differentiableAt_id.neg.const_cpow (Or.inl h2)))

lemma mertens_eventually (hRH : RiemannHypothesis) {θ : ℝ} (hθ : 1 / 2 < θ) :
    ∃ C, ∀ᶠ n : ℕ in atTop, |M n| ≤ C * (n : ℝ) ^ θ := by
  obtain ⟨C, hC⟩ :=
    (MertensRH.mertens_bound_of_riemannHypothesis hRH (θ - 1 / 2) (by linarith)).bound
  refine ⟨C, ?_⟩
  filter_upwards [hC] with n hn
  rwa [MoebiusSeries.mertens_cast, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg (by positivity), show (1 : ℝ) / 2 + (θ - 1 / 2) = θ by ring] at hn

lemma summable_u (hRH : RiemannHypothesis) {σ₀ : ℝ} (h : 1 / 2 < σ₀) (R : ℝ) :
    Summable (fun n : ℕ => |M n| * (R * (n : ℝ) ^ (-σ₀ - 1))) := by
  obtain ⟨C, hC⟩ := mertens_eventually hRH (θ := (σ₀ + 1 / 2) / 2) (by linarith)
  refine Summable.of_norm_bounded_eventually
    (g := fun n : ℕ => |C| * |R| * (n : ℝ) ^ ((σ₀ + 1 / 2) / 2 + (-σ₀ - 1))) ?_ ?_
  · exact (Real.summable_nat_rpow.2 (by linarith)).mul_left _
  · rw [Nat.cofinite_eq_atTop]
    filter_upwards [hC, eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hp : (0 : ℝ) ≤ (n : ℝ) ^ (-σ₀ - 1) := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_mul, abs_of_nonneg hp, Real.rpow_add hn0]
    have hn' : |M n| ≤ |C| * (n : ℝ) ^ ((σ₀ + 1 / 2) / 2) :=
      hn.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    calc |M n| * (|R| * (n : ℝ) ^ (-σ₀ - 1))
        ≤ |C| * (n : ℝ) ^ ((σ₀ + 1 / 2) / 2) * (|R| * (n : ℝ) ^ (-σ₀ - 1)) :=
          mul_le_mul_of_nonneg_right hn' (by positivity)
      _ = _ := by ring

lemma F_differentiableOn (hRH : RiemannHypothesis) :
    DifferentiableOn ℂ F {s : ℂ | 1 / 2 < s.re} := by
  intro s hs
  have hs' : 1 / 2 < s.re := hs
  obtain ⟨σ₀, hσ₀1, hσ₀2⟩ : ∃ σ₀ : ℝ, 1 / 2 < σ₀ ∧ σ₀ < s.re :=
    ⟨(1 / 2 + s.re) / 2, by linarith, by linarith⟩
  have hV : IsOpen {z : ℂ | σ₀ < z.re ∧ ‖z‖ < ‖s‖ + 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)
  have hsV : s ∈ {z : ℂ | σ₀ < z.re ∧ ‖z‖ < ‖s‖ + 1} := ⟨hσ₀2, by linarith⟩
  have hd : DifferentiableOn ℂ (fun w : ℂ => ∑' n : ℕ, T n w)
      {z : ℂ | σ₀ < z.re ∧ ‖z‖ < ‖s‖ + 1} :=
    differentiableOn_tsum_of_summable_norm (summable_u hRH hσ₀1 (‖s‖ + 1))
      (fun n => (T_differentiable n).differentiableOn) hV
      (fun n z hz => T_bound (by linarith) n hz)
  exact (hd.differentiableAt (hV.mem_nhds hsV)).differentiableWithinAt

lemma tendsto_Sc (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) :
    Tendsto (Sc s) atTop (𝓝 (F s)) := by
  obtain ⟨C, hC⟩ := mertens_eventually hRH (θ := (s.re + 1 / 2) / 2) (by linarith)
  have hsum : Summable (fun n => T n s) :=
    Summable.of_norm_bounded (summable_u hRH (σ₀ := (s.re + 1 / 2) / 2) (by linarith) (‖s‖ + 1))
      fun n => T_bound (by linarith) n ⟨by linarith, by linarith⟩
  have hlim1 : Tendsto (fun N : ℕ => Mc N * (N : ℂ) ^ (-s)) atTop (𝓝 0) := by
    have hg : Tendsto (fun n : ℕ => C * (n : ℝ) ^ (-(s.re - (s.re + 1 / 2) / 2))) atTop (𝓝 0) := by
      have := ((tendsto_rpow_neg_atTop (by linarith : 0 < s.re - (s.re + 1 / 2) / 2)).comp
        tendsto_natCast_atTop_atTop).const_mul C
      simpa using this
    refine squeeze_zero_norm' ?_ hg
    filter_upwards [hC, eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    rw [norm_mul, norm_Mc, Complex.norm_natCast_cpow_of_pos hn1, Complex.neg_re]
    calc |M n| * (n : ℝ) ^ (-s.re) ≤ C * (n : ℝ) ^ ((s.re + 1 / 2) / 2) * (n : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right hn (by positivity)
      _ = C * (n : ℝ) ^ (-(s.re - (s.re + 1 / 2) / 2)) := by
          rw [mul_assoc, ← Real.rpow_add hn0]; congr 2; ring
  have := hlim1.add hsum.hasSum.tendsto_sum_nat
  rw [zero_add] at this
  exact this.congr fun N => (Sc_eq s N).symm

lemma tendsto_Sc_inv_zeta {s : ℂ} (hs : 1 < s.re) :
    Tendsto (Sc s) atTop (𝓝 (riemannZeta s)⁻¹) := by
  have hsum : Summable (fun n : ℕ => (μ n : ℂ) / (n : ℂ) ^ s) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => (n : ℝ) ^ (-s.re))
      (Real.summable_nat_rpow.2 (by linarith)) fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [ArithmeticFunction.map_zero, Int.cast_zero, zero_div, norm_zero]
      positivity
    rw [norm_div, Complex.norm_natCast_cpow_of_pos hn, Real.rpow_neg (Nat.cast_nonneg _),
      div_eq_mul_inv]
    have : ‖(μ n : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    exact mul_le_of_le_one_left (by positivity) this
  rw [MertensRH.inv_zeta_eq_tsum hs]
  have := (hsum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  refine this.congr fun N => ?_
  simp only [Function.comp, Sc]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.cpow_neg, div_eq_mul_inv]

lemma F_eq (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    F s = (riemannZeta s)⁻¹ := by
  have hopen : IsOpen {z : ℂ | 1 / 2 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hU : IsPreconnected {z : ℂ | 1 / 2 < z.re} := (convex_halfSpace_re_gt (1 / 2)).isPreconnected
  have hFa : AnalyticOnNhd ℂ F {z : ℂ | 1 / 2 < z.re} :=
    (F_differentiableOn hRH).analyticOnNhd hopen
  have hGd : DifferentiableOn ℂ MertensRH.G {z : ℂ | 1 / 2 < z.re} :=
    fun z hz => (MertensRH.G_differentiableAt hRH hz).differentiableWithinAt
  have hGa : AnalyticOnNhd ℂ MertensRH.G {z : ℂ | 1 / 2 < z.re} := hGd.analyticOnNhd hopen
  have h2 : (2 : ℂ) ∈ {z : ℂ | 1 / 2 < z.re} := by
    show (1 : ℝ) / 2 < (2 : ℂ).re
    norm_num
  have hev : F =ᶠ[𝓝 (2 : ℂ)] MertensRH.G := by
    have hopen1 : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have h21 : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by
      show (1 : ℝ) < (2 : ℂ).re
      norm_num
    filter_upwards [hopen1.mem_nhds h21] with z hz
    have hz' : 1 < z.re := hz
    have hz1 : z ≠ 1 := by rintro rfl; simp at hz'
    rw [MertensRH.G_eq hz1]
    exact tendsto_nhds_unique (tendsto_Sc hRH (by linarith)) (tendsto_Sc_inv_zeta hz')
  rw [hFa.eqOn_of_preconnected_of_eventuallyEq hGa hU h2 hev hs, MertensRH.G_eq hs1]

/-- **Littlewood (1912).** Under RH, `∑_{n ≥ 1} μ(n)/n^s = 1/ζ(s)` for `Re s > 1/2`, `s ≠ 1`. -/
theorem tendsto_moebius_series_of_riemannHypothesis (hRH : RiemannHypothesis) {s : ℂ}
    (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (μ n : ℂ) / (n : ℂ) ^ s) atTop
      (𝓝 (riemannZeta s)⁻¹) := by
  simp only [icc_eq_Sc]
  rw [← F_eq hRH hs hs1]
  exact tendsto_Sc hRH hs

/-- **Littlewood (1912), both ways.** RH holds iff `∑_{n ≥ 1} μ(n)/n^s` converges to `1/ζ(s)` for
every `s` with `Re s > 1/2`, `s ≠ 1`. -/
theorem riemannHypothesis_iff_tendsto_moebius_series :
    RiemannHypothesis ↔ ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 →
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (μ n : ℂ) / (n : ℂ) ^ s) atTop
        (𝓝 (riemannZeta s)⁻¹) := by
  refine ⟨fun hRH s hs hs1 => tendsto_moebius_series_of_riemannHypothesis hRH hs hs1, fun h => ?_⟩
  refine MoebiusSeries.riemannHypothesis_iff_moebius_series_converges.2 fun σ hσ => ?_
  by_cases hσ1 : σ = 1
  · subst hσ1
    exact ⟨0, by simpa [Real.rpow_one] using MoebiusSum.tendsto_sum_moebius_div⟩
  · have hT := h σ (by simpa using hσ) (by exact_mod_cast hσ1)
    refine ⟨((riemannZeta σ)⁻¹).re, ((Complex.continuous_re.tendsto _).comp hT).congr fun N => ?_⟩
    have hcast : ∑ n ∈ Finset.Icc 1 N, (μ n : ℂ) / (n : ℂ) ^ (σ : ℂ) =
        ((∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) / (n : ℝ) ^ σ : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Complex.ofReal_cpow (Nat.cast_nonneg n)]
      push_cast
      rfl
    simp only [Function.comp, hcast, Complex.ofReal_re]

end LeanClassics.MoebiusLSeries
