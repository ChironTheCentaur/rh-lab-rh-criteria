/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/LiouvilleLSeries.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import LeanClassics.MoebiusLSeries
import LeanClassics.LiouvilleSeries

open Complex Filter Topology Asymptotics Set ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-!
# Liouville's series and ζ(2s)/ζ(s) on Re s > 1/2

`riemannHypothesis_iff_tendsto_liouville_series`: RH holds iff `∑_{n ≥ 1} λ(n)/n^s` converges to
`ζ(2s)/ζ(s)` for every `s` with `Re s > 1/2`, `s ≠ 1` (Mathlib's `liouville`, `riemannZeta`).

* `LSeries_liouville`: for `Re s > 1`, `∑ λ(n)/n^s = ζ(2s)/ζ(s)`, from `λ = q * μ`
  (`LiouvilleRH.liouville_eq`, q the indicator of the nonzero squares) and `∑ q(n)/n^s = ζ(2s)`.
* Under RH, `L(N) = ∑_{n ≤ N} λ(n) = O(N^θ)` for θ > 1/2 (`LiouvilleRH`), so Abel summation
  `S_s(N) = L(N)N^{−s} + ∑_{n<N} L(n)(n^{−s} − (n+1)^{−s})` converges to a function F holomorphic on
  Re s > 1/2 (as in `MoebiusLSeries`). `ζ₁(s)F(s) − (s − 1)ζ(2s)` vanishes on Re s > 1, hence on
  Re s > 1/2, which gives F = ζ(2s)/ζ(s) there (s ≠ 1; ζ has no zeros there under RH).
* Conversely, convergence at real σ ∈ (1/2, 1) gives `L(N) = O(N^σ)` (`LiouvilleSeries`), and
  `LiouvilleRH` gives RH.
-/

noncomputable section

namespace LeanClassics.LiouvilleLSeries

open LeanClassics.LiouvilleRH (q)

/-! ### The L-series for Re s > 1 -/

lemma liouville_zero : liouville 0 = 0 := by simp

lemma q_sq {e : ℕ} (he : e ≠ 0) : q (e ^ 2) = 1 := by
  have hmul : q.IsMultiplicative := isMultiplicative_liouville.mul isMultiplicative_zeta.natCast
  rw [IsMultiplicative.multiplicative_factorization q hmul (pow_ne_zero 2 he), Finsupp.prod]
  refine Finset.prod_eq_one fun p hp => ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
  rw [LiouvilleRH.q_prime_pow hpp, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    if_pos (even_two_mul _)]

lemma lseriesSummable_of_abs_le_one {f : ℕ → ℤ} (hf : ∀ n, |f n| ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (f n : ℂ)) s := by
  refine LSeriesSummable_of_le_const_mul_rpow (x := 1) hs ⟨1, fun n _ => ?_⟩
  rw [sub_self, Real.rpow_zero, mul_one, Complex.norm_intCast]
  exact_mod_cast hf n

lemma LSeries_q {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (q n : ℂ)) s = riemannZeta (2 * s) := by
  have h2s : 1 < (2 * s).re := by simp; linarith
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow h2s, LSeries]
  have hinj : Function.Injective fun e : ℕ => (e + 1) ^ 2 := by
    intro a b h
    have := Nat.pow_left_injective (by norm_num : 2 ≠ 0) h
    simpa using this
  rw [← hinj.tsum_eq]
  · refine tsum_congr fun e => ?_
    rw [LSeries.term_of_ne_zero (by positivity), q_sq (Nat.succ_ne_zero e)]
    push_cast
    have he : ((e : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero e
    rw [sq, show ((e : ℂ) + 1) = ((e + 1 : ℕ) : ℂ) by push_cast; rfl,
      Complex.natCast_mul_natCast_cpow, ← Complex.cpow_add _ _ (by exact_mod_cast Nat.succ_ne_zero e),
      two_mul]
  · intro n hn
    rw [Function.mem_support] at hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp at hn
    rw [LSeries.term_of_ne_zero hn0] at hn
    have hq : q n ≠ 0 := by
      intro h; apply hn; simp [h]
    obtain ⟨e, rfl⟩ := (LiouvilleRH.q_support n).2 hq
    have he : e ≠ 0 := by rintro rfl; simp at hn0
    exact ⟨e - 1, by simp only; rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 he)]⟩

lemma LSeries_moebius {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (μ n : ℂ)) s = (riemannZeta s)⁻¹ := by
  have h1 := LSeries_zeta_mul_Lseries_moebius hs
  rw [LSeries_zeta_eq_riemannZeta hs] at h1
  exact (eq_inv_of_mul_eq_one_right h1)

lemma LSeries_liouville {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (liouville n : ℂ)) s = riemannZeta (2 * s) / riemannZeta s := by
  have e : (fun n => (liouville n : ℂ)) =
      ⇑((q : ArithmeticFunction ℂ) * (μ : ArithmeticFunction ℂ)) := by
    funext n; rw [← intCoe_mul, ← LiouvilleRH.liouville_eq, intCoe_apply]
  have hq : LSeriesSummable ⇑(q : ArithmeticFunction ℂ) s := by
    have := lseriesSummable_of_abs_le_one (f := q) (fun n => (LiouvilleRH.q_support n).1) hs
    convert this using 1; funext n; rw [intCoe_apply]
  have hm : LSeriesSummable ⇑(μ : ArithmeticFunction ℂ) s := by
    have := lseriesSummable_of_abs_le_one (f := μ) (fun n => abs_moebius_le_one) hs
    convert this using 1; funext n; rw [intCoe_apply]
  rw [e, LSeries_mul' hq hm]
  have e1 : ⇑(q : ArithmeticFunction ℂ) = fun n => (q n : ℂ) := by funext n; rw [intCoe_apply]
  have e2 : ⇑(μ : ArithmeticFunction ℂ) = fun n => (μ n : ℂ) := by funext n; rw [intCoe_apply]
  rw [e1, e2, LSeries_q hs, LSeries_moebius hs, div_eq_mul_inv]

/-! ### Abel summation and the continuation -/

/-- L(N) = ∑_{k ≤ N} λ(k). -/
def Lr (N : ℕ) : ℝ := ∑ k ∈ Finset.range (N + 1), (liouville k : ℝ)

/-- L(N) in ℂ. -/
def Lc (N : ℕ) : ℂ := ∑ k ∈ Finset.range (N + 1), (liouville k : ℂ)

/-- S_s(N) = ∑_{k ≤ N} λ(k) k^{−s}. -/
def Sc (s : ℂ) (N : ℕ) : ℂ := ∑ k ∈ Finset.range (N + 1), (liouville k : ℂ) * (k : ℂ) ^ (-s)

/-- The Abel-summed terms L(n)(n^{−s} − (n+1)^{−s}). -/
def T (n : ℕ) (s : ℂ) : ℂ := Lc n * ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s))

/-- Their sum. -/
def F (s : ℂ) : ℂ := ∑' n : ℕ, T n s

lemma Lr_eq_icc (N : ℕ) : ∑ k ∈ Finset.Icc 1 N, (liouville k : ℝ) = Lr N :=
  MoebiusSeries.icc_eq_range (fun k => (liouville k : ℝ)) (by simp) N

lemma norm_Lc (N : ℕ) : ‖Lc N‖ = |Lr N| := by
  rw [show Lc N = (Lr N : ℂ) by simp [Lc, Lr], Complex.norm_real, Real.norm_eq_abs]

lemma abs_Lr_le (N : ℕ) : |Lr N| ≤ N := by
  rw [← Lr_eq_icc]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k ∈ Finset.Icc 1 N, |(liouville k : ℝ)| ≤ ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) :=
        Finset.sum_le_sum fun k hk => by
          have hk0 : k ≠ 0 := by simp at hk; omega
          rw [liouville_apply hk0]; push_cast; simp
    _ = N := by simp

lemma icc_eq_Sc (s : ℂ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (liouville n : ℂ) / (n : ℂ) ^ s = Sc s N := by
  simp only [Sc]
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega),
    Finset.Ico_add_one_right_eq_Icc]
  simp [Complex.cpow_neg, div_eq_mul_inv]

lemma Sc_eq (s : ℂ) (N : ℕ) : Sc s N = Lc N * (N : ℂ) ^ (-s) + ∑ n ∈ Finset.range N, T n s := by
  induction N with
  | zero => simp [Sc, Lc]
  | succ N ih =>
    have hS : Sc s (N + 1) = Sc s N + (liouville (N + 1) : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (-s) := by
      simp only [Sc]; rw [Finset.sum_range_succ _ (N + 1)]
    have hM : Lc (N + 1) = Lc N + (liouville (N + 1) : ℂ) := by
      simp only [Lc]; rw [Finset.sum_range_succ _ (N + 1)]
    rw [hS, hM, Finset.sum_range_succ,
      show T N s = Lc N * ((N : ℂ) ^ (-s) - ((N + 1 : ℕ) : ℂ) ^ (-s)) from rfl]
    linear_combination ih

lemma norm_T_le (n : ℕ) {s : ℂ} (hs0 : s ≠ 0) (hσ : -1 ≤ s.re) :
    ‖T n s‖ ≤ |Lr n| * (‖s‖ * (n : ℝ) ^ (-s.re - 1)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [T, Lc, Lr]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have := MoebiusLSeries.cpow_neg_sub_le hn0 hs0 hσ
  push_cast at this
  rw [T, norm_mul, norm_Lc]
  push_cast
  exact mul_le_mul_of_nonneg_left this (abs_nonneg _)

lemma T_bound {σ₀ R : ℝ} (hσ₀ : 0 < σ₀) (n : ℕ) {s : ℂ}
    (hs : s ∈ {z : ℂ | σ₀ < z.re ∧ ‖z‖ < R}) :
    ‖T n s‖ ≤ |Lr n| * (R * (n : ℝ) ^ (-σ₀ - 1)) := by
  obtain ⟨hre, hR⟩ := hs
  have hs0 : s ≠ 0 := fun h => by simp [h] at hre; linarith
  refine (norm_T_le n hs0 (by linarith)).trans ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Lr]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact mul_le_mul_of_nonneg_left (mul_le_mul hR.le
    (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) (by positivity)
    ((norm_nonneg _).trans hR.le)) (abs_nonneg _)

lemma T_differentiable (n : ℕ) : Differentiable ℂ (T n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : T 0 = fun _ => 0 := by funext s; simp [T, Lc]
    rw [this]; exact differentiable_const _
  intro s
  have h1 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h2 : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  exact (differentiableAt_const _).mul ((differentiableAt_id.neg.const_cpow (Or.inl h1)).sub
    (differentiableAt_id.neg.const_cpow (Or.inl h2)))

lemma liouville_eventually (hRH : RiemannHypothesis) {θ : ℝ} (hθ : 1 / 2 < θ) :
    ∃ C, ∀ᶠ n : ℕ in atTop, |Lr n| ≤ C * (n : ℝ) ^ θ := by
  obtain ⟨C, hC⟩ :=
    (LiouvilleRH.riemannHypothesis_iff_liouville_bound.1 hRH (θ - 1 / 2) (by linarith)).bound
  refine ⟨C, ?_⟩
  filter_upwards [hC] with n hn
  rwa [Lr_eq_icc, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity),
    show (1 : ℝ) / 2 + (θ - 1 / 2) = θ by ring] at hn

lemma summable_u (hRH : RiemannHypothesis) {σ₀ : ℝ} (h : 1 / 2 < σ₀) (R : ℝ) :
    Summable (fun n : ℕ => |Lr n| * (R * (n : ℝ) ^ (-σ₀ - 1))) := by
  obtain ⟨C, hC⟩ := liouville_eventually hRH (θ := (σ₀ + 1 / 2) / 2) (by linarith)
  refine Summable.of_norm_bounded_eventually
    (g := fun n : ℕ => |C| * |R| * (n : ℝ) ^ ((σ₀ + 1 / 2) / 2 + (-σ₀ - 1))) ?_ ?_
  · exact (Real.summable_nat_rpow.2 (by linarith)).mul_left _
  · rw [Nat.cofinite_eq_atTop]
    filter_upwards [hC, eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hp : (0 : ℝ) ≤ (n : ℝ) ^ (-σ₀ - 1) := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_mul, abs_of_nonneg hp, Real.rpow_add hn0]
    have hn' : |Lr n| ≤ |C| * (n : ℝ) ^ ((σ₀ + 1 / 2) / 2) :=
      hn.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    calc |Lr n| * (|R| * (n : ℝ) ^ (-σ₀ - 1))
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
  obtain ⟨C, hC⟩ := liouville_eventually hRH (θ := (s.re + 1 / 2) / 2) (by linarith)
  have hsum : Summable (fun n => T n s) :=
    Summable.of_norm_bounded (summable_u hRH (σ₀ := (s.re + 1 / 2) / 2) (by linarith) (‖s‖ + 1))
      fun n => T_bound (by linarith) n ⟨by linarith, by linarith⟩
  have hlim1 : Tendsto (fun N : ℕ => Lc N * (N : ℂ) ^ (-s)) atTop (𝓝 0) := by
    have hg : Tendsto (fun n : ℕ => C * (n : ℝ) ^ (-(s.re - (s.re + 1 / 2) / 2))) atTop (𝓝 0) := by
      have := ((tendsto_rpow_neg_atTop (by linarith : 0 < s.re - (s.re + 1 / 2) / 2)).comp
        tendsto_natCast_atTop_atTop).const_mul C
      simpa using this
    refine squeeze_zero_norm' ?_ hg
    filter_upwards [hC, eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    rw [norm_mul, norm_Lc, Complex.norm_natCast_cpow_of_pos hn1, Complex.neg_re]
    calc |Lr n| * (n : ℝ) ^ (-s.re) ≤ C * (n : ℝ) ^ ((s.re + 1 / 2) / 2) * (n : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right hn (by positivity)
      _ = C * (n : ℝ) ^ (-(s.re - (s.re + 1 / 2) / 2)) := by
          rw [mul_assoc, ← Real.rpow_add hn0]; congr 2; ring
  have := hlim1.add hsum.hasSum.tendsto_sum_nat
  rw [zero_add] at this
  exact this.congr fun N => (Sc_eq s N).symm

lemma tendsto_Sc_of_one_lt {s : ℂ} (hs : 1 < s.re) :
    Tendsto (Sc s) atTop (𝓝 (riemannZeta (2 * s) / riemannZeta s)) := by
  have hsum := lseriesSummable_of_abs_le_one (f := liouville) (fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [liouville_apply hn]; simp) hs
  rw [← LSeries_liouville hs]
  have := (hsum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  refine this.congr fun N => ?_
  simp only [Function.comp, Sc]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  rw [LSeries.term_of_ne_zero hk, Complex.cpow_neg, div_eq_mul_inv]

lemma F_eq (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    F s = riemannZeta (2 * s) / riemannZeta s := by
  set U : Set ℂ := {z | 1 / 2 < z.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt _).isPreconnected
  have hz2 : ∀ z ∈ U, DifferentiableAt ℂ (fun z : ℂ => riemannZeta (2 * z)) z := by
    intro z hz
    have hz' : 1 / 2 < z.re := hz
    have h2 : 2 * z ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    exact (differentiableAt_riemannZeta h2).comp z (differentiableAt_id.const_mul 2)
  set Φ : ℂ → ℂ := fun z => riemannZeta₁ z * F z - (z - 1) * riemannZeta (2 * z) with hΦ
  have hΦd : DifferentiableOn ℂ Φ U := fun z hz =>
    (((differentiable_riemannZeta₁ z).differentiableWithinAt.mul (F_differentiableOn hRH z hz)).sub
      ((differentiableAt_id.sub_const 1).mul (hz2 z hz)).differentiableWithinAt)
  have hV : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have hΦ0 : Φ =ᶠ[𝓝 (2 : ℂ)] 0 := by
    filter_upwards [hV] with z hz
    have hz1 : 1 < z.re := hz
    have hz1' : z ≠ 1 := by rintro rfl; simp at hz1
    have hne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1'
    have hζ := riemannZeta_ne_zero_of_one_lt_re hz1
    have hF : F z = riemannZeta (2 * z) / riemannZeta z :=
      tendsto_nhds_unique (tendsto_Sc hRH (by linarith)) (tendsto_Sc_of_one_lt hz1)
    have hζ1 := riemannZeta_eq_inv_sub_mul hz1'
    have hζ1' : riemannZeta₁ z = (z - 1) * riemannZeta z := by
      rw [hζ1]; field_simp
    simp only [hΦ, Pi.zero_apply, hF, hζ1']
    field_simp
    ring
  have hEq := (hΦd.analyticOnNhd hUo).eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc
    (show (2 : ℂ) ∈ U by show (1 : ℝ) / 2 < (2 : ℂ).re; norm_num) hΦ0
  have hval := hEq (show s ∈ U from hs)
  have hζs : riemannZeta s ≠ 0 := by
    intro h
    rcases lt_or_ge s.re 1 with h1 | h1
    · have := hRH s h (fun ⟨n, hn⟩ => by
        rw [hn] at hs; simp at hs; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]) hs1
      linarith
    · exact riemannZeta_ne_zero_of_one_le_re h1 h
  have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hζ1' : riemannZeta₁ s = (s - 1) * riemannZeta s := by
    rw [riemannZeta_eq_inv_sub_mul hs1]; field_simp
  simp only [hΦ, Pi.zero_apply, hζ1'] at hval
  rw [eq_div_iff hζs]
  have : (s - 1) * (F s * riemannZeta s - riemannZeta (2 * s)) = 0 := by linear_combination hval
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hne
  · linear_combination h

/-- Under RH, `∑_{n ≥ 1} λ(n)/n^s = ζ(2s)/ζ(s)` for `Re s > 1/2`, `s ≠ 1`. -/
theorem tendsto_liouville_series_of_riemannHypothesis (hRH : RiemannHypothesis) {s : ℂ}
    (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (liouville n : ℂ) / (n : ℂ) ^ s) atTop
      (𝓝 (riemannZeta (2 * s) / riemannZeta s)) := by
  simp only [icc_eq_Sc]
  rw [← F_eq hRH hs hs1]
  exact tendsto_Sc hRH hs

/-- **RH ⇔ `∑_{n ≥ 1} λ(n)/n^s = ζ(2s)/ζ(s)` for every `s` with `Re s > 1/2`, `s ≠ 1`.** -/
theorem riemannHypothesis_iff_tendsto_liouville_series :
    RiemannHypothesis ↔ ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 →
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (liouville n : ℂ) / (n : ℂ) ^ s) atTop
        (𝓝 (riemannZeta (2 * s) / riemannZeta s)) := by
  refine ⟨fun hRH s hs hs1 => tendsto_liouville_series_of_riemannHypothesis hRH hs hs1,
    fun h => ?_⟩
  rw [LiouvilleRH.riemannHypothesis_iff_liouville_bound]
  intro ε hε
  set σ := (1 : ℝ) / 2 + min ε (1 / 4) with hσ
  have hσ1 : 1 / 2 < σ := by rw [hσ]; have := lt_min hε (by norm_num : (0 : ℝ) < 1 / 4); linarith
  have hσ2 : σ < 1 := by rw [hσ]; have := min_le_right ε (1 / 4); linarith
  have hσε : σ ≤ 1 / 2 + ε := by rw [hσ]; have := min_le_left ε (1 / 4); linarith
  have hc := h (σ : ℂ) (by simpa using hσ1) (fun h1 => by
    have := congrArg Complex.re h1; simp at this; linarith)
  -- real parts converge
  have hre := (Complex.continuous_re.tendsto _).comp hc
  have hS : ∀ N : ℕ, (Complex.re ∘ fun N : ℕ => ∑ n ∈ Finset.Icc 1 N,
      (liouville n : ℂ) / (n : ℂ) ^ (σ : ℂ)) N =
      LiouvilleSeries.S (fun n => (liouville n : ℝ)) σ N := by
    intro N
    rw [← LiouvilleSeries.S_eq_icc _ (by simp)]
    simp only [Function.comp, Complex.re_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : (0 : ℝ) < n := by simp at hn; exact_mod_cast hn.1
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow hn0.le, ← Complex.ofReal_intCast,
      ← Complex.ofReal_div, Complex.ofReal_re]
  have hconv : Tendsto (LiouvilleSeries.S (fun n => (liouville n : ℝ)) σ) atTop _ :=
    hre.congr hS
  obtain ⟨B, hB⟩ := LiouvilleSeries.bound_of_converges (fun n => (liouville n : ℝ)) (by simp)
    (by linarith) hconv
  refine IsBigO.of_bound (max B 0) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity),
    LiouvilleSeries.A_eq_icc _ (by simp)]
  refine (hB N).trans ((mul_le_mul_of_nonneg_right (le_max_left B 0) (by positivity)).trans ?_)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 hσε) (le_max_right _ _)

end LeanClassics.LiouvilleLSeries
