/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/Polya.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import LeanClassics.LandauNonneg
import LeanClassics.LiouvilleLSeries
import LeanClassics.ZetaContinuation
import LeanClassics.RealZeros

open Complex Filter Topology LSeries
open ArithmeticFunction (liouville)

/-!
# Pólya's conjecture implies RH

* `riemannHypothesis_of_polya`: if `L(N) = ∑_{n ≤ N} λ(n) ≤ 0` for all large `N` (Pólya's
  conjecture, false by Haselgrove 1958), the Riemann hypothesis holds.
* `riemannHypothesis_of_liouville_nonneg`: the same if `L(N) ≥ 0` for all large `N`.
* `riemannHypothesis_of_eventually_sign`: the common statement, `ε · L(N) ≥ 0` for large `N`,
  `ε ≠ 0`.

Proof. Abel summation gives, for Re s > 1, with `L(n)` Liouville's summatory function,
  ζ(2s)/ζ(s) = ∑ L(n)(n^{-s} − (n+1)^{-s}) = s · ∑ L(n) n^{-s-1} + E(s),
where `E(s) = ∑ L(n)(n^{-s} − (n+1)^{-s} − s n^{-s-1})` converges and is holomorphic on Re s > 0,
because the summand is `O(|s||s+1| n^{-Re s-1})` (two mean-value steps) and `|L(n)| ≤ n`. With
`b(n) = ε L(n)` for `n ≥ N₀` (and 0 before), `∑ L(n) n^{-w}` is a finite sum plus `ε⁻¹ ∑ b(n) n^{-w}`,
and `b ≥ 0`. With `h = riemannZeta₁` the function
  Φ(w) = L(Lc, w)·(w − 1)·h(w − 1) + E(w − 1)·h(w − 1) − ζ(2w − 2)(w − 2)
vanishes for Re w > 2 and is holomorphic wherever `∑ b(n) n^{-w}` converges absolutely and
Re w > 3/2, so it vanishes there. If the abscissa `w_c` of `b` exceeded 3/2, then
`h(w_c − 1) ≠ 0` (ζ has no zeros in (0, 1) and `h(1) = 1`), so near `w_c` the L-series of `b` equals
a function holomorphic on a ball about `w_c`, against Landau's theorem (`LandauNonneg`). Hence
Φ = 0 on Re w > 3/2; at a zero ρ of ζ with Re ρ > 1/2, ρ ≠ 1, this reads ζ(2ρ)(ρ − 1) = 0, which is
impossible as Re 2ρ > 1. `Psi.rh_of_no_zeros` finishes.
-/

noncomputable section

namespace LeanClassics.Polya

open LeanClassics.LiouvilleLSeries (Lr Lc T Sc norm_T_le T_differentiable Sc_eq
  tendsto_Sc_of_one_lt abs_Lr_le norm_Lc Lr_eq_icc)

lemma Lc_eq (n : ℕ) : Lc n = (Lr n : ℂ) := by simp [Lc, Lr]

lemma Lc_zero : Lc 0 = 0 := by simp [Lc]

lemma norm_Lc_le (n : ℕ) : ‖Lc n‖ ≤ n := by rw [norm_Lc]; exact abs_Lr_le n

/-! ### The second-order remainder -/

/-- `|x^{-w} − y^{-w}| ≤ |w| x^{-Re w-1} (y − x)` for `x ≤ y`. -/
lemma cpow_neg_sub_le' {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) {w : ℂ} (hw : w ≠ 0)
    (hσ : -1 ≤ w.re) :
    ‖(x : ℂ) ^ (-w) - (y : ℂ) ^ (-w)‖ ≤ ‖w‖ * x ^ (-w.re - 1) * (y - x) := by
  have key := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun t : ℝ => (t : ℂ) ^ (-w))
    (f' := fun t : ℝ => -w * (t : ℂ) ^ (-w - 1)) (a := x) (b := y)
    (C := ‖w‖ * x ^ (-w.re - 1))
    (fun t ht => (hasDerivAt_ofReal_cpow_const
      (show (0 : ℝ) < t by linarith [ht.1]).ne' (neg_ne_zero.2 hw)).hasDerivWithinAt)
    (fun t ht => ?_) y ⟨hxy, le_rfl⟩
  · rw [norm_sub_rev]; simpa using key
  · have ht0 : 0 < t := by linarith [ht.1]
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos ht0,
      show (-w - 1).re = -w.re - 1 by simp]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx ht.1 (by linarith))
      (norm_nonneg _)

/-- `|x^{-s} − (x+1)^{-s} − s x^{-s-1}| ≤ |s||s+1| x^{-Re s-2}` for `x > 0`, `Re s > 0`. -/
lemma rem_le {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 < s.re) :
    ‖(x : ℂ) ^ (-s) - ((x + 1 : ℝ) : ℂ) ^ (-s) - s * (x : ℂ) ^ (-s - 1)‖ ≤
      ‖s‖ * ‖s + 1‖ * x ^ (-s.re - 2) := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hs1 : s + 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  set C : ℝ := ‖s‖ * ‖s + 1‖ * x ^ (-s.re - 2) with hC
  have key := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun t : ℝ => (t : ℂ) ^ (-s) + s * (x : ℂ) ^ (-s - 1) * t)
    (f' := fun t : ℝ => -s * (t : ℂ) ^ (-s - 1) + s * (x : ℂ) ^ (-s - 1)) (a := x) (b := x + 1)
    (C := C)
    (fun t ht => by
      have h1 := hasDerivAt_ofReal_cpow_const
        (show (0 : ℝ) < t by linarith [ht.1]).ne' (neg_ne_zero.2 hs0)
      have h2 := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (s * (x : ℂ) ^ (-s - 1))
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] at h2
      exact (h1.add h2).hasDerivWithinAt)
    (fun t ht => ?_) (x + 1) ⟨by linarith, le_rfl⟩
  · have e : (fun t : ℝ => (t : ℂ) ^ (-s) + s * (x : ℂ) ^ (-s - 1) * t) (x + 1) -
        (fun t : ℝ => (t : ℂ) ^ (-s) + s * (x : ℂ) ^ (-s - 1) * t) x =
        -((x : ℂ) ^ (-s) - ((x + 1 : ℝ) : ℂ) ^ (-s) - s * (x : ℂ) ^ (-s - 1)) := by
      simp only; push_cast; ring
    rw [e, norm_neg, show x + 1 - x = 1 by ring, mul_one] at key
    exact key
  · have ht0 : 0 < t := by linarith [ht.1]
    have e : -s * (t : ℂ) ^ (-s - 1) + s * (x : ℂ) ^ (-s - 1) =
        s * ((x : ℂ) ^ (-(s + 1)) - (t : ℂ) ^ (-(s + 1))) := by
      rw [show -(s + 1) = -s - 1 by ring]; ring
    rw [e, norm_mul]
    have h := cpow_neg_sub_le' hx ht.1 hs1 (by simp; linarith)
    rw [show -(s + 1).re - 1 = -s.re - 2 by simp; ring] at h
    have hd : t - x ≤ 1 := by linarith [ht.2]
    calc ‖s‖ * ‖(x : ℂ) ^ (-(s + 1)) - (t : ℂ) ^ (-(s + 1))‖
        ≤ ‖s‖ * (‖s + 1‖ * x ^ (-s.re - 2) * (t - x)) :=
          mul_le_mul_of_nonneg_left h (norm_nonneg _)
      _ ≤ ‖s‖ * (‖s + 1‖ * x ^ (-s.re - 2) * 1) := by
          gcongr
      _ = C := by rw [hC]; ring

/-- The remainder terms `L(n)(n^{-s} − (n+1)^{-s} − s n^{-s-1})`. -/
def R (n : ℕ) (s : ℂ) : ℂ := T n s - s * Lc n * (n : ℂ) ^ (-s - 1)

/-- Their sum. -/
def E (s : ℂ) : ℂ := ∑' n : ℕ, R n s

lemma R_zero : R 0 = fun _ => 0 := by
  funext s; simp [R, T, Lc_zero]

lemma norm_R_le (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖R n s‖ ≤ ‖s‖ * ‖s + 1‖ * (n : ℝ) ^ (-s.re - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [R_zero]; simp only [norm_zero]; positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h := rem_le hn0 hs
  have e : R n s = Lc n * ((n : ℂ) ^ (-s) - (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s) -
      s * (n : ℂ) ^ (-s - 1)) := by
    simp only [R, T]; push_cast; ring
  rw [e, norm_mul]
  calc ‖Lc n‖ * ‖(n : ℂ) ^ (-s) - (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s) - s * (n : ℂ) ^ (-s - 1)‖
      ≤ n * (‖s‖ * ‖s + 1‖ * (n : ℝ) ^ (-s.re - 2)) := by
        have := norm_Lc_le n
        have h' : ‖(n : ℂ) ^ (-s) - (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s) - s * (n : ℂ) ^ (-s - 1)‖ ≤
            ‖s‖ * ‖s + 1‖ * (n : ℝ) ^ (-s.re - 2) := by
          simpa using h
        exact mul_le_mul this h' (norm_nonneg _) (Nat.cast_nonneg _)
    _ = ‖s‖ * ‖s + 1‖ * (n : ℝ) ^ (-s.re - 1) := by
        rw [show -s.re - 1 = 1 + (-s.re - 2) by ring, Real.rpow_add hn0, Real.rpow_one]; ring

lemma R_bound {σ₀ ρ : ℝ} (hσ₀ : 0 < σ₀) (n : ℕ) {s : ℂ}
    (hs : s ∈ {z : ℂ | σ₀ < z.re ∧ ‖z‖ < ρ}) :
    ‖R n s‖ ≤ ρ * (ρ + 1) * (n : ℝ) ^ (-σ₀ - 1) := by
  obtain ⟨hre, hρ⟩ := hs
  refine (norm_R_le n (by linarith)).trans ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : (0 : ℝ) ^ (-σ₀ - 1) = (0 : ℝ) ^ (-s.re - 1) := by
      rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
    simp only [Nat.cast_zero, this]
    have h1 : ‖s + 1‖ ≤ ρ + 1 := (norm_add_le _ _).trans (by simp; linarith)
    gcongr
    · exact (norm_nonneg _).trans hρ.le
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : ‖s + 1‖ ≤ ρ + 1 := (norm_add_le _ _).trans (by simp; linarith)
  have h2 : (n : ℝ) ^ (-s.re - 1) ≤ (n : ℝ) ^ (-σ₀ - 1) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hρ.le
  calc ‖s‖ * ‖s + 1‖ * (n : ℝ) ^ (-s.re - 1) ≤ ρ * (ρ + 1) * (n : ℝ) ^ (-σ₀ - 1) := by
        gcongr

lemma R_differentiable (n : ℕ) : Differentiable ℂ (R n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [R_zero]; exact differentiable_const _
  intro s
  have h1 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  exact (T_differentiable n s).sub ((differentiableAt_id.mul (differentiableAt_const _)).mul
    ((differentiableAt_id.neg.sub_const 1).const_cpow (Or.inl h1)))

lemma E_differentiableOn : DifferentiableOn ℂ E {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs' : 0 < s.re := hs
  set σ₀ : ℝ := s.re / 2
  have hσ₀ : 0 < σ₀ := by positivity
  have hV : IsOpen {z : ℂ | σ₀ < z.re ∧ ‖z‖ < ‖s‖ + 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)
  have hsV : s ∈ {z : ℂ | σ₀ < z.re ∧ ‖z‖ < ‖s‖ + 1} := ⟨by simp [σ₀]; linarith, by linarith⟩
  have hsum : Summable fun n : ℕ => (‖s‖ + 1) * (‖s‖ + 1 + 1) * (n : ℝ) ^ (-σ₀ - 1) :=
    (Real.summable_nat_rpow.2 (by linarith)).mul_left _
  have hd : DifferentiableOn ℂ (fun w : ℂ => ∑' n : ℕ, R n w)
      {z : ℂ | σ₀ < z.re ∧ ‖z‖ < ‖s‖ + 1} :=
    differentiableOn_tsum_of_summable_norm hsum
      (fun n => (R_differentiable n).differentiableOn) hV (fun n z hz => R_bound hσ₀ n hz)
  exact (hd.differentiableAt (hV.mem_nhds hsV)).differentiableWithinAt

/-! ### The identity on Re s > 1 -/

lemma summable_T {s : ℂ} (hs : 1 < s.re) : Summable fun n => T n s := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs; linarith
  refine Summable.of_norm_bounded (g := fun n : ℕ => ‖s‖ * (n : ℝ) ^ (-s.re))
    ((Real.summable_nat_rpow.2 (by linarith)).mul_left _) fun n => ?_
  refine (norm_T_le n hs0 (by linarith)).trans ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Lr]; positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  calc |Lr n| * (‖s‖ * (n : ℝ) ^ (-s.re - 1)) ≤ n * (‖s‖ * (n : ℝ) ^ (-s.re - 1)) :=
        mul_le_mul_of_nonneg_right (abs_Lr_le n) (by positivity)
    _ = ‖s‖ * (n : ℝ) ^ (-s.re) := by
        rw [Real.rpow_sub_one hn0.ne']; field_simp

lemma tsum_T {s : ℂ} (hs : 1 < s.re) :
    ∑' n, T n s = riemannZeta (2 * s) / riemannZeta s := by
  have hlim1 : Tendsto (fun N : ℕ => Lc N * (N : ℂ) ^ (-s)) atTop (𝓝 0) := by
    have hg : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(s.re - 1))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    refine squeeze_zero_norm' ?_ hg
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hn1, Complex.neg_re]
    calc ‖Lc n‖ * (n : ℝ) ^ (-s.re) ≤ n * (n : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (norm_Lc_le n) (by positivity)
      _ = (n : ℝ) ^ (-(s.re - 1)) := by
          rw [show -(s.re - 1) = 1 + -s.re by ring, Real.rpow_add hn0, Real.rpow_one]
  have h2 : Tendsto (fun N => ∑ n ∈ Finset.range N, T n s) atTop
      (𝓝 (riemannZeta (2 * s) / riemannZeta s)) := by
    have := (tendsto_Sc_of_one_lt hs).sub hlim1
    rw [sub_zero] at this
    refine this.congr fun N => ?_
    rw [Sc_eq]; ring
  exact tendsto_nhds_unique (summable_T hs).hasSum.tendsto_sum_nat h2

lemma LSeriesSummable_Lc {w : ℂ} (hw : 2 < w.re) : LSeriesSummable Lc w := by
  refine LSeriesSummable_of_le_const_mul_rpow (x := 2) hw ⟨1, fun n _ => ?_⟩
  rw [one_mul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  exact norm_Lc_le n

lemma term_Lc (s : ℂ) (n : ℕ) : term Lc (s + 1) n = Lc n * (n : ℂ) ^ (-s - 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Lc_zero]
  rw [term_of_ne_zero hn, show -s - 1 = -(s + 1) by ring, Complex.cpow_neg, div_eq_mul_inv]

lemma E_eq {s : ℂ} (hs : 1 < s.re) :
    E s = riemannZeta (2 * s) / riemannZeta s - s * LSeries Lc (s + 1) := by
  have hL : LSeriesSummable Lc (s + 1) := LSeriesSummable_Lc (by simp; linarith)
  have hL' : Summable fun n => s * Lc n * (n : ℂ) ^ (-s - 1) := by
    refine (Summable.mul_left s hL).congr fun n => ?_
    rw [term_Lc]; ring
  rw [E, show (fun n => R n s) = fun n => T n s - s * Lc n * (n : ℂ) ^ (-s - 1) from rfl,
    (summable_T hs).tsum_sub hL', tsum_T hs, LSeries]
  congr 1
  rw [← tsum_mul_left]
  congr 1; funext n; rw [term_Lc]; ring

/-! ### The coefficients -/

variable (N₀ : ℕ) (ε : ℝ)

/-- `b(n) = ε L(n)` for `n ≥ N₀`, else 0. -/
def b (n : ℕ) : ℝ := if n < N₀ then 0 else ε * Lr n

/-- The first `N₀` terms of `L`. -/
def P (n : ℕ) : ℂ := if n < N₀ then Lc n else 0

/-- `b` as a complex sequence. -/
def B (n : ℕ) : ℂ := (b N₀ ε n : ℂ)

lemma Lc_split (hε : ε ≠ 0) : Lc = P N₀ + (ε⁻¹ : ℂ) • B N₀ ε := by
  funext n
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, P, B, b]
  split_ifs
  · simp
  · have : (ε : ℂ) ≠ 0 := by exact_mod_cast hε
    rw [Lc_eq, zero_add, ofReal_mul]; field_simp

lemma LSeriesSummable_P (w : ℂ) : LSeriesSummable (P N₀) w := by
  refine summable_of_ne_finset_zero (s := Finset.range N₀) fun n hn => ?_
  rw [Finset.mem_range, not_lt] at hn
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  rw [term_of_ne_zero hn0]
  simp [P, not_lt.mpr hn]

lemma abscissa_P : abscissaOfAbsConv (P N₀) = ⊥ := by
  refine le_bot_iff.mp (abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable' fun y _ => ?_)
  exact LSeriesSummable_P N₀ y

lemma P_differentiable : Differentiable ℂ (LSeries (P N₀)) := fun w =>
  (LSeries_hasDerivAt (by rw [abscissa_P]; exact EReal.bot_lt_coe _)).differentiableAt

lemma LSeriesSummable_B {w : ℂ} (hw : 2 < w.re) : LSeriesSummable (B N₀ ε) w :=
  LSeriesSummable_of_le_const_mul_rpow (x := 2) hw
    ⟨|ε|, fun n _ => by
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
      simp only [B, b, Complex.norm_real, Real.norm_eq_abs]
      split_ifs
      · simp only [abs_zero]; positivity
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_Lr_le n) (abs_nonneg _)⟩

lemma abscissa_B_le : abscissaOfAbsConv (B N₀ ε) ≤ ((2 : ℝ) : EReal) :=
  abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
    LSeriesSummable_B N₀ ε (by simpa using hy)

lemma LSeries_Lc (hε : ε ≠ 0) {w : ℂ} (hw : 2 < w.re) :
    LSeries Lc w = LSeries (P N₀) w + (ε : ℂ)⁻¹ * LSeries (B N₀ ε) w := by
  rw [Lc_split N₀ ε hε, LSeries_add (LSeriesSummable_P N₀ w)
    ((LSeriesSummable_B N₀ ε hw).smul _), LSeries_smul]

/-! ### The function Φ -/

/-- `Φ(w) = L(Lc, w)(w − 1)h(w − 1) + E(w − 1)h(w − 1) − ζ(2w − 2)(w − 2)`, with `L(Lc, w)` written
as `L(P, w) + ε⁻¹ L(B, w)`. -/
def Φ (w : ℂ) : ℂ :=
  (LSeries (P N₀) w + (ε : ℂ)⁻¹ * LSeries (B N₀ ε) w) * (w - 1) * riemannZeta₁ (w - 1) +
    E (w - 1) * riemannZeta₁ (w - 1) - riemannZeta (2 * (w - 1)) * (w - 2)

lemma Φ_eq_zero (hε : ε ≠ 0) {w : ℂ} (hw : 2 < w.re) : Φ N₀ ε w = 0 := by
  set s := w - 1 with hs
  have hs1 : 1 < s.re := by simp [hs]; linarith
  have hsne : s ≠ 1 := by rintro h; rw [h] at hs1; simp at hs1
  have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs1
  have hw' : w = s + 1 := by rw [hs]; ring
  rw [Φ, ← LSeries_Lc N₀ ε hε hw, ← hs, ZetaContinuation.riemannZeta₁_eq hsne, E_eq hs1, hw',
    show s + 1 - 2 = s - 1 by ring]
  field_simp
  ring

lemma Φ_analyticOn {t : ℝ} (ht : 3 / 2 ≤ t)
    (habs : abscissaOfAbsConv (B N₀ ε) ≤ t) :
    AnalyticOnNhd ℂ (Φ N₀ ε) {w : ℂ | t < w.re} := by
  have hU : IsOpen {w : ℂ | t < w.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) hU
  have hw : t < w.re := hw
  have hB : DifferentiableAt ℂ (LSeries (B N₀ ε)) w :=
    (LSeries_hasDerivAt (habs.trans_lt (by exact_mod_cast hw))).differentiableAt
  have hE : DifferentiableAt ℂ (fun w : ℂ => E (w - 1)) w := by
    have : DifferentiableAt ℂ E (w - 1) :=
      E_differentiableOn.differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (show 0 < (w - 1).re by simp; linarith))
    exact this.comp w (differentiableAt_id.sub_const 1)
  have hζ : DifferentiableAt ℂ (fun w : ℂ => riemannZeta (2 * (w - 1))) w := by
    have hne : 2 * (w - 1) ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    exact (differentiableAt_riemannZeta hne).comp w
      ((differentiableAt_id.sub_const 1).const_mul 2)
  have hh : DifferentiableAt ℂ (fun w : ℂ => riemannZeta₁ (w - 1)) w :=
    (differentiable_riemannZeta₁ _).comp w (differentiableAt_id.sub_const 1)
  exact ((((P_differentiable N₀ w).add (hB.const_mul _)).mul
    (differentiableAt_id.sub_const 1)).mul hh |>.add (hE.mul hh) |>.sub
    (hζ.mul (differentiableAt_id.sub_const 2))).differentiableWithinAt

lemma Φ_eqOn_zero (hε : ε ≠ 0) {t : ℝ} (ht : 3 / 2 ≤ t)
    (habs : abscissaOfAbsConv (B N₀ ε) ≤ t) :
    Set.EqOn (Φ N₀ ε) 0 {w : ℂ | t < w.re} := by
  set z₀ : ℂ := ((max t 2 + 1 : ℝ) : ℂ)
  have hz₀ : z₀ ∈ {w : ℂ | t < w.re} := by
    simp only [Set.mem_ofPred_eq, z₀, ofReal_re]; linarith [le_max_left t 2]
  refine (Φ_analyticOn N₀ ε ht habs).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_halfSpace_re_gt _).isPreconnected hz₀ ?_
  have : {w : ℂ | 2 < w.re} ∈ 𝓝 z₀ :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by simp only [Set.mem_ofPred_eq, z₀, ofReal_re]; linarith [le_max_right t 2])
  filter_upwards [this] with w hw using Φ_eq_zero N₀ ε hε hw

/-! ### Landau's theorem forces the abscissa down to 3/2 -/

lemma riemannZeta₁_ne_zero_of_real {x : ℝ} (h0 : 1 / 2 < x) (h1 : x ≤ 1) :
    riemannZeta₁ x ≠ 0 := by
  rcases h1.lt_or_eq with h1 | rfl
  · have hx1 : (x : ℂ) ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    rw [ZetaContinuation.riemannZeta₁_eq hx1]
    exact mul_ne_zero (sub_ne_zero.mpr hx1)
      (RealZeros.riemannZeta_ne_zero_of_mem_Ioo (by linarith) h1)
  · simp

lemma abscissa_B_le_three_halves (hε : ε ≠ 0) (hb : ∀ n, 0 ≤ b N₀ ε n) :
    abscissaOfAbsConv (B N₀ ε) ≤ (3 / 2 : ℝ) := by
  by_contra hlt
  push Not at hlt
  have hle := abscissa_B_le N₀ ε
  obtain ⟨wc, hwc⟩ : ∃ wc : ℝ, abscissaOfAbsConv (B N₀ ε) = wc := by
    induction h : abscissaOfAbsConv (B N₀ ε) with
    | coe x => exact ⟨x, rfl⟩
    | bot => rw [h] at hlt; exact absurd hlt (not_lt.mpr bot_le)
    | top => rw [h] at hle; exact absurd hle (by simp)
  rw [hwc] at hlt hle
  have hwc1 : 3 / 2 < wc := by exact_mod_cast hlt
  have hwc2 : wc ≤ 2 := EReal.coe_le_coe_iff.mp hle
  -- Φ vanishes on Re w > wc
  have hΦ := Φ_eqOn_zero N₀ ε hε hwc1.le (le_of_eq hwc)
  -- a ball about wc on which h(w − 1) ≠ 0 and Re w > 3/2
  have hh0 : riemannZeta₁ ((wc : ℂ) - 1) ≠ 0 := by
    have := riemannZeta₁_ne_zero_of_real (x := wc - 1) (by linarith) (by linarith)
    simpa using this
  have hcont : ContinuousAt (fun w : ℂ => riemannZeta₁ (w - 1)) (wc : ℂ) :=
    (differentiable_riemannZeta₁.continuous.comp (continuous_id.sub continuous_const)).continuousAt
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually_ne hh0)
  set r : ℝ := min r₁ (wc - 3 / 2) with hr
  have hr0 : 0 < r := lt_min hr₁ (by linarith)
  have hball : ∀ w ∈ Metric.ball (wc : ℂ) r, riemannZeta₁ (w - 1) ≠ 0 ∧ 3 / 2 < w.re := by
    intro w hw
    rw [Metric.mem_ball] at hw
    refine ⟨hball₁ (lt_of_lt_of_le hw (min_le_left _ _)), ?_⟩
    have h1 := Complex.abs_re_le_norm (w - wc)
    rw [← dist_eq] at h1
    simp only [sub_re, ofReal_re] at h1
    have h2 := neg_abs_le (w.re - wc)
    have h3 : dist w wc < wc - 3 / 2 := lt_of_lt_of_le hw (min_le_right _ _)
    linarith
  -- the continuation H on the ball
  set H : ℂ → ℂ := fun w => ε * ((riemannZeta (2 * (w - 1)) * (w - 2) -
    E (w - 1) * riemannZeta₁ (w - 1)) / ((w - 1) * riemannZeta₁ (w - 1)) - LSeries (P N₀) w)
    with hH
  have hHdiff : ∀ w ∈ Metric.ball (wc : ℂ) r, DifferentiableAt ℂ H w := by
    intro w hw
    obtain ⟨hhw, hre⟩ := hball w hw
    have hw1 : w - 1 ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    have hE : DifferentiableAt ℂ (fun w : ℂ => E (w - 1)) w := by
      have : DifferentiableAt ℂ E (w - 1) :=
        E_differentiableOn.differentiableAt
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
            (show 0 < (w - 1).re by simp; linarith))
      exact this.comp w (differentiableAt_id.sub_const 1)
    have hζ : DifferentiableAt ℂ (fun w : ℂ => riemannZeta (2 * (w - 1))) w := by
      have hne : 2 * (w - 1) ≠ 1 := by
        intro h; have := congrArg Complex.re h; simp at this; linarith
      exact (differentiableAt_riemannZeta hne).comp w
        ((differentiableAt_id.sub_const 1).const_mul 2)
    have hh : DifferentiableAt ℂ (fun w : ℂ => riemannZeta₁ (w - 1)) w :=
      (differentiable_riemannZeta₁ _).comp w (differentiableAt_id.sub_const 1)
    exact (((hζ.mul (differentiableAt_id.sub_const 2)).sub (hE.mul hh)).div
      ((differentiableAt_id.sub_const 1).mul hh) (mul_ne_zero hw1 hhw)).sub
      (P_differentiable N₀ w) |>.const_mul ε
  -- agreement with the L-series on the half-plane part of the ball
  have hagree : ∀ w ∈ Metric.ball (wc : ℂ) r, wc < w.re → LSeries (B N₀ ε) w = H w := by
    intro w hw hre
    obtain ⟨hhw, hre'⟩ := hball w hw
    have hw1 : w - 1 ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    have h0 := hΦ (show w ∈ {w : ℂ | wc < w.re} from hre)
    simp only [Φ, Pi.zero_apply] at h0
    have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε
    have hinv : (ε : ℂ) * (ε : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hε'
    have h0' : ((ε : ℂ) * LSeries (P N₀) w + LSeries (B N₀ ε) w) * (w - 1) * riemannZeta₁ (w - 1) +
        ε * E (w - 1) * riemannZeta₁ (w - 1) - ε * riemannZeta (2 * (w - 1)) * (w - 2) = 0 := by
      linear_combination (ε : ℂ) * h0 -
        (LSeries (B N₀ ε) w * (w - 1) * riemannZeta₁ (w - 1)) * hinv
    have hden : (w - 1) * riemannZeta₁ (w - 1) ≠ 0 := mul_ne_zero hw1 hhw
    rw [hH]
    simp only
    field_simp
    linear_combination h0'
  -- the glued extension
  set G : ℂ → ℂ := fun w => if wc < w.re then LSeries (B N₀ ε) w else H w with hG
  have hHalf : IsOpen {w : ℂ | wc < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hGdiff : DifferentiableOn ℂ G ({w : ℂ | wc < w.re} ∪ Metric.ball (wc : ℂ) r) := by
    rintro w (hw | hw)
    · have hev : G =ᶠ[𝓝 w] LSeries (B N₀ ε) := by
        filter_upwards [hHalf.mem_nhds hw] with z hz
        simp only [hG, if_pos (show wc < z.re from hz)]
      have hL : DifferentiableAt ℂ (LSeries (B N₀ ε)) w :=
        (LSeries_hasDerivAt (by rw [hwc]; exact_mod_cast (show wc < w.re from hw))).differentiableAt
      exact (hL.congr_of_eventuallyEq hev).differentiableWithinAt
    · have hev : G =ᶠ[𝓝 w] H := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hw] with z hz
        simp only [hG]
        split_ifs with hre
        · exact hagree z hz hre
        · rfl
      exact ((hHdiff w hw).congr_of_eventuallyEq hev).differentiableWithinAt
  have hGL : Set.EqOn G (LSeries (B N₀ ε)) {w : ℂ | wc < w.re} := fun w hw => by
    simp only [hG, if_pos (show wc < w.re from hw)]
  exact LandauNonneg.landau_nonneg (a := b N₀ ε) hb hwc hr0 hGdiff hGL

/-! ### The theorems -/

/-- **If `ε · L(N) ≥ 0` for all `N ≥ N₀` (some `ε ≠ 0`), the Riemann hypothesis holds.** -/
theorem riemannHypothesis_of_eventually_sign {N₀ : ℕ} {ε : ℝ} (hε : ε ≠ 0)
    (h : ∀ N, N₀ ≤ N → 0 ≤ ε * ∑ k ∈ Finset.Icc 1 N, (liouville k : ℝ)) :
    RiemannHypothesis := by
  have hb : ∀ n, 0 ≤ b N₀ ε n := by
    intro n
    simp only [b]
    split_ifs with hn
    · exact le_rfl
    · rw [← Lr_eq_icc]; exact h n (not_lt.mp hn)
  have habs := abscissa_B_le_three_halves N₀ ε hε hb
  have hΦ := Φ_eqOn_zero N₀ ε hε le_rfl habs
  refine Psi.rh_of_no_zeros fun ρ hρ hρ1 hz => ?_
  have hw : (3 / 2 : ℝ) < (ρ + 1).re := by simp; linarith
  have h0 := hΦ (show ρ + 1 ∈ {w : ℂ | (3 / 2 : ℝ) < w.re} from hw)
  simp only [Φ, Pi.zero_apply, add_sub_cancel_right,
    ZetaContinuation.riemannZeta₁_eq_zero hρ1 hz, mul_zero, zero_add, zero_sub, neg_eq_zero,
    mul_eq_zero] at h0
  rcases h0 with h0 | h0
  · exact riemannZeta_ne_zero_of_one_lt_re (show 1 < (2 * ρ).re by simp; linarith) h0
  · exact hρ1 (by linear_combination h0)

/-- **Pólya's conjecture implies RH**: if `L(N) ≤ 0` for all `N ≥ N₀`, RH holds. -/
theorem riemannHypothesis_of_polya {N₀ : ℕ}
    (h : ∀ N, N₀ ≤ N → ∑ k ∈ Finset.Icc 1 N, (liouville k : ℝ) ≤ 0) : RiemannHypothesis :=
  riemannHypothesis_of_eventually_sign (ε := -1) (by norm_num) fun N hN => by
    linarith [h N hN]

/-- If `L(N) ≥ 0` for all `N ≥ N₀`, RH holds. -/
theorem riemannHypothesis_of_liouville_nonneg {N₀ : ℕ}
    (h : ∀ N, N₀ ≤ N → 0 ≤ ∑ k ∈ Finset.Icc 1 N, (liouville k : ℝ)) : RiemannHypothesis :=
  riemannHypothesis_of_eventually_sign (ε := 1) one_ne_zero fun N hN => by
    linarith [h N hN]

end LeanClassics.Polya
