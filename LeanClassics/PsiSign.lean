/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/PsiSign.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import LeanClassics.Polya
import LeanClassics.Hardy

/-!
# ψ(n) − n changes sign infinitely often

`psi_sub_sign_change`: there are infinitely many `n` with `ψ(n) < n` and infinitely many with
`ψ(n) > n`. Unconditional; the method is Landau's (1905) theorem on Dirichlet series with
nonnegative coefficients, as in `Polya`.

Proof. Write `a(n) = Λ(n) − 1`, `A(n) = ∑_{k ≤ n} a(k) = ψ(n) − n`, so `|A(n)| ≤ K n` (Chebyshev,
Mathlib's `Chebyshev.psi_le_const_mul_self`). Abel summation gives, for `Re s > 1`,
  `−ζ'/ζ(s) − ζ(s) = ∑ a(n) n^{−s} = ∑ A(n)(n^{−s} − (n+1)^{−s}) = s ∑ A(n) n^{−s−1} + E(s)`,
where `E(s) = ∑ A(n)(n^{−s} − (n+1)^{−s} − s n^{−s−1})` is holomorphic on `Re s > 0` (the summand
is `O(|s||s+1| n^{−Re s−1})`, `Polya.rem_le`). Suppose `ε A(n) ≥ 0` for all `n ≥ N₀`, `ε ≠ 0`, and
let `b(n) = ε A(n)` for `n ≥ N₀`, `0` before. With `h = riemannZeta₁ = (s − 1)ζ(s)` and
`ζ₀ = ζ − 1/(s−1)` (Mathlib), `−ζ'/ζ − ζ = −h'/h − ζ₀`, so
  `Φ(w) = L(A, w)(w − 1)h(w − 1) + E(w − 1)h(w − 1) + h'(w − 1) + ζ₀(w − 1)h(w − 1)`
vanishes on `Re w > 2` and is holomorphic where `∑ b(n) n^{−w}` converges absolutely and `Re w > 1`.
If that abscissa `w_c` exceeded 1, `h(w_c − 1) ≠ 0` (ζ has no zeros in `(0, 1)`, `h(1) = 1`), and
the L-series of `b` would continue to a ball about `w_c`, against Landau's theorem (`LandauNonneg`).
So `g(s) = s L(A, s + 1) + E(s)` is holomorphic on `Re s > 0` and equals `−ζ'/ζ − ζ` on `Re s > 1`.
Comparing analytic orders of `h` and `h'` as in `PsiOmega.riemannZeta_ne_zero_of_lt_re` shows that ζ
has no zeros with `Re s > 0`, against Hardy's zeros on `Re s = 1/2`.
-/

open Complex Filter Topology LSeries

noncomputable section

namespace LeanClassics.PsiSign

open LeanClassics.Psi (a A A_eq)

/-- `K = log 4 + 5`, so that `|ψ(n) − n| ≤ K n`. -/
def K : ℝ := Real.log 4 + 5

lemma K_pos : 0 < K := by unfold K; have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num); linarith

lemma abs_psi_sub_le (n : ℕ) : |Chebyshev.psi n - n| ≤ K * n := by
  have h1 := Chebyshev.psi_le_const_mul_self (x := n) (Nat.cast_nonneg n)
  have h2 := Chebyshev.psi_nonneg (n : ℝ)
  have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [abs_le]; unfold K; constructor <;> nlinarith

lemma norm_A_le (n : ℕ) : ‖A n‖ ≤ K * n := by
  rw [A_eq, Complex.norm_real, Real.norm_eq_abs]; exact abs_psi_sub_le n

lemma A_zero : A 0 = 0 := by simp [A]

/-! ### Abel summation -/

/-- `T(n, s) = A(n)(n^{−s} − (n+1)^{−s})`. -/
def T (n : ℕ) (s : ℂ) : ℂ := A n * ((n : ℂ) ^ (-s) - (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s))

lemma abel_T (s : ℂ) (N : ℕ) :
    ∑ n ∈ Finset.range N, T n s + A N * (N : ℂ) ^ (-s) =
      ∑ k ∈ Finset.Icc 1 N, a k * (k : ℂ) ^ (-s) := by
  induction N with
  | zero => simp [A_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega), ← ih,
      show A (N + 1) = A N + a (N + 1) from Finset.sum_Icc_succ_top (by omega) _]
    simp only [T]
    push_cast; ring

lemma norm_T_le (n : ℕ) {s : ℂ} (hs : 0 < s.re) : ‖T n s‖ ≤ K * ‖s‖ * (n : ℝ) ^ (-s.re) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [T, A_zero]; have := K_pos; positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have h := Polya.cpow_neg_sub_le' hn0 (show (n : ℝ) ≤ n + 1 by linarith) hs0 (by linarith)
  rw [show (n : ℝ) + 1 - n = 1 by ring, mul_one] at h
  rw [T, norm_mul]
  calc ‖A n‖ * ‖(n : ℂ) ^ (-s) - (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s)‖
      ≤ (K * n) * (‖s‖ * (n : ℝ) ^ (-s.re - 1)) := by
        refine mul_le_mul (norm_A_le n) ?_ (norm_nonneg _) (by have := K_pos; positivity)
        simpa using h
    _ = K * ‖s‖ * (n : ℝ) ^ (-s.re) := by
        rw [Real.rpow_sub_one hn0.ne']; field_simp

lemma summable_T {s : ℂ} (hs : 1 < s.re) : Summable fun n => T n s :=
  Summable.of_norm_bounded (g := fun n : ℕ => K * ‖s‖ * (n : ℝ) ^ (-s.re))
    ((Real.summable_nat_rpow.2 (by linarith)).mul_left (K * ‖s‖))
    fun n => norm_T_le n (by linarith)

lemma sum_term_eq (s : ℂ) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), term a s k = ∑ k ∈ Finset.Icc 1 N, a k * (k : ℂ) ^ (-s) := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), term_zero, zero_add]
  refine Finset.sum_congr (by ext k; simp) fun k hk => ?_
  have hk0 : k ≠ 0 := by have := (Finset.mem_Ico.1 hk).1; omega
  rw [term_of_ne_zero hk0, Complex.cpow_neg, div_eq_mul_inv]

lemma tsum_T {s : ℂ} (hs : 1 < s.re) : ∑' n, T n s = LSeries a s := by
  have hS : LSeriesSummable a s :=
    (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).sub (LSeriesSummable_one_iff.mpr hs)
  have hlim1 : Tendsto (fun N : ℕ => A N * (N : ℂ) ^ (-s)) atTop (𝓝 0) := by
    have hg : Tendsto (fun n : ℕ => K * (n : ℝ) ^ (-(s.re - 1))) atTop (𝓝 0) := by
      have := ((tendsto_rpow_neg_atTop (show 0 < s.re - 1 by linarith)).comp
        tendsto_natCast_atTop_atTop).const_mul K
      rw [mul_zero] at this
      exact this
    refine squeeze_zero_norm' ?_ hg
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hn1, Complex.neg_re]
    calc ‖A n‖ * (n : ℝ) ^ (-s.re) ≤ K * n * (n : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (norm_A_le n) (by positivity)
      _ = K * (n : ℝ) ^ (-(s.re - 1)) := by
          rw [show -(s.re - 1) = 1 + -s.re by ring, Real.rpow_add hn0, Real.rpow_one]; ring
  have hpart : Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N, a k * (k : ℂ) ^ (-s)) atTop
      (𝓝 (LSeries a s)) := by
    have := hS.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    refine this.congr fun N => ?_
    simp only [Function.comp]; exact sum_term_eq s N
  have h2 : Tendsto (fun N => ∑ n ∈ Finset.range N, T n s) atTop (𝓝 (LSeries a s)) := by
    have := hpart.sub hlim1
    rw [sub_zero] at this
    refine this.congr fun N => ?_
    rw [← abel_T]; ring
  exact tendsto_nhds_unique (summable_T hs).hasSum.tendsto_sum_nat h2

/-! ### The second-order remainder -/

/-- `R(n, s) = A(n)(n^{−s} − (n+1)^{−s} − s n^{−s−1})`. -/
def R (n : ℕ) (s : ℂ) : ℂ := T n s - s * A n * (n : ℂ) ^ (-s - 1)

/-- `E(s) = ∑ R(n, s)`. -/
def E (s : ℂ) : ℂ := ∑' n : ℕ, R n s

lemma R_zero : R 0 = fun _ => 0 := by
  funext s; simp [R, T, A_zero]

lemma norm_R_le (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖R n s‖ ≤ K * (‖s‖ * ‖s + 1‖) * (n : ℝ) ^ (-s.re - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [R_zero]; simp only [norm_zero]; have := K_pos; positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h := Polya.rem_le hn0 hs
  have e : R n s = A n * ((n : ℂ) ^ (-s) - (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s) -
      s * (n : ℂ) ^ (-s - 1)) := by
    simp only [R, T]; ring
  rw [e, norm_mul]
  calc ‖A n‖ * ‖(n : ℂ) ^ (-s) - (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s) - s * (n : ℂ) ^ (-s - 1)‖
      ≤ (K * n) * (‖s‖ * ‖s + 1‖ * (n : ℝ) ^ (-s.re - 2)) := by
        refine mul_le_mul (norm_A_le n) ?_ (norm_nonneg _) (by have := K_pos; positivity)
        simpa using h
    _ = K * (‖s‖ * ‖s + 1‖) * (n : ℝ) ^ (-s.re - 1) := by
        rw [show -s.re - 1 = 1 + (-s.re - 2) by ring, Real.rpow_add hn0, Real.rpow_one]; ring

lemma R_bound {σ₀ ρ : ℝ} (hσ₀ : 0 < σ₀) (n : ℕ) {s : ℂ}
    (hs : s ∈ {z : ℂ | σ₀ < z.re ∧ ‖z‖ < ρ}) :
    ‖R n s‖ ≤ K * (ρ * (ρ + 1)) * (n : ℝ) ^ (-σ₀ - 1) := by
  obtain ⟨hre, hρ⟩ := hs
  refine (norm_R_le n (by linarith)).trans ?_
  have hK := K_pos
  have h1 : ‖s + 1‖ ≤ ρ + 1 := (norm_add_le _ _).trans (by simp; linarith)
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hρ.le
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : (0 : ℝ) ^ (-σ₀ - 1) = (0 : ℝ) ^ (-s.re - 1) := by
      rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
    simp only [Nat.cast_zero, this]
    gcongr
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (n : ℝ) ^ (-s.re - 1) ≤ (n : ℝ) ^ (-σ₀ - 1) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  gcongr

lemma R_differentiable (n : ℕ) : Differentiable ℂ (R n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [R_zero]; exact differentiable_const _
  intro s
  have h1 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h2 : (((n : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    exact_mod_cast this.ne'
  have hT : DifferentiableAt ℂ (T n) s :=
    (((differentiableAt_id.neg).const_cpow (Or.inl h1)).sub
      ((differentiableAt_id.neg).const_cpow (Or.inl h2))).const_mul _
  exact hT.sub ((differentiableAt_id.mul (differentiableAt_const _)).mul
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
  have hsum : Summable fun n : ℕ => K * ((‖s‖ + 1) * (‖s‖ + 1 + 1)) * (n : ℝ) ^ (-σ₀ - 1) :=
    (Real.summable_nat_rpow.2 (by linarith)).mul_left _
  have hd : DifferentiableOn ℂ (fun w : ℂ => ∑' n : ℕ, R n w)
      {z : ℂ | σ₀ < z.re ∧ ‖z‖ < ‖s‖ + 1} :=
    differentiableOn_tsum_of_summable_norm hsum
      (fun n => (R_differentiable n).differentiableOn) hV (fun n z hz => R_bound hσ₀ n hz)
  exact (hd.differentiableAt (hV.mem_nhds hsV)).differentiableWithinAt

lemma LSeriesSummable_A {w : ℂ} (hw : 2 < w.re) : LSeriesSummable A w := by
  refine LSeriesSummable_of_le_const_mul_rpow (x := 2) hw ⟨K, fun n _ => ?_⟩
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  exact norm_A_le n

lemma term_A (s : ℂ) (n : ℕ) : term A (s + 1) n = A n * (n : ℂ) ^ (-s - 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [A_zero]
  rw [term_of_ne_zero hn, show -s - 1 = -(s + 1) by ring, Complex.cpow_neg, div_eq_mul_inv]

lemma E_eq {s : ℂ} (hs : 1 < s.re) : E s = LSeries a s - s * LSeries A (s + 1) := by
  have hL : LSeriesSummable A (s + 1) := LSeriesSummable_A (by simp; linarith)
  have hL' : Summable fun n => s * A n * (n : ℂ) ^ (-s - 1) := by
    refine (Summable.mul_left s hL).congr fun n => ?_
    rw [term_A]; ring
  rw [E, show (fun n => R n s) = fun n => T n s - s * A n * (n : ℂ) ^ (-s - 1) from rfl,
    (summable_T hs).tsum_sub hL', tsum_T hs]
  congr 1
  rw [LSeries, ← tsum_mul_left]
  congr 1; funext n; rw [term_A]; ring

/-! ### `−ζ'/ζ − ζ = −h'/h − ζ₀` -/

lemma LSeries_a_mul {s : ℂ} (hs : 1 < s.re) :
    LSeries a s * riemannZeta₁ s = -deriv riemannZeta₁ s - riemannZeta₀ s * riemannZeta₁ s := by
  have hs1 : s ≠ 1 := fun h => by simp [h] at hs
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
  have hz : riemannZeta s = (s - 1)⁻¹ + riemannZeta₀ s := riemannZeta_eq_inv_sub_add hs1
  have hh : riemannZeta₁ s = 1 + (s - 1) * riemannZeta₀ s := rfl
  have hd := Psi.deriv_riemannZeta_eq hs1
  have hh0 : 1 + (s - 1) * riemannZeta₀ s ≠ 0 := by
    intro h0; apply hζ; rw [hz]; field_simp; linear_combination h0
  rw [Psi.LSeries_a hs, hd, hz, hh]
  generalize riemannZeta₀ s = z at hh0 ⊢
  generalize deriv riemannZeta₁ s = d
  rw [show (s - 1)⁻¹ + z = (1 + (s - 1) * z) / (s - 1) by field_simp]
  field_simp
  ring

/-! ### The coefficients -/

variable (N₀ : ℕ) (ε : ℝ)

/-- `b(n) = ε (ψ(n) − n)` for `n ≥ N₀`, else 0. -/
def b (n : ℕ) : ℝ := if n < N₀ then 0 else ε * (Chebyshev.psi n - n)

/-- The first `N₀` terms of `A`. -/
def P (n : ℕ) : ℂ := if n < N₀ then A n else 0

/-- `b` as a complex sequence. -/
def B (n : ℕ) : ℂ := (b N₀ ε n : ℂ)

lemma A_split (hε : ε ≠ 0) : A = P N₀ + (ε⁻¹ : ℂ) • B N₀ ε := by
  funext n
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, P, B, b]
  split_ifs
  · simp
  · have : (ε : ℂ) ≠ 0 := by exact_mod_cast hε
    rw [A_eq, zero_add, ofReal_mul]; field_simp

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
    ⟨|ε| * K, fun n _ => by
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
      simp only [B, b, Complex.norm_real, Real.norm_eq_abs]
      split_ifs
      · simp only [abs_zero]; have := K_pos; positivity
      · rw [abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (abs_psi_sub_le n) (abs_nonneg _)⟩

lemma abscissa_B_le : abscissaOfAbsConv (B N₀ ε) ≤ ((2 : ℝ) : EReal) :=
  abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
    LSeriesSummable_B N₀ ε (by simpa using hy)

lemma LSeries_A (hε : ε ≠ 0) {w : ℂ} (hw : 2 < w.re) :
    LSeries A w = LSeries (P N₀) w + (ε : ℂ)⁻¹ * LSeries (B N₀ ε) w := by
  rw [A_split N₀ ε hε, LSeries_add (LSeriesSummable_P N₀ w)
    ((LSeriesSummable_B N₀ ε hw).smul _), LSeries_smul]

/-! ### The function Φ -/

/-- `Φ(w) = L(A, w)(w − 1)h(w − 1) + E(w − 1)h(w − 1) + h'(w − 1) + ζ₀(w − 1)h(w − 1)`, with
`L(A, w)` written as `L(P, w) + ε⁻¹ L(B, w)`. -/
def Φ (w : ℂ) : ℂ :=
  (LSeries (P N₀) w + (ε : ℂ)⁻¹ * LSeries (B N₀ ε) w) * (w - 1) * riemannZeta₁ (w - 1) +
    E (w - 1) * riemannZeta₁ (w - 1) + deriv riemannZeta₁ (w - 1) +
      riemannZeta₀ (w - 1) * riemannZeta₁ (w - 1)

lemma Φ_eq_zero (hε : ε ≠ 0) {w : ℂ} (hw : 2 < w.re) : Φ N₀ ε w = 0 := by
  set s := w - 1 with hs
  have hs1 : 1 < s.re := by simp [hs]; linarith
  have hw' : w = s + 1 := by rw [hs]; ring
  have hE := E_eq hs1
  have hL := LSeries_a_mul hs1
  rw [Φ, ← LSeries_A N₀ ε hε hw, ← hs, hw']
  linear_combination (riemannZeta₁ s) * hE + hL

lemma hE_at {w : ℂ} (hw : 1 < w.re) : DifferentiableAt ℂ (fun w : ℂ => E (w - 1)) w := by
  have : DifferentiableAt ℂ E (w - 1) :=
    E_differentiableOn.differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show 0 < (w - 1).re by simp; linarith))
  exact this.comp w (differentiableAt_id.sub_const 1)

lemma hh_at (w : ℂ) : DifferentiableAt ℂ (fun w : ℂ => riemannZeta₁ (w - 1)) w :=
  (differentiable_riemannZeta₁ _).comp w (differentiableAt_id.sub_const 1)

lemma hh'_at (w : ℂ) : DifferentiableAt ℂ (fun w : ℂ => deriv riemannZeta₁ (w - 1)) w :=
  ((differentiable_riemannZeta₁.analyticAt (w - 1)).deriv.differentiableAt).comp w
    (differentiableAt_id.sub_const 1)

lemma hz0_at (w : ℂ) : DifferentiableAt ℂ (fun w : ℂ => riemannZeta₀ (w - 1)) w :=
  (differentiable_riemannZeta₀ _).comp w (differentiableAt_id.sub_const 1)

lemma Φ_analyticOn {t : ℝ} (ht : 1 ≤ t) (habs : abscissaOfAbsConv (B N₀ ε) ≤ t) :
    AnalyticOnNhd ℂ (Φ N₀ ε) {w : ℂ | t < w.re} := by
  have hU : IsOpen {w : ℂ | t < w.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) hU
  have hw : t < w.re := hw
  have hB : DifferentiableAt ℂ (LSeries (B N₀ ε)) w :=
    (LSeries_hasDerivAt (habs.trans_lt (by exact_mod_cast hw))).differentiableAt
  exact ((((P_differentiable N₀ w).add (hB.const_mul _)).mul
    (differentiableAt_id.sub_const 1)).mul (hh_at w) |>.add ((hE_at (by linarith)).mul
      (hh_at w)) |>.add (hh'_at w) |>.add ((hz0_at w).mul (hh_at w))).differentiableWithinAt

lemma Φ_eqOn_zero (hε : ε ≠ 0) {t : ℝ} (ht : 1 ≤ t)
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

/-! ### Landau's theorem forces the abscissa down to 1 -/

lemma riemannZeta₁_ne_zero_of_real {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) :
    riemannZeta₁ x ≠ 0 := by
  rcases h1.lt_or_eq with h1 | rfl
  · have hx1 : (x : ℂ) ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    rw [ZetaContinuation.riemannZeta₁_eq hx1]
    exact mul_ne_zero (sub_ne_zero.mpr hx1) (RealZeros.riemannZeta_ne_zero_of_mem_Ioo h0 h1)
  · simp

lemma abscissa_B_le_one (hε : ε ≠ 0) (hb : ∀ n, 0 ≤ b N₀ ε n) :
    abscissaOfAbsConv (B N₀ ε) ≤ (1 : ℝ) := by
  by_contra hlt
  push Not at hlt
  have hle := abscissa_B_le N₀ ε
  obtain ⟨wc, hwc⟩ : ∃ wc : ℝ, abscissaOfAbsConv (B N₀ ε) = wc := by
    induction h : abscissaOfAbsConv (B N₀ ε) with
    | coe x => exact ⟨x, rfl⟩
    | bot => rw [h] at hlt; exact absurd hlt (not_lt.mpr bot_le)
    | top => rw [h] at hle; exact absurd hle (by simp)
  rw [hwc] at hlt hle
  have hwc1 : 1 < wc := by exact_mod_cast hlt
  have hwc2 : wc ≤ 2 := EReal.coe_le_coe_iff.mp hle
  have hΦ := Φ_eqOn_zero N₀ ε hε hwc1.le (le_of_eq hwc)
  have hh0 : riemannZeta₁ ((wc : ℂ) - 1) ≠ 0 := by
    have := riemannZeta₁_ne_zero_of_real (x := wc - 1) (by linarith) (by linarith)
    simpa using this
  have hcont : ContinuousAt (fun w : ℂ => riemannZeta₁ (w - 1)) (wc : ℂ) :=
    (differentiable_riemannZeta₁.continuous.comp (continuous_id.sub continuous_const)).continuousAt
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually_ne hh0)
  set r : ℝ := min r₁ (wc - 1) with hr
  have hr0 : 0 < r := lt_min hr₁ (by linarith)
  have hball : ∀ w ∈ Metric.ball (wc : ℂ) r, riemannZeta₁ (w - 1) ≠ 0 ∧ 1 < w.re := by
    intro w hw
    rw [Metric.mem_ball] at hw
    refine ⟨hball₁ (lt_of_lt_of_le hw (min_le_left _ _)), ?_⟩
    have h1 := Complex.abs_re_le_norm (w - wc)
    rw [← dist_eq] at h1
    simp only [sub_re, ofReal_re] at h1
    have h2 := neg_abs_le (w.re - wc)
    have h3 : dist w wc < wc - 1 := lt_of_lt_of_le hw (min_le_right _ _)
    linarith
  set H : ℂ → ℂ := fun w => ε * ((-deriv riemannZeta₁ (w - 1) -
    riemannZeta₀ (w - 1) * riemannZeta₁ (w - 1) - E (w - 1) * riemannZeta₁ (w - 1)) /
      ((w - 1) * riemannZeta₁ (w - 1)) - LSeries (P N₀) w) with hH
  have hHdiff : ∀ w ∈ Metric.ball (wc : ℂ) r, DifferentiableAt ℂ H w := by
    intro w hw
    obtain ⟨hhw, hre⟩ := hball w hw
    have hw1 : w - 1 ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    exact (((((hh'_at w).neg.sub ((hz0_at w).mul (hh_at w))).sub
      ((hE_at hre).mul (hh_at w))).div ((differentiableAt_id.sub_const 1).mul (hh_at w))
        (mul_ne_zero hw1 hhw)).sub (P_differentiable N₀ w)).const_mul ε
  have hagree : ∀ w ∈ Metric.ball (wc : ℂ) r, wc < w.re → LSeries (B N₀ ε) w = H w := by
    intro w hw hre
    obtain ⟨hhw, hre'⟩ := hball w hw
    have hw1 : w - 1 ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    have h0 := hΦ (show w ∈ {w : ℂ | wc < w.re} from hre)
    simp only [Φ, Pi.zero_apply] at h0
    have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε
    have hinv : (ε : ℂ) * (ε : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hε'
    have h0' : ((ε : ℂ) * LSeries (P N₀) w + LSeries (B N₀ ε) w) * (w - 1) *
        riemannZeta₁ (w - 1) + ε * E (w - 1) * riemannZeta₁ (w - 1) +
          ε * deriv riemannZeta₁ (w - 1) + ε * riemannZeta₀ (w - 1) * riemannZeta₁ (w - 1) = 0 := by
      linear_combination (ε : ℂ) * h0 -
        (LSeries (B N₀ ε) w * (w - 1) * riemannZeta₁ (w - 1)) * hinv
    have hden : (w - 1) * riemannZeta₁ (w - 1) ≠ 0 := mul_ne_zero hw1 hhw
    rw [hH]
    simp only
    field_simp
    linear_combination h0'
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

/-! ### No zeros with Re s > 0 -/

/-- `g(s) = s (L(P, s + 1) + ε⁻¹ L(B, s + 1)) + E(s)`. -/
def g (s : ℂ) : ℂ := s * (LSeries (P N₀) (s + 1) + (ε : ℂ)⁻¹ * LSeries (B N₀ ε) (s + 1)) + E s

lemma g_eq (hε : ε ≠ 0) {s : ℂ} (hs : 1 < s.re) : g N₀ ε s = LSeries a s := by
  rw [g, ← LSeries_A N₀ ε hε (by simp; linarith), E_eq hs]; ring

lemma g_differentiableAt (habs : abscissaOfAbsConv (B N₀ ε) ≤ (1 : ℝ)) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (g N₀ ε) s := by
  have hB : DifferentiableAt ℂ (LSeries (B N₀ ε)) (s + 1) :=
    (LSeries_hasDerivAt (habs.trans_lt (by simp; exact_mod_cast (by linarith : 1 < s.re + 1)))
      ).differentiableAt
  have hB' : DifferentiableAt ℂ (fun s => LSeries (B N₀ ε) (s + 1)) s :=
    hB.comp s (differentiableAt_id.add_const 1)
  have hP' : DifferentiableAt ℂ (fun s => LSeries (P N₀) (s + 1)) s :=
    (P_differentiable N₀ (s + 1)).comp s (differentiableAt_id.add_const 1)
  have hE : DifferentiableAt ℂ E s :=
    E_differentiableOn.differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs)
  exact (differentiableAt_id.mul (hP'.add (hB'.const_mul _))).add hE

theorem riemannZeta_ne_zero (hε : ε ≠ 0) (hb : ∀ n, 0 ≤ b N₀ ε n) {s : ℂ} (hs : 0 < s.re)
    (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have habs := abscissa_B_le_one N₀ ε hε hb
  set h := riemannZeta₁ with hh
  set U : Set ℂ := {z | 0 < z.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : Convex ℝ U := convex_halfSpace_re_gt _
  have hgA : AnalyticOnNhd ℂ (g N₀ ε) U :=
    DifferentiableOn.analyticOnNhd (f := g N₀ ε)
      (fun z hz => (g_differentiableAt N₀ ε habs hz).differentiableWithinAt) hUo
  have hhA : ∀ z, AnalyticAt ℂ h z := fun z => differentiable_riemannZeta₁.analyticAt z
  have hh'A : ∀ z, AnalyticAt ℂ (deriv h) z := fun z => (hhA z).deriv
  set Ψ : ℂ → ℂ := fun z =>
    (z - 1) * deriv h z - h z + (z - 1) * h z * g N₀ ε z + h z ^ 2 with hΨ
  have hΨA : AnalyticOnNhd ℂ Ψ U := fun z hz =>
    ((((analyticAt_id.sub analyticAt_const).mul (hh'A z)).sub (hhA z)).add
      (((analyticAt_id.sub analyticAt_const).mul (hhA z)).mul (hgA z hz))).add ((hhA z).pow 2)
  have hΨ0 : Ψ =ᶠ[nhds 2] 0 := by
    have : {z : ℂ | 1 < z.re} ∈ nhds (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [this] with z hz
    have hz1 : z ≠ 1 := by rintro rfl; simp at hz
    have hζ : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hz
    have hg := g_eq N₀ ε hε hz
    rw [Psi.LSeries_a hz] at hg
    have hhz : h z = (z - 1) * riemannZeta z := by
      show riemannZeta₁ z = _
      rw [riemannZeta_eq_inv_sub_mul hz1]; field_simp [sub_ne_zero.mpr hz1]
    have hd := Psi.deriv_riemannZeta_eq hz1
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have key1 : (z - 1) * deriv h z - h z = (z - 1) ^ 2 * deriv riemannZeta z := by
      rw [hd]; field_simp; rfl
    have key2 : riemannZeta z * g N₀ ε z = -deriv riemannZeta z - riemannZeta z ^ 2 := by
      rw [hg]; field_simp
    simp only [hΨ, Pi.zero_apply]
    linear_combination key1 + (z - 1) ^ 2 * key2 +
      ((z - 1) * g N₀ ε z + h z + (z - 1) * riemannZeta z) * hhz
  have hEq := hΨA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hUc.isPreconnected (show (2:ℂ) ∈ U by simp [hU]) hΨ0
  intro hz
  have hρ : h s = 0 := by
    rw [riemannZeta_eq_inv_sub_mul hs1] at hz
    simpa [sub_ne_zero.mpr hs1] using hz
  set k : ℂ → ℂ := fun z => 1 - (z - 1) * g N₀ ε z - h z with hk
  have hloc : (fun z => (z - 1)) * deriv h =ᶠ[nhds s] h * k := by
    filter_upwards [hUo.mem_nhds hs] with z hz
    have := hEq hz
    simp only [hΨ, Pi.zero_apply] at this
    simp only [Pi.mul_apply, hk]
    linear_combination this
  have hkA : AnalyticAt ℂ k s :=
    (analyticAt_const.sub ((analyticAt_id.sub analyticAt_const).mul (hgA s hs))).sub (hhA s)
  have hlinA : AnalyticAt ℂ (fun z : ℂ => z - 1) s := by fun_prop
  have hord := analyticOrderAt_congr hloc
  rw [analyticOrderAt_mul hlinA (hh'A s),
    analyticOrderAt_mul (hhA s) hkA] at hord
  have hlin : analyticOrderAt (fun z : ℂ => z - 1) s = 0 :=
    hlinA.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hs1)
  rw [hlin, zero_add] at hord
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
      _ ≤ analyticOrderAt h s + analyticOrderAt k s := le_self_add
      _ = analyticOrderAt (deriv h) s := hord.symm
  exact absurd this (not_le.mpr (ENat.lt_add_one_iff hfin' |>.mpr le_rfl))

/-! ### The theorems -/

/-- **`ψ(n) − n` is not eventually of one sign**: for `ε ≠ 0`, `ε (ψ(n) − n) ≥ 0` cannot hold for
all `n ≥ N₀`. -/
theorem not_eventually_sign {N₀ : ℕ} {ε : ℝ} (hε : ε ≠ 0)
    (h : ∀ n, N₀ ≤ n → 0 ≤ ε * (Chebyshev.psi n - n)) : False := by
  have hb : ∀ n, 0 ≤ b N₀ ε n := by
    intro n
    simp only [b]
    split_ifs with hn
    · exact le_rfl
    · exact h n (not_lt.mp hn)
  obtain ⟨ρ, hρ0, hρre⟩ := riemannZeta_zeros_on_critical_line_infinite.nonempty
  have hρ1 : ρ ≠ 1 := by rintro rfl; norm_num at hρre
  exact riemannZeta_ne_zero N₀ ε hε hb (by rw [hρre]; norm_num) hρ1 hρ0

/-- **`ψ(n) − n` changes sign infinitely often**: `ψ(n) < n` for infinitely many `n`, and
`ψ(n) > n` for infinitely many `n`. -/
theorem psi_sub_sign_change :
    (∃ᶠ n : ℕ in atTop, Chebyshev.psi n < n) ∧ (∃ᶠ n : ℕ in atTop, (n : ℝ) < Chebyshev.psi n) := by
  constructor
  · rw [Nat.frequently_atTop_iff_infinite]
    intro hfin
    obtain ⟨N₀, hN₀⟩ := hfin.bddAbove
    refine not_eventually_sign (N₀ := N₀ + 1) (ε := 1) one_ne_zero fun n hn => ?_
    have : ¬ Chebyshev.psi n < n := fun hlt => by
      have := hN₀ (show n ∈ {n : ℕ | Chebyshev.psi n < n} from hlt); omega
    linarith [not_lt.mp this]
  · rw [Nat.frequently_atTop_iff_infinite]
    intro hfin
    obtain ⟨N₀, hN₀⟩ := hfin.bddAbove
    refine not_eventually_sign (N₀ := N₀ + 1) (ε := -1) (by norm_num) fun n hn => ?_
    have : ¬ (n : ℝ) < Chebyshev.psi n := fun hlt => by
      have := hN₀ (show n ∈ {n : ℕ | (n : ℝ) < Chebyshev.psi n} from hlt); omega
    linarith [not_lt.mp this]

end LeanClassics.PsiSign
