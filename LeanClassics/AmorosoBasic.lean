/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/AmorosoBasic.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
Basic layer for Amoroso's criterion (`LeanClassics.Amoroso`).

`F N = ∏_{n=1}^{N} Φ_n` over `ℂ` (Φ_n the n-th cyclotomic polynomial) and `M n = ∑_{k ≤ n} μ(k)`.

* every root of `F N` is a root of unity, so `‖F(w)‖ ≤ ‖F(R w)‖` for `‖w‖ = 1 ≤ R`, and
  `(√r)^D ‖F(w)‖ ≤ ‖F(r w)‖ ≤ 2^D` for `‖w‖ = 1`, `0 < r ≤ 1` (`D` = number of roots);
* off the unit circle, `log ‖F(z)‖ = ∑_{d ≤ N} M(⌊N/d⌋) log ‖z^d − 1‖` (Möbius inversion of
  `∏_{d ∣ n} Φ_d = X^n − 1`);
* for `0 ≤ ρ < 1`, `log ‖1 − (ρ e^{iθ})^d‖ = −∑_{d ∣ k} (d/k) ρ^k cos kθ`.
-/
import Mathlib

open Polynomial Complex Finset

noncomputable section

namespace LeanClassics.Amoroso

/-- `F N = ∏_{n=1}^{N} Φ_n`, the product of the first `N` cyclotomic polynomials over `ℂ`. -/
def F (N : ℕ) : ℂ[X] := ∏ n ∈ Icc 1 N, cyclotomic n ℂ

/-- Amoroso's normalised height `h̃(P) = (1/2π) ∫_{−π}^{π} log⁺ ‖P(e^{iθ})‖ dθ`. -/
def height (P : ℂ[X]) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, Real.posLog ‖P.eval (exp (θ * I))‖

/-- The Mertens function `M(n) = ∑_{k=1}^{n} μ(k)`, real-valued. -/
def M (n : ℕ) : ℝ := ∑ k ∈ Icc 1 n, (ArithmeticFunction.moebius k : ℝ)

lemma abs_M_le (n : ℕ) : |M n| ≤ n := by
  unfold M
  calc |∑ k ∈ Icc 1 n, (ArithmeticFunction.moebius k : ℝ)|
      ≤ ∑ k ∈ Icc 1 n, |(ArithmeticFunction.moebius k : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Icc 1 n, (1 : ℝ) := sum_le_sum fun k _ => by
        have := ArithmeticFunction.abs_moebius_le_one (n := k)
        exact_mod_cast this
    _ = n := by simp

/-! ### Roots -/

lemma eval_cyclotomic_eq_prod {n : ℕ} (hn : 0 < n) (z : ℂ) :
    (cyclotomic n ℂ).eval z = ∏ μ ∈ primitiveRoots n ℂ, (z - μ) := by
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots (Complex.isPrimitiveRoot_exp n hn.ne')]
  simp [eval_prod]

lemma norm_of_mem_primitiveRoots {n : ℕ} (hn : 0 < n) {μ : ℂ} (h : μ ∈ primitiveRoots n ℂ) :
    ‖μ‖ = 1 :=
  ((mem_primitiveRoots hn).mp h).norm'_eq_one hn.ne'

lemma eval_F_eq_prod (N : ℕ) (z : ℂ) :
    (F N).eval z = ∏ n ∈ Icc 1 N, ∏ μ ∈ primitiveRoots n ℂ, (z - μ) := by
  rw [F, eval_prod]
  refine prod_congr rfl fun n hn => ?_
  exact eval_cyclotomic_eq_prod (by have := (mem_Icc.mp hn).1; omega) z

/-- The number of roots of `F N`, with multiplicity. -/
def D (N : ℕ) : ℕ := ∑ n ∈ Icc 1 N, (primitiveRoots n ℂ).card

lemma prod_const_eq_pow_D (N : ℕ) (c : ℝ) :
    ∏ n ∈ Icc 1 N, ∏ _μ ∈ primitiveRoots n ℂ, c = c ^ D N := by
  simp only [prod_const, D]
  exact prod_pow_eq_pow_sum _ _ _

/-- With `t = Re (w μ̄)`, `‖w − μ‖² = 2 − 2t` and `‖ρ w − μ‖² = ρ² + 1 − 2ρt` on the circle. -/
lemma normSq_smul_sub {w μ : ℂ} (hw : ‖w‖ = 1) (hμ : ‖μ‖ = 1) (ρ : ℝ) :
    ‖(ρ : ℂ) * w - μ‖ ^ 2 = ρ ^ 2 + 1 - 2 * ρ * (w * (starRingEnd ℂ) μ).re := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_ofReal,
    Complex.normSq_eq_norm_sq w, Complex.normSq_eq_norm_sq μ, hw, hμ,
    show (ρ : ℂ) * w * (starRingEnd ℂ) μ = (ρ : ℂ) * (w * (starRingEnd ℂ) μ) by ring,
    Complex.re_ofReal_mul]
  ring

lemma re_mul_conj_le {w μ : ℂ} (hw : ‖w‖ = 1) (hμ : ‖μ‖ = 1) : (w * (starRingEnd ℂ) μ).re ≤ 1 := by
  have := Complex.re_le_norm (w * (starRingEnd ℂ) μ)
  rwa [norm_mul, Complex.norm_conj, hw, hμ, one_mul] at this

/-- Outside the circle each root factor grows: `‖w − μ‖ ≤ ‖R w − μ‖` for `R ≥ 1`. -/
lemma norm_sub_le_norm_mul_sub {w μ : ℂ} (hw : ‖w‖ = 1) (hμ : ‖μ‖ = 1) {R : ℝ} (hR : 1 ≤ R) :
    ‖w - μ‖ ≤ ‖(R : ℂ) * w - μ‖ := by
  have h1 := normSq_smul_sub hw hμ 1
  have h2 := normSq_smul_sub hw hμ R
  simp only [Complex.ofReal_one, one_mul] at h1
  have ht := re_mul_conj_le hw hμ
  have : ‖w - μ‖ ^ 2 ≤ ‖(R : ℂ) * w - μ‖ ^ 2 := by rw [h1, h2]; nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this

/-- Inside the circle: `r ‖w − μ‖² ≤ ‖r w − μ‖²`. -/
lemma mul_normSq_le {w μ : ℂ} (hw : ‖w‖ = 1) (hμ : ‖μ‖ = 1) (r : ℝ) :
    r * ‖w - μ‖ ^ 2 ≤ ‖(r : ℂ) * w - μ‖ ^ 2 := by
  have h1 := normSq_smul_sub hw hμ 1
  have h2 := normSq_smul_sub hw hμ r
  simp only [Complex.ofReal_one, one_mul] at h1
  rw [h1, h2]; nlinarith [sq_nonneg (1 - r)]

lemma norm_mul_sub_le_two {w μ : ℂ} (hw : ‖w‖ = 1) (hμ : ‖μ‖ = 1) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) : ‖(r : ℂ) * w - μ‖ ≤ 2 := by
  calc ‖(r : ℂ) * w - μ‖ ≤ ‖(r : ℂ) * w‖ + ‖μ‖ := norm_sub_le _ _
    _ = r + 1 := by rw [norm_mul, hw, hμ, Complex.norm_real, Real.norm_of_nonneg hr0, mul_one]
    _ ≤ 2 := by linarith

lemma mem_roots_norm {N n : ℕ} (hn : n ∈ Icc 1 N) {μ : ℂ} (hμ : μ ∈ primitiveRoots n ℂ) :
    ‖μ‖ = 1 :=
  norm_of_mem_primitiveRoots (by have := (mem_Icc.mp hn).1; omega) hμ

theorem norm_eval_F_le_of_one_le (N : ℕ) {w : ℂ} (hw : ‖w‖ = 1) {R : ℝ} (hR : 1 ≤ R) :
    ‖(F N).eval w‖ ≤ ‖(F N).eval ((R : ℂ) * w)‖ := by
  rw [eval_F_eq_prod, eval_F_eq_prod, norm_prod, norm_prod]
  refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun n hn => ?_
  rw [norm_prod, norm_prod]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun μ hμ =>
    norm_sub_le_norm_mul_sub hw (mem_roots_norm hn hμ) hR

theorem sqrt_pow_mul_norm_eval_F_le (N : ℕ) {w : ℂ} (hw : ‖w‖ = 1) {r : ℝ} (hr : 0 ≤ r) :
    Real.sqrt r ^ D N * ‖(F N).eval w‖ ≤ ‖(F N).eval ((r : ℂ) * w)‖ := by
  rw [eval_F_eq_prod, eval_F_eq_prod, norm_prod, norm_prod, ← prod_const_eq_pow_D,
    ← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun n hn => ?_
  rw [norm_prod, norm_prod, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun μ hμ => ?_
  have h := mul_normSq_le hw (mem_roots_norm hn hμ) r
  have hs : (Real.sqrt r * ‖w - μ‖) ^ 2 ≤ ‖(r : ℂ) * w - μ‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hr]; exact h
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp hs

theorem norm_eval_F_le_two_pow (N : ℕ) {w : ℂ} (hw : ‖w‖ = 1) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) : ‖(F N).eval ((r : ℂ) * w)‖ ≤ 2 ^ D N := by
  rw [eval_F_eq_prod, norm_prod, ← prod_const_eq_pow_D]
  refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun n hn => ?_
  rw [norm_prod]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun μ hμ =>
    norm_mul_sub_le_two hw (mem_roots_norm hn hμ) hr0 hr1

lemma eval_cyclotomic_ne_zero {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : ‖z‖ ≠ 1) :
    (cyclotomic n ℂ).eval z ≠ 0 := by
  rw [eval_cyclotomic_eq_prod hn, prod_ne_zero_iff]
  intro μ hμ h
  rw [sub_eq_zero] at h
  exact hz (h ▸ norm_of_mem_primitiveRoots hn hμ)

lemma eval_F_ne_zero (N : ℕ) {z : ℂ} (hz : ‖z‖ ≠ 1) : (F N).eval z ≠ 0 := by
  rw [F, eval_prod, prod_ne_zero_iff]
  intro n hn
  exact eval_cyclotomic_ne_zero (by have := (mem_Icc.mp hn).1; omega) hz

lemma pow_sub_one_ne_zero {z : ℂ} (hz : ‖z‖ ≠ 1) {n : ℕ} (hn : 0 < n) : z ^ n - 1 ≠ 0 := by
  intro h
  rw [sub_eq_zero] at h
  have := congrArg norm h
  rw [norm_pow, norm_one] at this
  exact hz ((pow_eq_one_iff_of_nonneg (norm_nonneg z) hn.ne').mp this)

/-! ### Möbius inversion -/

/-- `∑_{n ≤ N} ∑_{ab = n} h a b = ∑_{b ≤ N} ∑_{a ≤ N/b} h a b`. -/
lemma sum_divisorsAntidiagonal_Icc {R : Type*} [AddCommMonoid R] (N : ℕ) (h : ℕ → ℕ → R) :
    ∑ n ∈ Icc 1 N, ∑ x ∈ n.divisorsAntidiagonal, h x.1 x.2 =
      ∑ b ∈ Icc 1 N, ∑ a ∈ Icc 1 (N / b), h a b := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun x _ => ⟨x.2.2, x.2.1⟩) (fun x _ => ⟨x.2 * x.1, (x.2, x.1)⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n, a, b⟩ hx
    simp only [mem_sigma, mem_Icc, Nat.mem_divisorsAntidiagonal] at hx ⊢
    obtain ⟨⟨hn1, hnN⟩, hab, -⟩ := hx
    subst hab
    have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at hn1)
    have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hn1)
    refine ⟨⟨hb, le_trans (Nat.le_mul_of_pos_left b ha) hnN⟩, ha, ?_⟩
    rw [Nat.le_div_iff_mul_le hb]; exact hnN
  · rintro ⟨b, a⟩ hx
    simp only [mem_sigma, mem_Icc, Nat.mem_divisorsAntidiagonal] at hx ⊢
    obtain ⟨⟨hb, hbN⟩, ha, haN⟩ := hx
    rw [Nat.le_div_iff_mul_le hb] at haN
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    all_goals first | trivial | exact Nat.mul_pos ha hb | positivity
  · rintro ⟨n, a, b⟩ hx
    simp only [mem_sigma, Nat.mem_divisorsAntidiagonal] at hx
    obtain ⟨-, hab, -⟩ := hx
    subst hab
    simp
  · rintro ⟨b, a⟩ _
    rfl
  · rintro ⟨n, a, b⟩ _
    rfl

/-- **Möbius form of `log ‖F N‖` off the unit circle.** -/
theorem log_norm_eval_F {z : ℂ} (hz : ‖z‖ ≠ 1) (N : ℕ) :
    Real.log ‖(F N).eval z‖ = ∑ d ∈ Icc 1 N, M (N / d) * Real.log ‖z ^ d - 1‖ := by
  set f : ℕ → ℝ := fun n => Real.log ‖(cyclotomic n ℂ).eval z‖ with hf
  set g : ℕ → ℝ := fun n => Real.log ‖z ^ n - 1‖ with hg
  have hfg : ∀ n > 0, ∑ i ∈ n.divisors, f i = g n := by
    intro n hn
    have := congrArg (fun p : ℂ[X] => Real.log ‖p.eval z‖) (prod_cyclotomic_eq_X_pow_sub_one hn ℂ)
    simp only [eval_prod, norm_prod, eval_sub, eval_pow, eval_X, eval_one] at this
    simp only [hf, hg]
    rw [← this, Real.log_prod]
    intro i hi
    exact norm_ne_zero_iff.mpr (eval_cyclotomic_ne_zero (Nat.pos_of_mem_divisors hi) hz)
  have hinv := ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq.mp hfg
  rw [F, eval_prod, norm_prod, Real.log_prod]
  · calc ∑ n ∈ Icc 1 N, f n
        = ∑ n ∈ Icc 1 N, ∑ x ∈ n.divisorsAntidiagonal,
            (ArithmeticFunction.moebius x.1 : ℝ) * g x.2 := by
          refine sum_congr rfl fun n hn => ?_
          rw [← hinv n (by have := (mem_Icc.mp hn).1; omega)]
          simp [zsmul_eq_mul]
      _ = ∑ b ∈ Icc 1 N, ∑ a ∈ Icc 1 (N / b), (ArithmeticFunction.moebius a : ℝ) * g b :=
          sum_divisorsAntidiagonal_Icc N fun a b => (ArithmeticFunction.moebius a : ℝ) * g b
      _ = ∑ d ∈ Icc 1 N, M (N / d) * Real.log ‖z ^ d - 1‖ := by
          refine sum_congr rfl fun b _ => ?_
          rw [← sum_mul, M]
  · intro n hn
    exact norm_ne_zero_iff.mpr
      (eval_cyclotomic_ne_zero (by have := (mem_Icc.mp hn).1; omega) hz)

/-! ### The logarithmic series -/

/-- `log ‖1 − w‖ = −∑ Re(w^j)/j` on the open unit disc. -/
lemma hasSum_log_norm_one_sub {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun j : ℕ => -((w ^ j).re / j)) (Real.log ‖1 - w‖) := by
  have h := Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log hw)
  rw [Complex.neg_re, Complex.log_re] at h
  have h' := h.neg
  rw [neg_neg] at h'
  refine h'.congr_fun fun j => ?_
  simp [Complex.div_natCast_re]

lemma re_pow_ofReal_mul_exp (ρ θ : ℝ) (m : ℕ) :
    (((ρ : ℂ) * exp (θ * I)) ^ m).re = ρ ^ m * Real.cos (m * θ) := by
  rw [mul_pow, ← Complex.exp_nat_mul, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  congr 1
  rw [show (m : ℂ) * (θ * I) = ((m * θ : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

/-- `ℓ ρ θ d = log ‖1 − (ρ e^{iθ})^d‖`. -/
def ℓ (ρ θ : ℝ) (d : ℕ) : ℝ := Real.log ‖1 - ((ρ : ℂ) * exp (θ * I)) ^ d‖

/-- The weight `d/k` on multiples `k` of `d`, zero elsewhere (and at `k = 0`). -/
def c (d k : ℕ) : ℝ := if d ∣ k then (d : ℝ) / k else 0

lemma c_zero (d : ℕ) : c d 0 = 0 := by simp [c]

lemma abs_c_le (d k : ℕ) : |c d k| ≤ d := by
  unfold c
  split_ifs with h
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    rw [abs_of_nonneg (by positivity)]
    exact div_le_self (Nat.cast_nonneg d) (by exact_mod_cast hk)
  · simp

lemma norm_ofReal_mul_exp {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : ℝ) : ‖(ρ : ℂ) * exp (θ * I)‖ = ρ := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ]

theorem hasSum_ℓ {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (θ : ℝ) {d : ℕ} (hd : 0 < d) :
    HasSum (fun k : ℕ => -(c d k * ρ ^ k * Real.cos (k * θ))) (ℓ ρ θ d) := by
  have hw : ‖((ρ : ℂ) * exp (θ * I)) ^ d‖ < 1 := by
    rw [norm_pow, norm_ofReal_mul_exp hρ0]
    exact pow_lt_one₀ hρ0 hρ1 hd.ne'
  have h := hasSum_log_norm_one_sub hw
  have hinj : Function.Injective (fun j : ℕ => d * j) := fun a b h =>
    Nat.eq_of_mul_eq_mul_left hd h
  rw [← hinj.hasSum_iff]
  · refine h.congr_fun fun j => ?_
    simp only [Function.comp_apply, c, dvd_mul_right, if_true]
    rw [← pow_mul, re_pow_ofReal_mul_exp]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    push_cast
    field_simp
  · intro k hk
    have : ¬ d ∣ k := by
      rintro ⟨j, rfl⟩; exact hk ⟨j, rfl⟩
    simp [c, this]

end LeanClassics.Amoroso
