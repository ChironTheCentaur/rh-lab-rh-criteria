/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/LandauNonneg.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import Mathlib

open Complex LSeries

/-!
# Landau's theorem on Dirichlet series with nonnegative coefficients

* `landau_nonneg`: if `a n ≥ 0`, the abscissa of absolute convergence of `∑ a(n) n^{-s}` is a real
  number `σ`, then the L-series has no holomorphic extension to any set of the form
  `{Re s > σ} ∪ B(σ, r)`, `r > 0`: the real point `σ` is a singularity (Landau 1905).
* `abscissaOfAbsConv_le_of_differentiableOn`: consequently, if the L-series extends holomorphically
  to `{Re s > σ₀}`, the series converges absolutely on `Re s > σ₀`.

Proof. Put `p = σ + 1` and expand the extension `F` in its Taylor series at `p`; it converges on a
ball of radius `1 + η` for small `η > 0`, which lies inside `{Re s > σ} ∪ B(σ, r)`. At the real
point `y = σ − η/2`, with `c = p − y`, the derivatives `F⁽ⁿ⁾(p) = (−1)ⁿ ∑ a(k) (log k)ⁿ k^{-p}` give
`F(y) = ∑ₙ cⁿ/n! ∑ₖ a(k) (log k)ⁿ k^{-p}`, a double series of nonnegative terms. Summing over `n`
first, `∑ₙ (c log k)ⁿ/n! = k^c`, so `∑ₖ a(k) k^{-y}` converges: the abscissa is `≤ y < σ`.
-/

noncomputable section

namespace LeanClassics.LandauNonneg

open scoped Nat

/-- The iterated `logMul` of a real sequence. -/
lemma logMul_iterate (a : ℕ → ℝ) (n : ℕ) :
    logMul^[n] (fun k => (a k : ℂ)) = fun k : ℕ => ((Real.log k ^ n * a k : ℝ) : ℂ) := by
  induction n with
  | zero => funext k; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext k
    simp only [logMul, ← natCast_log]
    push_cast; ring

/-- The terms of a real L-series at a real point. -/
lemma term_ofReal (b : ℕ → ℝ) (x : ℝ) (k : ℕ) :
    term (fun k => (b k : ℂ)) x k = ((if k = 0 then 0 else b k * (k : ℝ) ^ (-x) : ℝ) : ℂ) := by
  rw [term_def]
  split_ifs with hk
  · simp
  · rw [Real.rpow_neg (Nat.cast_nonneg k), ← div_eq_mul_inv]
    push_cast
    rw [ofReal_cpow (Nat.cast_nonneg k)]
    simp

lemma summable_of_LSeriesSummable {b : ℕ → ℝ} {x : ℝ}
    (h : LSeriesSummable (fun k => (b k : ℂ)) x) :
    Summable fun k => if k = 0 then 0 else b k * (k : ℝ) ^ (-x) := by
  have : Summable fun k => ((if k = 0 then 0 else b k * (k : ℝ) ^ (-x) : ℝ) : ℂ) := by
    have e := funext (term_ofReal b x)
    unfold LSeriesSummable at h
    rwa [e] at h
  exact Complex.summable_ofReal.mp this

lemma LSeriesSummable_of_summable {b : ℕ → ℝ} {x : ℝ}
    (h : Summable fun k => if k = 0 then 0 else b k * (k : ℝ) ^ (-x)) :
    LSeriesSummable (fun k => (b k : ℂ)) x := by
  unfold LSeriesSummable
  rw [funext (term_ofReal b x)]
  exact Complex.summable_ofReal.mpr h

lemma LSeries_ofReal (b : ℕ → ℝ) (x : ℝ) :
    LSeries (fun k => (b k : ℂ)) x =
      ((∑' k, if k = 0 then 0 else b k * (k : ℝ) ^ (-x) : ℝ) : ℂ) := by
  rw [LSeries, Complex.ofReal_tsum]
  simp only [term_ofReal]

/-- A ball of radius `1 + η` about `σ + 1` lies in `{Re s > σ} ∪ B(σ, r)` once `3η < r²`. -/
lemma ball_subset {σ r η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hηr : 3 * η < r ^ 2) (hr : 0 < r) :
    Metric.ball ((σ + 1 : ℝ) : ℂ) (1 + η) ⊆ {s : ℂ | σ < s.re} ∪ Metric.ball (σ : ℂ) r := by
  intro z hz
  by_cases hre : σ < z.re
  · exact Or.inl hre
  right
  rw [Metric.mem_ball, dist_eq] at hz ⊢
  push Not at hre
  have h1 : ‖z - ((σ + 1 : ℝ) : ℂ)‖ ^ 2 = (z.re - σ - 1) ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have h2 : ‖z - (σ : ℂ)‖ ^ 2 = (z.re - σ) ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have h3 : ‖z - ((σ + 1 : ℝ) : ℂ)‖ ^ 2 < (1 + η) ^ 2 :=
    pow_lt_pow_left₀ hz (norm_nonneg _) two_ne_zero
  have h4 : ‖z - (σ : ℂ)‖ ^ 2 < r ^ 2 := by nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 hr.le h4

/-- The core of Landau's theorem: an extension past the real point `σ` forces absolute
convergence at some real `y < σ`. -/
theorem exists_summable_lt {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) {σ : ℝ}
    (hsum : ∀ x : ℝ, σ < x → LSeriesSummable (fun k => (a k : ℂ)) x)
    {F : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hF : DifferentiableOn ℂ F ({s : ℂ | σ < s.re} ∪ Metric.ball (σ : ℂ) r))
    (hFL : Set.EqOn F (LSeries fun k => (a k : ℂ)) {s : ℂ | σ < s.re}) :
    ∃ y : ℝ, y < σ ∧ LSeriesSummable (fun k => (a k : ℂ)) y := by
  set A : ℕ → ℂ := fun k => (a k : ℂ) with hA
  set η : ℝ := min 1 (r ^ 2 / 4) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηr : 3 * η < r ^ 2 := by
    have : η ≤ r ^ 2 / 4 := min_le_right _ _
    nlinarith [pow_pos hr 2]
  set p : ℝ := σ + 1 with hp
  set y : ℝ := σ - η / 2 with hy
  set c : ℝ := 1 + η / 2 with hc
  have hc0 : 0 ≤ c := by positivity
  have hyp : y - p = -c := by rw [hy, hp, hc]; ring
  refine ⟨y, by rw [hy]; linarith, ?_⟩
  -- abscissa of `A` is below `p`
  have habs : abscissaOfAbsConv A < (p : ℂ).re := by
    have hle : abscissaOfAbsConv A ≤ σ :=
      abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable hsum
    refine hle.trans_lt ?_
    simp only [ofReal_re]
    exact_mod_cast (show σ < p by rw [hp]; linarith)
  have hHalf : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hpmem : (p : ℂ) ∈ {s : ℂ | σ < s.re} := by simp [hp]
  -- Taylor expansion at `p`
  have hball := ball_subset (σ := σ) hη0 hη1 hηr hr
  have hymem : (y : ℂ) ∈ Metric.ball ((σ + 1 : ℝ) : ℂ) (1 + η) := by
    rw [Metric.mem_ball, dist_eq, ← ofReal_sub, norm_real, Real.norm_eq_abs, hy]
    rw [show σ - η / 2 - (σ + 1) = -(1 + η / 2) by ring, abs_neg, abs_of_pos (by positivity)]
    linarith
  have htaylor := Complex.hasSum_taylorSeries_on_ball (hF.mono hball) hymem
  -- the real coefficient sums
  set u : ℕ → ℕ → ℝ := fun n k =>
    if k = 0 then 0 else Real.log k ^ n * a k * (k : ℝ) ^ (-p) with hu
  have hu_nonneg : ∀ n k, 0 ≤ u n k := by
    intro n k
    simp only [hu]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg (pow_nonneg (Real.log_natCast_nonneg k) n) (ha k))
        (Real.rpow_nonneg (Nat.cast_nonneg k) _)
  have hu_summable : ∀ n, Summable (u n) := by
    intro n
    have hs : LSeriesSummable (logMul^[n] A) p :=
      LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using habs)
    rw [hA, logMul_iterate] at hs
    simpa [hu] using summable_of_LSeriesSummable hs
  have hderiv : ∀ n, iteratedDeriv n F p = (-1) ^ n * ((∑' k, u n k : ℝ) : ℂ) := by
    intro n
    rw [hFL.iteratedDeriv_of_isOpen hHalf n hpmem, LSeries_iteratedDeriv _ habs, hA,
      logMul_iterate, LSeries_ofReal]
  -- the double series
  set t : ℕ → ℕ → ℝ := fun n k => c ^ n / n ! * u n k with ht
  have ht_nonneg : ∀ n k, 0 ≤ t n k := fun n k =>
    mul_nonneg (div_nonneg (pow_nonneg hc0 n) (Nat.cast_nonneg _)) (hu_nonneg n k)
  have htaylor' : HasSum (fun n => ((c ^ n / n ! * ∑' k, u n k : ℝ) : ℂ)) (F y) := by
    have e : (fun n : ℕ => ((c ^ n / n ! * ∑' k, u n k : ℝ) : ℂ)) = fun n : ℕ =>
        ((n ! : ℂ))⁻¹ • ((y : ℂ) - ((σ + 1 : ℝ) : ℂ)) ^ n • iteratedDeriv n F ((σ + 1 : ℝ) : ℂ) := by
      funext n
      rw [show ((σ + 1 : ℝ) : ℂ) = (p : ℂ) from rfl, hderiv, ← ofReal_sub, hyp, smul_eq_mul,
        smul_eq_mul]
      set S : ℂ := ((∑' k, u n k : ℝ) : ℂ)
      rw [ofReal_mul, ofReal_div, ofReal_pow, ofReal_natCast, ofReal_neg, neg_pow]
      have h1 : ((-1 : ℂ)) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
      linear_combination (-(n ! : ℂ)⁻¹ * (c : ℂ) ^ n * S) * h1
    rw [e]
    exact htaylor
  have hrow : HasSum (fun n => ∑' k, t n k) (F y).re := by
    have := Complex.reCLM.hasSum htaylor'
    simp only [Complex.reCLM_apply, ofReal_re] at this
    simpa only [ht, tsum_mul_left] using this
  have hprod : Summable fun q : ℕ × ℕ => t q.1 q.2 :=
    (summable_prod_of_nonneg fun q => ht_nonneg q.1 q.2).mpr
      ⟨fun n => by simpa only [ht] using (hu_summable n).mul_left (c ^ n / n !), hrow.summable⟩
  have hcol := ((summable_prod_of_nonneg fun q => ht_nonneg q.2 q.1).mp hprod.prod_symm).2
  -- sum over `n` first
  have hcol_eq : ∀ k, ∑' n, t n k = if k = 0 then 0 else a k * (k : ℝ) ^ (-y) := by
    intro k
    by_cases hk : k = 0
    · simp [ht, hu, hk]
    have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have hexp : HasSum (fun n : ℕ => (c * Real.log k) ^ n / n !) ((k : ℝ) ^ c) := by
      rw [Real.rpow_def_of_pos hk0, mul_comm (Real.log k), Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp _
    have : (fun n => t n k) = fun n => a k * (k : ℝ) ^ (-p) * ((c * Real.log k) ^ n / n !) := by
      funext n
      simp only [ht, hu, hk, if_false]
      rw [mul_pow]; ring
    rw [this, tsum_mul_left, hexp.tsum_eq, if_neg hk, mul_assoc, ← Real.rpow_add hk0]
    congr 2
    rw [hy, hp, hc]; ring
  exact LSeriesSummable_of_summable (by simpa [hcol_eq] using hcol)

/-- **Landau's theorem.** A Dirichlet series with nonnegative coefficients whose abscissa of
absolute convergence is a real number `σ` has no holomorphic extension to `{Re s > σ} ∪ B(σ, r)`
for any `r > 0`. -/
theorem landau_nonneg {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) {σ : ℝ}
    (hσ : abscissaOfAbsConv (fun k => (a k : ℂ)) = σ)
    {F : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hF : DifferentiableOn ℂ F ({s : ℂ | σ < s.re} ∪ Metric.ball (σ : ℂ) r))
    (hFL : Set.EqOn F (LSeries fun k => (a k : ℂ)) {s : ℂ | σ < s.re}) : False := by
  obtain ⟨y, hyσ, hy⟩ := exists_summable_lt ha
    (fun x hx => LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simp [hσ]; exact_mod_cast hx))
    hr hF hFL
  have := hy.abscissaOfAbsConv_le
  rw [hσ] at this
  simp only [ofReal_re] at this
  exact absurd (EReal.coe_le_coe_iff.mp this) (not_le.mpr hyσ)

/-- **Landau's theorem, half-plane form.** If a Dirichlet series with nonnegative coefficients
converges absolutely somewhere and its sum extends holomorphically to `Re s > σ₀`, then it
converges absolutely on `Re s > σ₀`. -/
theorem abscissaOfAbsConv_le_of_differentiableOn {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) {σ₀ x : ℝ}
    (hx : LSeriesSummable (fun k => (a k : ℂ)) x)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {s : ℂ | σ₀ < s.re})
    (hFL : Set.EqOn F (LSeries fun k => (a k : ℂ)) {s : ℂ | x < s.re}) :
    abscissaOfAbsConv (fun k => (a k : ℂ)) ≤ σ₀ := by
  set A : ℕ → ℂ := fun k => (a k : ℂ)
  by_contra hlt
  push Not at hlt
  have hle : abscissaOfAbsConv A ≤ x := by simpa using hx.abscissaOfAbsConv_le
  -- the abscissa is a real number σ
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, abscissaOfAbsConv A = σ := by
    induction h : abscissaOfAbsConv A with
    | coe σ => exact ⟨σ, rfl⟩
    | bot => rw [h] at hlt; exact absurd hlt (not_lt.mpr bot_le)
    | top => rw [h] at hle; exact absurd hle (by simp)
  rw [hσ] at hlt hle
  have hσ0 : σ₀ < σ := EReal.coe_lt_coe_iff.mp hlt
  have hσx : σ ≤ x := EReal.coe_le_coe_iff.mp hle
  have hHalf : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hconn : IsPreconnected {s : ℂ | σ < s.re} := (convex_halfSpace_re_gt _).isPreconnected
  -- F agrees with the L-series on the whole half-plane Re s > σ
  have hFL' : Set.EqOn F (LSeries A) {s : ℂ | σ < s.re} := by
    have hFA : AnalyticOnNhd ℂ F {s : ℂ | σ < s.re} :=
      (hF.mono fun s hs => lt_trans hσ0 hs).analyticOnNhd hHalf
    have hLA : AnalyticOnNhd ℂ (LSeries A) {s : ℂ | σ < s.re} := by
      refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) hHalf
      exact (LSeries_hasDerivAt (f := A)
        (by simp [hσ]; exact_mod_cast hs)).differentiableAt.differentiableWithinAt
    refine hFA.eqOn_of_preconnected_of_eventuallyEq hLA hconn
      (show ((x + 1 : ℝ) : ℂ) ∈ {s : ℂ | σ < s.re} by simp; linarith) ?_
    have : {s : ℂ | x < s.re} ∈ nhds ((x + 1 : ℝ) : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [this] with s hs using hFL hs
  refine landau_nonneg ha hσ (r := σ - σ₀) (by linarith) ?_ hFL'
  refine hF.mono ?_
  rintro s (hs | hs)
  · exact lt_trans hσ0 hs
  · rw [Metric.mem_ball, dist_eq] at hs
    have := Complex.abs_re_le_norm (s - σ)
    simp only [sub_re, ofReal_re] at this
    show σ₀ < s.re
    have := neg_abs_le (s.re - σ)
    linarith

end LeanClassics.LandauNonneg
