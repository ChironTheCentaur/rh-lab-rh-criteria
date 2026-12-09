/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/HorocycleH2.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import Mathlib
import LeanClassics.HorocycleTotient
import LeanClassics.Unify

/-!
# Horocycle tangent, rung H2: no zero right of `b` gives the smoothed totient rate at `b`

The converse of `HorocycleTotient.zeroFreeRight_of_totientRateSome` (rung H1). Together
(`zeroFreeRight_iff_totientRateSome`): for every `b ≥ 0`, ζ has no zero with `Re s > b` iff for every test
weight `W` there is a constant `c_W` with `S_W(X) = ∑ φ(n) W(n/X) = c_W X² + O(X^{b+ε})` for every `ε > 0`.

Route (elementary; no contour integral, no explicit formula):

* **L1** `AV_bound`: Abel summation (Mathlib's `sum_mul_eq_sub_integral_mul₀`) turns a Mertens bound
  `|M(t)| ≤ C t^r` into `|A_V(Y)| ≤ K Y^r` for the smoothed Möbius sum `A_V(Y) = ∑ μ(k) V(k/Y)`.
* **L2** `S_eq_sum_AV`: `φ = μ * id` gives `S_W(X) = ∑_m m A_W(X/m)`.
* **L3** `trapezoid_sum`: the trapezoid rule with remainder `≤ (1/8) ∫ |f''|`, summed over `[1, N+1]`.
* **L4** `hasDerivAt_AV`: `d/dt A_V(X/t) = (1/t) A_{V₁}(X/t)` with `V₁(u) = u V'(u)` again a test weight, so
  `f(t) = t A_W(X/t)` has `f'' = (1/t)(A_{V₁} + A_{V₁₁})(X/t) = O(X^r t^{−1−r})` and `∫₁^∞ |f''| = O(X^r)`.
* **L5** `S_sub_isBigO`: `∫₁^∞ f = X² ∫_{1/X}^A h` with `h(s) = s A_W(1/s)`; the piece below `1/X` is `O(X^r)`,
  so `c_W = ∫₀^A h` (independent of `r`) and `S_W(X) − c_W X² = O(X^r)` for `0 < r ≤ 1`.
* **L6** `totientRateSome_of_zeroFreeRight`: the Mertens bound at `b + ε` is Littlewood's criterion at every `b`,
  `Unify.zeroFreeRight_iff_mertens_bound` (already in this library).

The constant `c_W` is not identified with `mainConst W = (6/π²) ∫ t W(t) dt` here, so the statement is in the
`TotientRateSome` form (which is the form H1 needs). Nothing here is claimed new: this is the textbook
Mellin/Möbius argument done by partial summation.
-/

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace LeanClassics.HorocycleTotient

variable {b : ℝ}

section trapezoid

open intervalIntegral

/-- Trapezoid rule with exact remainder on `[m, m+1]`. -/
lemma trapezoid {f f' f'' : ℝ → ℝ} (m : ℝ)
    (hf : ∀ t ∈ uIcc m (m + 1), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ uIcc m (m + 1), HasDerivAt f' (f'' t) t)
    (hc' : ContinuousOn f' (uIcc m (m + 1)))
    (hc : ContinuousOn f'' (uIcc m (m + 1))) :
    ∫ t in m..m + 1, f t = (f m + f (m + 1)) / 2 -
      (1 / 2) * ∫ t in m..m + 1, ((t - m) * (m + 1 - t)) * f'' t := by
  have hq : ∀ t ∈ uIcc m (m + 1), HasDerivAt (fun t => (t - m) * (m + 1 - t)) (2 * m + 1 - 2 * t) t := by
    intro t _
    have := ((hasDerivAt_id' t).sub_const m).mul ((hasDerivAt_id' t).const_sub (m + 1))
    convert this using 1; ring
  have hq' : ∀ t ∈ uIcc m (m + 1), HasDerivAt (fun t => 2 * m + 1 - 2 * t) (-2) t := by
    intro t _
    have := ((hasDerivAt_id' t).const_mul (2:ℝ)).const_sub (2 * m + 1)
    convert this using 1; ring
  have hcf : ContinuousOn f (uIcc m (m + 1)) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  -- ∫ q f'' = [q f'] - ∫ q' f'
  have h1 := integral_mul_deriv_eq_deriv_mul hq hf'
    ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable _ _)
    (hc.intervalIntegrable)
  -- ∫ q' f' = [q' f] - ∫ q'' f
  have h2 := integral_mul_deriv_eq_deriv_mul hq' hf
    (continuous_const.intervalIntegrable _ _) (hc'.intervalIntegrable)
  have hint : ∫ t in m..m + 1, (-2 : ℝ) * f t = -2 * ∫ t in m..m + 1, f t := by
    rw [intervalIntegral.integral_const_mul]
  rw [h1, h2, hint]
  ring


lemma trapezoid_err {f'' : ℝ → ℝ} (m : ℝ) (hc : ContinuousOn f'' (uIcc m (m + 1))) :
    |(1 / 2) * ∫ t in m..m + 1, ((t - m) * (m + 1 - t)) * f'' t| ≤
      (1 / 8) * ∫ t in m..m + 1, |f'' t| := by
  have hle : m ≤ m + 1 := by linarith
  have hb : ∀ᵐ t, t ∈ Ioc m (m + 1) → ‖((t - m) * (m + 1 - t)) * f'' t‖ ≤ (1 / 4) * |f'' t| := by
    refine Filter.Eventually.of_forall (fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    gcongr
    have h1 : 0 ≤ (t - m) * (m + 1 - t) := mul_nonneg (by linarith [ht.1]) (by linarith [ht.2])
    rw [abs_of_nonneg h1]
    nlinarith [sq_nonneg (t - m - 1 / 2)]
  have hint : IntervalIntegrable (fun t => (1 / 4) * |f'' t|) MeasureTheory.volume m (m + 1) :=
    (hc.abs.const_smul (1 / 4 : ℝ)).intervalIntegrable
  have := intervalIntegral.norm_integral_le_of_norm_le hle hb hint
  rw [intervalIntegral.integral_const_mul] at this
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
  rw [Real.norm_eq_abs] at this
  linarith

/-- Summed trapezoid rule on `[1, N+1]`. -/
lemma trapezoid_sum {f f' f'' : ℝ → ℝ}
    (hf : ∀ t, 1 ≤ t → HasDerivAt f (f' t) t)
    (hf' : ∀ t, 1 ≤ t → HasDerivAt f' (f'' t) t)
    (hc' : ContinuousOn f' (Ici 1)) (hc : ContinuousOn f'' (Ici 1)) (N : ℕ) :
    |∑ m ∈ Finset.range (N + 1), f (m + 1) - f 1 / 2 - f (N + 1) / 2 - ∫ t in (1:ℝ)..N + 1, f t| ≤
      (1 / 8) * ∫ t in (1:ℝ)..N + 1, |f'' t| := by
  induction N with
  | zero => simp; ring
  | succ N ih =>
    have hsub : uIcc ((N:ℝ) + 1) ((N:ℝ) + 1 + 1) ⊆ Ici 1 := by
      rw [uIcc_of_le (by linarith)]
      intro t ht; simp only [mem_Ici]; linarith [ht.1, (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
    have hsub0 : uIcc (1:ℝ) ((N:ℝ) + 1) ⊆ Ici 1 := by
      rw [uIcc_of_le (by linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)])]
      intro t ht; exact ht.1
    have hT := trapezoid ((N:ℝ) + 1) (fun t ht => hf t (hsub ht)) (fun t ht => hf' t (hsub ht))
      (hc'.mono hsub) (hc.mono hsub)
    have hE := trapezoid_err ((N:ℝ) + 1) (hc.mono hsub)
    have hcf : ContinuousOn f (Ici 1) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
    have hadd : (∫ t in (1:ℝ)..(N:ℝ) + 1, f t) + (∫ t in (N:ℝ) + 1..(N:ℝ) + 1 + 1, f t) =
        ∫ t in (1:ℝ)..(N:ℝ) + 1 + 1, f t :=
      intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume) ((hcf.mono hsub0).intervalIntegrable)
        ((hcf.mono hsub).intervalIntegrable)
    have hadd2 : (∫ t in (1:ℝ)..(N:ℝ) + 1, |f'' t|) + (∫ t in (N:ℝ) + 1..(N:ℝ) + 1 + 1, |f'' t|) =
        ∫ t in (1:ℝ)..(N:ℝ) + 1 + 1, |f'' t| :=
      intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume) ((hc.mono hsub0).abs.intervalIntegrable)
        ((hc.mono hsub).abs.intervalIntegrable)
    push_cast
    rw [Finset.sum_range_succ]
    set Q := ∫ t in (N:ℝ) + 1..(N:ℝ) + 1 + 1, ((t - ((N:ℝ) + 1)) * ((N:ℝ) + 1 + 1 - t)) * f'' t
    have heq : ∑ m ∈ Finset.range (N + 1), f (m + 1) + f ((N:ℝ) + 1 + 1) - f 1 / 2 -
        f ((N:ℝ) + 1 + 1) / 2 - ∫ t in (1:ℝ)..(N:ℝ) + 1 + 1, f t =
        (∑ m ∈ Finset.range (N + 1), f (m + 1) - f 1 / 2 - f (N + 1) / 2 -
          ∫ t in (1:ℝ)..N + 1, f t) + (1 / 2) * Q := by
      rw [← hadd, hT]; ring
    push_cast
    rw [heq, ← hadd2, mul_add]
    exact (abs_add_le _ _).trans (add_le_add ih hE)

end trapezoid

section mertens

variable {V W : ℝ → ℝ}

/-- Möbius as a real-valued sequence. -/
def muR (k : ℕ) : ℝ := (ArithmeticFunction.moebius k : ℝ)

/-- The Mertens function `M(t) = ∑_{k ≤ t} μ(k)`. -/
def Mert (t : ℝ) : ℝ := ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, muR k

/-- The smoothed Möbius sum `A_V(Y) = ∑ μ(k) V(k/Y)`. -/
def AV (V : ℝ → ℝ) (Y : ℝ) : ℝ := ∑' k : ℕ, muR k * V (k / Y)

lemma muR_zero : muR 0 = 0 := by simp [muR]

lemma AV_eq_sum {a A : ℝ} (hb : ∀ x, V x ≠ 0 → a ≤ x ∧ x ≤ A) {Y B : ℝ} (hY : 0 < Y)
    (hB : A * Y < B) : AV V Y = ∑ k ∈ Finset.Icc 0 ⌊B⌋₊, V (k / Y) * muR k := by
  unfold AV
  rw [tsum_eq_sum (s := Finset.Icc 0 ⌊B⌋₊)]
  · exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
  · intro k hk
    have hk' : ⌊B⌋₊ < k := by
      by_contra h; exact hk (Finset.mem_Icc.mpr ⟨Nat.zero_le _, not_lt.mp h⟩)
    have h1 : B < k := Nat.lt_of_floor_lt hk'
    have h2 : A < k / Y := by rw [lt_div_iff₀ hY]; linarith
    rw [eq_zero_of_bounds hb (Or.inl h2), mul_zero]

lemma deriv_eq_zero_of_gt {a A : ℝ} (hb : ∀ x, V x ≠ 0 → a ≤ x ∧ x ≤ A) {u : ℝ} (hu : A < u) :
    deriv V u = 0 := by
  have : V =ᶠ[𝓝 u] fun _ => (0:ℝ) := by
    filter_upwards [Ioi_mem_nhds hu] with x hx
    exact eq_zero_of_bounds hb (Or.inl hx)
  rw [this.deriv_eq, deriv_const]

/-- **L1.** A Mertens bound `|M(t)| ≤ C t^r` (`t ≥ 1`) gives `|A_V(Y)| ≤ K Y^r` for every `Y > 0`. -/
lemma AV_bound (hV : TestWeight V) {C r : ℝ} (hr : 0 ≤ r)
    (hM : ∀ t, 1 ≤ t → |Mert t| ≤ C * t ^ r) : ∃ K, ∀ Y, 0 < Y → |AV V Y| ≤ K * Y ^ r := by
  obtain ⟨a, A, ha, hA, hb⟩ := hV.exists_bounds
  have hdc : Continuous (deriv V) := hV.smooth.continuous_deriv (by simp)
  obtain ⟨Bd, hBd⟩ := hdc.bounded_above_of_compact_support hV.compact.deriv
  have hC0 : 0 ≤ C := by
    have := hM 1 le_rfl; rw [Real.one_rpow, mul_one] at this; exact (abs_nonneg _).trans this
  have hBd0 : 0 ≤ Bd := (norm_nonneg _).trans (hBd 0)
  refine ⟨Bd * C * A ^ r * (A + 1), fun Y hY => ?_⟩
  set B := (A + 1) * Y with hBdef
  have hB : A * Y < B := by rw [hBdef]; nlinarith
  have hdiffV : Differentiable ℝ V := hV.smooth.differentiable (by simp)
  have hfd : ∀ t, HasDerivAt (fun t => V (t / Y)) (deriv V (t / Y) * (1 / Y)) t := by
    intro t
    have := (hdiffV (t / Y)).hasDerivAt.comp t ((hasDerivAt_id t).div_const Y)
    simpa [Function.comp_def, div_eq_mul_inv] using this
  have hfderiv : ∀ t, deriv (fun t => V (t / Y)) t = deriv V (t / Y) * (1 / Y) :=
    fun t => (hfd t).deriv
  have hcont : Continuous (fun t => deriv V (t / Y) * (1 / Y)) :=
    (hdc.comp (continuous_id.div_const Y)).mul continuous_const
  have habel := sum_mul_eq_sub_integral_mul₀ muR muR_zero B (f := fun t => V (t / Y))
    (fun t _ => (hfd t).differentiableAt)
    (by rw [show deriv (fun t => V (t / Y)) = _ from funext hfderiv]
        exact hcont.integrableOn_Icc)
  have hVB : V (B / Y) = 0 := by
    apply eq_zero_of_bounds hb; left
    rw [hBdef, mul_div_assoc, div_self hY.ne', mul_one]; linarith
  rw [AV_eq_sum hb hY hB, habel, hVB, zero_mul, zero_sub, abs_neg]
  have hpt : ∀ t ∈ Ioc 1 B, ‖deriv (fun t => V (t / Y)) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, muR k‖ ≤
      Bd / Y * (C * (A * Y) ^ r) := by
    intro t ht
    rw [hfderiv, norm_mul, norm_mul]
    change ‖deriv V (t / Y)‖ * ‖1 / Y‖ * ‖Mert t‖ ≤ _
    by_cases htA : A < t / Y
    · rw [deriv_eq_zero_of_gt hb htA, norm_zero, zero_mul, zero_mul]; positivity
    · push Not at htA
      have htY : t ≤ A * Y := by rwa [div_le_iff₀ hY] at htA
      have ht1 : 1 ≤ t := ht.1.le
      rw [Real.norm_eq_abs (Mert t), Real.norm_eq_abs (1 / Y), abs_of_pos (by positivity)]
      have hm : |Mert t| ≤ C * (A * Y) ^ r :=
        (hM t ht1).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by linarith) htY hr) hC0)
      calc ‖deriv V (t / Y)‖ * (1 / Y) * |Mert t| ≤ Bd * (1 / Y) * (C * (A * Y) ^ r) := by
            gcongr
            · exact hBd _
        _ = Bd / Y * (C * (A * Y) ^ r) := by ring
  have hvol : volume (Ioc (1:ℝ) B) < ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  have hI := norm_setIntegral_le_of_norm_le_const hvol hpt
  rw [Real.norm_eq_abs] at hI
  refine hI.trans ?_
  have hvr : volume.real (Ioc (1:ℝ) B) ≤ B := by
    rw [Real.volume_real_Ioc]
    exact max_le (by linarith) (by positivity)
  calc Bd / Y * (C * (A * Y) ^ r) * volume.real (Ioc (1:ℝ) B)
      ≤ Bd / Y * (C * (A * Y) ^ r) * B := by gcongr
    _ = Bd * C * A ^ r * (A + 1) * Y ^ r := by
      rw [Real.mul_rpow hA.le hY.le, hBdef]; field_simp
    
/-- `φ = μ * id`. -/
lemma totient_eq_sum (n : ℕ) :
    (n.totient : ℝ) = ∑ p ∈ n.divisorsAntidiagonal, muR p.1 * (p.2 : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h := (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq (R := ℝ)
    (f := fun n => (n.totient : ℝ)) (g := fun n => (n : ℝ))).mp
    (fun n _ => by exact_mod_cast Nat.sum_totient n) n hn
  rw [← h]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  simp [muR, zsmul_eq_mul]

/-- **L2.** `S_W(X) = ∑_m m A_W(X/m)` (finite form). -/
lemma S_eq_sum_AV {a A : ℝ} (hb : ∀ x, W x ≠ 0 → a ≤ x ∧ x ≤ A) {X : ℝ} (hX : 0 < X) {N : ℕ}
    (hN : A * X < N) : S W X = ∑ m ∈ Finset.range N, (m : ℝ) * AV W (X / m) := by
  set F : ℕ × ℕ → ℝ := fun p => muR p.1 * (p.2 : ℝ) * W ((p.1 * p.2 : ℕ) / X) with hF
  have hNX : A < N / X := by rw [lt_div_iff₀ hX]; exact hN
  -- right side as a double sum
  have hR : ∀ m ∈ Finset.range N, (m : ℝ) * AV W (X / m) = ∑ d ∈ Finset.range N, F (d, m) := by
    intro m _
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [hF]
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    unfold AV
    rw [tsum_eq_sum (s := Finset.range N), Finset.mul_sum]
    · refine Finset.sum_congr rfl (fun d _ => ?_)
      simp only [hF]; push_cast
      rw [div_div_eq_mul_div]; ring
    · intro d hd
      rw [Finset.mem_range, not_lt] at hd
      have : A < d / (X / m) := by
        rw [div_div_eq_mul_div]
        refine lt_of_lt_of_le hNX ?_
        rw [div_le_div_iff_of_pos_right hX]
        have : (N:ℝ) ≤ d := by exact_mod_cast hd
        have : (1:ℝ) ≤ m := by exact_mod_cast hm
        nlinarith
      rw [eq_zero_of_bounds hb (Or.inl this), mul_zero]
  rw [Finset.sum_congr rfl hR, ← Finset.sum_product_right']
  -- left side as a double sum over divisor pairs
  rw [S_eq_sum hb hX hN]
  have hL : ∀ n ∈ Finset.range N, (n.totient : ℝ) * W (n / X) =
      ∑ p ∈ n.divisorsAntidiagonal, F p := by
    intro n _
    rw [totient_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    rw [Nat.mem_divisorsAntidiagonal] at hp
    simp only [hF, hp.1]
  rw [Finset.sum_congr rfl hL]
  set s' := (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 * p.2 < N)
  have hmaps : ∀ p ∈ s', p.1 * p.2 ∈ Finset.range N := by
    intro p hp; simp only [s', Finset.mem_filter] at hp; exact Finset.mem_range.mpr hp.2
  have hF0 : ∀ p : ℕ × ℕ, p.1 * p.2 = 0 → F p = 0 := by
    intro p hp
    rcases Nat.mul_eq_zero.mp hp with h | h
    · simp [hF, h, muR]
    · simp [hF, h]
  have hfib : ∀ n ∈ Finset.range N, ∑ p ∈ n.divisorsAntidiagonal, F p =
      ∑ p ∈ s'.filter (fun p => p.1 * p.2 = n), F p := by
    intro n hn
    rw [Finset.mem_range] at hn
    apply Finset.sum_subset
    · intro p hp
      rw [Nat.mem_divisorsAntidiagonal] at hp
      simp only [s', Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨⟨?_, ?_⟩, by omega⟩, hp.1⟩
      · exact lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hp.2) ⟨p.2, hp.1.symm⟩) hn
      · exact lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hp.2) ⟨p.1, by rw [← hp.1]; ring⟩) hn
    · intro p hp hnot
      simp only [Finset.mem_filter] at hp
      rw [Nat.mem_divisorsAntidiagonal] at hnot
      have : n = 0 := by by_contra h; exact hnot ⟨hp.2, h⟩
      exact hF0 p (hp.2.trans this)
  rw [Finset.sum_congr rfl hfib, Finset.sum_fiberwise_of_maps_to hmaps]
  simp only [Prod.mk.eta]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro p _ hp
  simp only [Finset.mem_filter, not_and, not_lt] at hp
  have hp' := hp ‹_›
  simp only [hF]
  have : A < ((p.1 * p.2 : ℕ) : ℝ) / X := by
    refine lt_of_lt_of_le hNX ?_
    rw [div_le_div_iff_of_pos_right hX]; exact_mod_cast hp'
  rw [eq_zero_of_bounds hb (Or.inl this), mul_zero]

lemma deriv_eq_zero_of_lt {a A : ℝ} (hb : ∀ x, V x ≠ 0 → a ≤ x ∧ x ≤ A) {u : ℝ} (hu : u < a) :
    deriv V u = 0 := by
  have : V =ᶠ[𝓝 u] fun _ => (0:ℝ) := by
    filter_upwards [Iio_mem_nhds hu] with x hx
    exact eq_zero_of_bounds hb (Or.inr hx)
  rw [this.deriv_eq, deriv_const]

/-- `V₁(u) = u V'(u)`: the weight produced by differentiating `A_V(X/t)` in `t`. -/
def V1 (V : ℝ → ℝ) : ℝ → ℝ := fun u => u * deriv V u

lemma V1_bounds {a A : ℝ} (hb : ∀ x, V x ≠ 0 → a ≤ x ∧ x ≤ A) :
    ∀ x, V1 V x ≠ 0 → a ≤ x ∧ x ≤ A := by
  intro x hx
  by_contra h
  rw [not_and_or, not_le, not_le] at h
  apply hx
  rcases h with h | h
  · simp [V1, deriv_eq_zero_of_lt hb h]
  · simp [V1, deriv_eq_zero_of_gt hb h]

lemma TestWeight.V1 (hV : TestWeight V) : TestWeight (V1 V) where
  smooth := contDiff_id.mul (contDiff_infty_iff_deriv.mp hV.smooth).2
  compact := hV.compact.deriv.mul_left
  pos := by
    intro x hx
    have : x ∈ tsupport (deriv V) := tsupport_mul_subset_right hx
    exact hV.pos (tsupport_deriv_subset this)

lemma AV_div_eq_sum {a A : ℝ} (hb : ∀ x, V x ≠ 0 → a ≤ x ∧ x ≤ A) {X t : ℝ} (hX : 0 < X)
    (ht : 0 < t) {N : ℕ} (hN : A * X < N * t) :
    AV V (X / t) = ∑ k ∈ Finset.range N, muR k * V (k * t / X) := by
  unfold AV
  rw [tsum_eq_sum (s := Finset.range N)]
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [div_div_eq_mul_div]
  · intro k hk
    rw [Finset.mem_range, not_lt] at hk
    have : A < k / (X / t) := by
      rw [div_div_eq_mul_div, lt_div_iff₀ hX]
      have : (N:ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    rw [eq_zero_of_bounds hb (Or.inl this), mul_zero]

/-- **L4 (derivative).** `d/dt A_V(X/t) = (1/t) A_{V₁}(X/t)`. -/
lemma hasDerivAt_AV (hV : TestWeight V) {X t : ℝ} (hX : 0 < X) (ht : 0 < t) :
    HasDerivAt (fun t => AV V (X / t)) ((1 / t) * AV (V1 V) (X / t)) t := by
  obtain ⟨a, A, ha, hA, hb⟩ := hV.exists_bounds
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * A * X / t)
  have hN' : ∀ t', t / 2 < t' → A * X < N * t' := by
    intro t' ht'
    have h1 : 2 * A * X < N * t := by rwa [div_lt_iff₀ ht] at hN
    have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith
  have hev : (fun t => AV V (X / t)) =ᶠ[𝓝 t]
      fun t' => ∑ k ∈ Finset.range N, muR k * V (k * t' / X) := by
    filter_upwards [Ioi_mem_nhds (by linarith : t / 2 < t)] with t' ht'
    exact AV_div_eq_sum hb hX (by linarith [mem_Ioi.mp ht']) (hN' t' ht')
  rw [AV_div_eq_sum (V1_bounds hb) hX ht (hN' t (by linarith)), Finset.mul_sum]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  apply HasDerivAt.fun_sum
  intro k _
  have hd : HasDerivAt (fun t' => V (k * t' / X)) (deriv V (k * t / X) * (k / X)) t := by
    have h1 : HasDerivAt (fun t' : ℝ => (k:ℝ) * t' / X) (k / X) t := by
      simpa using ((hasDerivAt_id t).const_mul (k:ℝ)).div_const X
    exact ((hV.smooth.differentiable (by simp)) _).hasDerivAt.comp t h1
  convert hd.const_mul (muR k) using 1
  simp only [V1]; field_simp

lemma AV_eq_zero_of_lt {a A : ℝ} (hb : ∀ x, V x ≠ 0 → a ≤ x ∧ x ≤ A) {Y : ℝ} (hY : 0 < Y)
    (h : A * Y < 1) : AV V Y = 0 := by
  have hA : A * Y < (A * Y + 1) / 2 := by linarith
  rw [AV_eq_sum hb hY hA]
  have : ⌊(A * Y + 1) / 2⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
  rw [this]; simp [muR]

lemma AV_eq_zero_of_nonpos {a A : ℝ} (ha : 0 < a) (hb : ∀ x, V x ≠ 0 → a ≤ x ∧ x ≤ A) {Y : ℝ}
    (hY : Y ≤ 0) : AV V Y = 0 := by
  unfold AV
  have : ∀ k : ℕ, muR k * V (k / Y) = 0 := by
    intro k
    have : (k:ℝ) / Y < a :=
      lt_of_le_of_lt (div_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) hY) ha
    rw [eq_zero_of_bounds hb (Or.inr this), mul_zero]
  simp [this]

lemma nonneg_of_AV_bound {K r : ℝ} (h : ∀ Y, 0 < Y → |AV V Y| ≤ K * Y ^ r) : 0 ≤ K := by
  have := h 1 one_pos; rw [Real.one_rpow, mul_one] at this; exact (abs_nonneg _).trans this

/-- The main-term density `h(s) = s A_W(1/s)`; `c_W = ∫₀^A h`. -/
def hfun (W : ℝ → ℝ) (s : ℝ) : ℝ := s * AV W (1 / s)

lemma continuousOn_hfun (hW : TestWeight W) : ContinuousOn (hfun W) (Ioi 0) := by
  intro s hs
  have := (hasDerivAt_AV hW one_pos hs).continuousAt
  exact (continuousAt_id.mul this).continuousWithinAt

lemma hfun_bound {K r : ℝ} (hK : ∀ Y, 0 < Y → |AV W Y| ≤ K * Y ^ r) {s : ℝ} (hs : 0 < s) :
    |hfun W s| ≤ K * s ^ (1 - r) := by
  unfold hfun
  rw [abs_mul, abs_of_pos hs]
  have h1 := hK (1 / s) (by positivity)
  rw [Real.div_rpow zero_le_one hs.le, Real.one_rpow] at h1
  rw [Real.rpow_sub hs, Real.rpow_one]
  calc s * |AV W (1 / s)| ≤ s * (K * (1 / s ^ r)) := by gcongr
    _ = K * (s / s ^ r) := by ring

lemma hfun_eq_zero {a A : ℝ} (ha : 0 < a) (hA : 0 < A) (hb : ∀ x, W x ≠ 0 → a ≤ x ∧ x ≤ A) {s : ℝ}
    (hs : s ≤ 0 ∨ A < s) : hfun W s = 0 := by
  unfold hfun
  rcases hs with hs | hs
  · rcases hs.lt_or_eq with hs | hs
    · rw [AV_eq_zero_of_nonpos ha hb (by rw [one_div]; exact (inv_neg''.mpr hs).le), mul_zero]
    · rw [hs, zero_mul]
  · have hs0 : 0 < s := hA.trans hs
    rw [AV_eq_zero_of_lt hb (by positivity) (by rw [mul_one_div, div_lt_one hs0]; exact hs),
      mul_zero]

lemma hfun_intervalIntegrable (hW : TestWeight W) {a A : ℝ} (ha : 0 < a) (hA : 0 < A)
    (hb : ∀ x, W x ≠ 0 → a ≤ x ∧ x ≤ A) {K r : ℝ} (hr1 : r ≤ 1)
    (hK : ∀ Y, 0 < Y → |AV W Y| ≤ K * Y ^ r) (u v : ℝ) :
    IntervalIntegrable (hfun W) volume u v := by
  have hK0 : 0 ≤ K := nonneg_of_AV_bound hK
  have hmeas : AEStronglyMeasurable (hfun W) volume := by
    have : (Ioi (0:ℝ)).indicator (hfun W) = hfun W := by
      funext s
      by_cases hs : s ∈ Ioi (0:ℝ)
      · rw [indicator_of_mem hs]
      · rw [indicator_of_notMem hs, hfun_eq_zero ha hA hb (Or.inl (not_lt.mp hs))]
    rw [← this]
    exact (aestronglyMeasurable_indicator_iff measurableSet_Ioi).mpr
      ((continuousOn_hfun hW).aestronglyMeasurable measurableSet_Ioi)
  have hbd : ∀ s, ‖hfun W s‖ ≤ K * A ^ (1 - r) := by
    intro s
    rw [Real.norm_eq_abs]
    by_cases h : 0 < s ∧ s ≤ A
    · refine (hfun_bound hK h.1).trans ?_
      gcongr
      · linarith
      · exact h.2
    · have : s ≤ 0 ∨ A < s := by
        rcases not_and_or.mp h with h | h
        · exact Or.inl (not_lt.mp h)
        · exact Or.inr (not_le.mp h)
      rw [hfun_eq_zero ha hA hb this, abs_zero]; positivity
  rw [intervalIntegrable_iff]
  exact Measure.integrableOn_of_bounded (by rw [uIoc]; exact measure_Ioc_lt_top.ne) hmeas
    (Filter.Eventually.of_forall hbd)

/-- **L5 + assembly.** A Mertens bound `|M(t)| ≤ C t^r` (`0 < r ≤ 1`) gives
`S_W(X) = c_W X² + O(X^r)` with `c_W = ∫₀^A s A_W(1/s) ds`, a constant that does not depend on `r`. -/
theorem S_sub_isBigO (hW : TestWeight W) {a A : ℝ} (ha : 0 < a) (hA : 0 < A)
    (hb : ∀ x, W x ≠ 0 → a ≤ x ∧ x ≤ A) {C r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hM : ∀ t, 1 ≤ t → |Mert t| ≤ C * t ^ r) :
    (fun X => S W X - (∫ s in (0:ℝ)..A, hfun W s) * X ^ 2) =O[atTop] fun X => X ^ r := by
  obtain ⟨K0, hK0⟩ := AV_bound hW hr0.le hM
  obtain ⟨K1, hK1⟩ := AV_bound hW.V1 hr0.le hM
  obtain ⟨K2, hK2⟩ := AV_bound hW.V1.V1 hr0.le hM
  have hK0n := nonneg_of_AV_bound hK0
  have hK1n := nonneg_of_AV_bound hK1
  have hK2n := nonneg_of_AV_bound hK2
  have hII := hfun_intervalIntegrable hW ha hA hb hr1 hK0
  refine Asymptotics.isBigO_iff.mpr ⟨(K1 + K2) / (8 * r) + K0 / 2 + K0, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with X hX1
  have hX : 0 < X := by linarith
  set N := ⌈A * X⌉₊ with hNdef
  have hN : A * X ≤ N := Nat.le_ceil _
  set fX : ℝ → ℝ := fun t => t * AV W (X / t) with hfX
  set f1 : ℝ → ℝ := fun t => AV W (X / t) + AV (V1 W) (X / t) with hf1
  set f2 : ℝ → ℝ := fun t => (1 / t) * AV (V1 W) (X / t) + (1 / t) * AV (V1 (V1 W)) (X / t)
    with hf2
  have hd1 : ∀ t, 1 ≤ t → HasDerivAt fX (f1 t) t := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have := (hasDerivAt_id t).mul (hasDerivAt_AV hW hX ht0)
    convert this using 1
    · rfl
    show AV W (X / t) + AV (V1 W) (X / t) = 1 * AV W (X / t) + t * (1 / t * AV (V1 W) (X / t))
    field_simp
  have hd2 : ∀ t, 1 ≤ t → HasDerivAt f1 (f2 t) t := by
    intro t ht
    have ht0 : 0 < t := by linarith
    exact (hasDerivAt_AV hW hX ht0).add (hasDerivAt_AV hW.V1 hX ht0)
  have hc1 : ContinuousOn f1 (Ici 1) := fun t ht => (hd2 t ht).continuousAt.continuousWithinAt
  have hc2 : ContinuousOn f2 (Ici 1) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
    have hinv : ContinuousAt (fun t : ℝ => 1 / t) t :=
      continuousAt_const.div continuousAt_id ht0.ne'
    exact ((hinv.mul (hasDerivAt_AV hW.V1 hX ht0).continuousAt).add
      (hinv.mul (hasDerivAt_AV hW.V1.V1 hX ht0).continuousAt)).continuousWithinAt
  have htrap := trapezoid_sum hd1 hd2 hc1 hc2 N
  -- the sum is `S`
  have hsum : S W X = ∑ m ∈ Finset.range (N + 1), fX (m + 1) := by
    rw [S_eq_sum_AV hb hX (N := N + 1 + 1) (by push_cast; linarith), Finset.sum_range_succ']
    simp [hfX]
  have hfN : fX (N + 1) = 0 := by
    simp only [hfX]
    rw [AV_eq_zero_of_lt hb (by positivity), mul_zero]
    rw [mul_div_assoc', div_lt_one (by positivity)]; linarith
  have hf1v : fX 1 = AV W X := by
    show (1:ℝ) * AV W (X / 1) = AV W X; rw [div_one, one_mul]
  -- the integral is `X² ∫ h`
  have hint : ∫ t in (1:ℝ)..N + 1, fX t = X ^ 2 * ∫ s in 1 / X..(N + 1) / X, hfun W s := by
    have h := intervalIntegral.integral_comp_mul_left fX (c := X) hX.ne' (a := 1 / X)
      (b := (N + 1) / X)
    have e1 : X * (1 / X) = 1 := by field_simp
    have e2 : X * ((N + 1) / X) = N + 1 := by field_simp
    rw [e1, e2] at h
    have e3 : ∀ x, fX (X * x) = X * hfun W x := by
      intro x; simp only [hfX, hfun]; rw [div_mul_cancel_left₀ hX.ne', one_div]; ring
    simp only [e3, intervalIntegral.integral_const_mul, smul_eq_mul] at h
    field_simp at h ⊢
    linarith
  have hNX : A < (N + 1) / X := by rw [lt_div_iff₀ hX]; linarith
  have hsplit : ∫ s in 1 / X..(N + 1) / X, hfun W s =
      (∫ s in (0:ℝ)..A, hfun W s) - ∫ s in (0:ℝ)..1 / X, hfun W s := by
    rw [← intervalIntegral.integral_interval_sub_left (hII 0 ((N + 1) / X)) (hII 0 (1 / X)),
      ← intervalIntegral.integral_add_adjacent_intervals (hII 0 A) (hII A ((N + 1) / X))]
    have : ∫ s in A..(N + 1) / X, hfun W s = 0 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ)), intervalIntegral.integral_zero]
      refine Filter.Eventually.of_forall (fun s hs => ?_)
      rw [uIoc_of_le hNX.le] at hs
      exact hfun_eq_zero ha hA hb (Or.inr hs.1)
    rw [this, add_zero]
  -- tail bound
  have htail : |∫ s in (0:ℝ)..1 / X, hfun W s| ≤ K0 * (1 / X) ^ (1 - r) * |1 / X - 0| := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun s hs => ?_)
    rw [uIoc_of_le (by positivity)] at hs
    rw [Real.norm_eq_abs]
    refine (hfun_bound hK0 hs.1).trans ?_
    gcongr
    · exact hs.1.le
    · exact hs.2
  have htail' : X ^ 2 * (K0 * (1 / X) ^ (1 - r) * |1 / X - 0|) = K0 * X ^ r := by
    rw [sub_zero, abs_of_pos (by positivity), Real.div_rpow zero_le_one hX.le, Real.one_rpow,
      Real.rpow_sub hX, Real.rpow_one]
    field_simp
  -- trapezoid error bound
  have hf2b : ∀ t ∈ Icc (1:ℝ) (N + 1), |f2 t| ≤ (K1 + K2) * X ^ r * t ^ (-r - 1) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le one_pos ht.1
    have e : t ^ (-r - 1) = 1 / t * (1 / t ^ r) := by
      rw [Real.rpow_sub ht0, Real.rpow_neg ht0.le, Real.rpow_one]; field_simp
    rw [e]
    have b1 := hK1 (X / t) (by positivity)
    have b2 := hK2 (X / t) (by positivity)
    rw [Real.div_rpow hX.le ht0.le] at b1 b2
    calc |f2 t| ≤ |1 / t * AV (V1 W) (X / t)| + |1 / t * AV (V1 (V1 W)) (X / t)| := abs_add_le _ _
      _ = 1 / t * |AV (V1 W) (X / t)| + 1 / t * |AV (V1 (V1 W)) (X / t)| := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / t)]
      _ ≤ 1 / t * (K1 * (X ^ r / t ^ r)) + 1 / t * (K2 * (X ^ r / t ^ r)) := by gcongr
      _ = (K1 + K2) * X ^ r * (1 / t * (1 / t ^ r)) := by ring
  have hNpos : (1:ℝ) ≤ N + 1 := by linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  have h0notin : (0:ℝ) ∉ uIcc 1 ((N:ℝ) + 1) := by
    rw [uIcc_of_le hNpos]; intro h; linarith [h.1]
  have hrpow_int : ∫ t in (1:ℝ)..N + 1, t ^ (-r - 1) ≤ 1 / r := by
    rw [integral_rpow (Or.inr ⟨by linarith, h0notin⟩)]
    have e : -r - 1 + 1 = -r := by ring
    rw [e, Real.one_rpow]
    have : 0 ≤ ((N:ℝ) + 1) ^ (-r) := by positivity
    rw [div_neg, ← neg_div, neg_sub]
    exact div_le_div_of_nonneg_right (by linarith) hr0.le
  have herr : ∫ t in (1:ℝ)..N + 1, |f2 t| ≤ (K1 + K2) * X ^ r * (1 / r) := by
    calc ∫ t in (1:ℝ)..N + 1, |f2 t| ≤ ∫ t in (1:ℝ)..N + 1, (K1 + K2) * X ^ r * t ^ (-r - 1) := by
          apply intervalIntegral.integral_mono_on hNpos
          · exact ((hc2.mono (by intro t ht; exact ht.1)).abs).intervalIntegrable_of_Icc hNpos
          · exact (intervalIntegral.intervalIntegrable_rpow (Or.inr h0notin)).const_mul _
          · exact hf2b
      _ = (K1 + K2) * X ^ r * ∫ t in (1:ℝ)..N + 1, t ^ (-r - 1) := by
          rw [intervalIntegral.integral_const_mul]
      _ ≤ _ := by gcongr
  -- assemble
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : (0:ℝ) < X ^ r)]
  have key : S W X - (∫ s in (0:ℝ)..A, hfun W s) * X ^ 2 =
      (∑ m ∈ Finset.range (N + 1), fX (m + 1) - fX 1 / 2 - fX (N + 1) / 2 -
        ∫ t in (1:ℝ)..N + 1, fX t) + AV W X / 2 - X ^ 2 * ∫ s in (0:ℝ)..1 / X, hfun W s := by
    rw [hsum, hint, hsplit, hfN, hf1v]; ring
  rw [key]
  have hAVX := hK0 X hX
  have hXr : 0 < X ^ r := by positivity
  calc |(∑ m ∈ Finset.range (N + 1), fX (m + 1) - fX 1 / 2 - fX (N + 1) / 2 -
        ∫ t in (1:ℝ)..N + 1, fX t) + AV W X / 2 - X ^ 2 * ∫ s in (0:ℝ)..1 / X, hfun W s|
      ≤ |∑ m ∈ Finset.range (N + 1), fX (m + 1) - fX 1 / 2 - fX (N + 1) / 2 -
        ∫ t in (1:ℝ)..N + 1, fX t| + |AV W X| / 2 + X ^ 2 * |∫ s in (0:ℝ)..1 / X, hfun W s| := by
        have := abs_sub (a := (∑ m ∈ Finset.range (N + 1), fX (m + 1) - fX 1 / 2 - fX (N + 1) / 2 -
          ∫ t in (1:ℝ)..N + 1, fX t) + AV W X / 2) (b := X ^ 2 * ∫ s in (0:ℝ)..1 / X, hfun W s)
        have h2 := abs_add_le (∑ m ∈ Finset.range (N + 1), fX (m + 1) - fX 1 / 2 - fX (N + 1) / 2 -
          ∫ t in (1:ℝ)..N + 1, fX t) (AV W X / 2)
        rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < X ^ 2)] at this
        rw [abs_div, abs_two] at h2
        linarith
    _ ≤ 1 / 8 * ((K1 + K2) * X ^ r * (1 / r)) + K0 * X ^ r / 2 + K0 * X ^ r := by
        have h1 : |∑ m ∈ Finset.range (N + 1), fX (m + 1) - fX 1 / 2 - fX (N + 1) / 2 -
            ∫ t in (1:ℝ)..N + 1, fX t| ≤ 1 / 8 * ((K1 + K2) * X ^ r * (1 / r)) :=
          htrap.trans (by gcongr)
        have h3 : X ^ 2 * |∫ s in (0:ℝ)..1 / X, hfun W s| ≤ K0 * X ^ r := by
          rw [← htail']; exact mul_le_mul_of_nonneg_left htail (by positivity)
        have h2 : |AV W X| / 2 ≤ K0 * X ^ r / 2 := by linarith
        linarith
    _ = ((K1 + K2) / (8 * r) + K0 / 2 + K0) * X ^ r := by field_simp

end mertens

section bridge

lemma Mert_eq (t : ℝ) :
    ((Mert t : ℝ) : ℂ) = ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (ArithmeticFunction.moebius k : ℂ) := by
  have h : Mert t = ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, muR k := by
    unfold Mert; symm
    apply Finset.sum_subset (Finset.Icc_subset_Icc_left (Nat.zero_le 1))
    intro k hk hk'
    have : k = 0 := by simp only [Finset.mem_Icc] at hk hk'; omega
    subst this; exact muR_zero
  rw [h]; push_cast [muR]; rfl

/-- The `ℕ`-indexed complex `O`-bound of `Unify` as an explicit bound `|M(t)| ≤ C t^r` for `t ≥ 1`. -/
lemma mert_bound_of_isBigO {r : ℝ} (hr : 0 ≤ r)
    (h : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℂ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ r) :
    ∃ C, ∀ t, 1 ≤ t → |Mert t| ≤ C * t ^ r := by
  obtain ⟨C', hC'⟩ := h.bound
  obtain ⟨n0, hn0⟩ := eventually_atTop.mp hC'
  set D := ∑ n ∈ Finset.range n0, |Mert n| with hDdef
  have hD : 0 ≤ D := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨max C' 0 + D, fun t ht => ?_⟩
  have htr : 1 ≤ t ^ r := Real.one_le_rpow ht hr
  have hmax : 0 ≤ max C' 0 := le_max_right _ _
  have hMn : Mert t = Mert (⌊t⌋₊ : ℝ) := by unfold Mert; rw [Nat.floor_natCast]
  have habs : |Mert t| = ‖∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (ArithmeticFunction.moebius k : ℂ)‖ := by
    rw [← Mert_eq, Complex.norm_real, Real.norm_eq_abs]
  by_cases hn : n0 ≤ ⌊t⌋₊
  · have h1 := hn0 _ hn
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h1
    have hfl : ((⌊t⌋₊ : ℕ) : ℝ) ^ r ≤ t ^ r :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (by linarith)) hr
    have hpos : 0 ≤ ((⌊t⌋₊ : ℕ) : ℝ) ^ r := by positivity
    rw [habs]
    calc _ ≤ C' * ((⌊t⌋₊ : ℕ) : ℝ) ^ r := h1
      _ ≤ max C' 0 * ((⌊t⌋₊ : ℕ) : ℝ) ^ r := mul_le_mul_of_nonneg_right (le_max_left _ _) hpos
      _ ≤ max C' 0 * t ^ r := mul_le_mul_of_nonneg_left hfl hmax
      _ ≤ (max C' 0 + D) * t ^ r := by
          rw [add_mul]; have := mul_nonneg hD (zero_le_one.trans htr); linarith
  · push Not at hn
    rw [hMn]
    have h1 : |Mert ((⌊t⌋₊ : ℕ) : ℝ)| ≤ D :=
      Finset.single_le_sum (f := fun n : ℕ => |Mert n|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr hn)
    have : 0 ≤ max C' 0 * t ^ r := mul_nonneg hmax (by linarith)
    nlinarith

/-- **H2.** No zero of ζ right of `b` gives the smoothed totient rate at `b` (every real `b`). -/
theorem totientRateSome_of_zeroFreeRight (h : ZeroFreeRight b) : TotientRateSome b := by
  have h' : LeanClassics.SBMGen.ZeroFreeRight b := h
  have hb : 1 / 2 ≤ b := LeanClassics.Abscissa.half_le_of_zeroFreeRight h'
  have hM := (LeanClassics.Unify.zeroFreeRight_iff_mertens_bound b).mp h'
  intro W hW
  obtain ⟨a, A, ha, hA, hbW⟩ := hW.exists_bounds
  refine ⟨∫ s in (0:ℝ)..A, hfun W s, fun ε hε => ?_⟩
  set r := min (b + ε) 1 with hr
  have hr0 : 0 < r := lt_min (by linarith) one_pos
  have hr1 : r ≤ 1 := min_le_right _ _
  have hMr : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℂ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ r := by
    rcases le_total (b + ε) 1 with hle | hle
    · rw [hr, min_eq_left hle]; exact hM ε hε
    · rw [hr, min_eq_right hle]
      refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun n => ?_)
      rw [Real.rpow_one, one_mul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)]
      exact LeanClassics.Unify.norm_mertens_le n
  obtain ⟨C, hC⟩ := mert_bound_of_isBigO hr0.le hMr
  refine (S_sub_isBigO hW ha hA hbW hr0 hr1 hC).trans ?_
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with X hX
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le hX (min_le_left _ _)

/-- **The horocycle-totient criterion at every `b ≥ 0`** (H1 + H2): ζ has no zero with `Re s > b` iff every
smoothed totient sum satisfies `S_W(X) = c_W X² + O(X^{b+ε})`. At `b = 1/2` this is the arithmetic core of
Zagier's horocycle criterion for RH; the unfolding to horocycles is rung H3. -/
theorem zeroFreeRight_iff_totientRateSome (hb0 : 0 ≤ b) : ZeroFreeRight b ↔ TotientRateSome b :=
  ⟨totientRateSome_of_zeroFreeRight, zeroFreeRight_of_totientRateSome hb0⟩

end bridge

end LeanClassics.HorocycleTotient
