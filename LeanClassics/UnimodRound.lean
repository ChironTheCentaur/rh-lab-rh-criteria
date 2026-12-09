/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/UnimodRound.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import Mathlib

/-!
# Rounding disc coefficients to unimodular ones by pairing

Every `c` with `|c| ≤ 1` is the midpoint of two unimodular numbers (`exists_unimod_pair`). So given disc
coefficients `A n`, there are unimodular `Θ n` with `Θ(2i) + Θ(2i+1) = A(2i) + A(2i+1)` for every `i`
(`round_pairs`). Against any `f`, the rounding error `∑_{2a ≤ n < 2b} (Θ n − A n) f n` is a sum of
`(Θ(2i+1) − A(2i+1)) (f(2i+1) − f(2i))`, hence at most `2 (G(2a) − G(2b))` when `|f(n+1) − f(n)| ≤ G n − G(n+1)`
(`norm_round_le`). For `f n = q_n^{-s}` with `q` increasing, `G n = (|s|/σ) q_n^{-σ}` works
(`norm_cpow_sub_le`), so the error is `O(q_{2a}^{-σ})`: no prime-gap information is needed.
-/

open Complex Finset

noncomputable section

namespace LeanClassics.UnimodRound

lemma exists_unimod_pair {c : ℂ} (hc : ‖c‖ ≤ 1) : ∃ d : ℂ, ‖c + d‖ = 1 ∧ ‖c - d‖ = 1 := by
  rcases eq_or_ne c 0 with h0 | h0
  · exact ⟨1, by simp [h0], by simp [h0]⟩
  have hn : 0 < ‖c‖ := norm_pos_iff.mpr h0
  set t : ℝ := Real.sqrt (1 - ‖c‖ ^ 2) / ‖c‖
  have key : ‖c‖ ^ 2 * (1 + t ^ 2) = 1 := by
    simp only [t, div_pow]
    rw [Real.sq_sqrt (by nlinarith [norm_nonneg c])]
    field_simp
    ring
  have hnorm : ∀ u : ℝ, u ^ 2 = t ^ 2 → ‖c * (1 + u * I)‖ = 1 := fun u hu => by
    rw [norm_mul]
    have h1 : ‖(1 : ℂ) + u * I‖ = Real.sqrt (1 + u ^ 2) := by
      have := Complex.norm_add_mul_I 1 u
      simpa using this
    rw [h1, hu, ← Real.sqrt_sq (norm_nonneg c), ← Real.sqrt_mul (sq_nonneg _), key, Real.sqrt_one]
  refine ⟨c * (t * I), ?_, ?_⟩
  · rw [show c + c * (t * I) = c * (1 + t * I) by ring]; exact hnorm t rfl
  · rw [show c - c * (t * I) = c * (1 + ((-t : ℝ) : ℂ) * I) by push_cast; ring]
    exact hnorm (-t) (by ring)

lemma pair_sum {M : Type*} [AddCommMonoid M] (g : ℕ → M) {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Ico (2 * a) (2 * b), g n = ∑ i ∈ Ico a b, (g (2 * i) + g (2 * i + 1)) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [show 2 * (b + 1) = 2 * b + 1 + 1 by ring, sum_Ico_succ_top (by omega), sum_Ico_succ_top (by omega), ih,
      sum_Ico_succ_top hab, add_assoc]

lemma tele (G : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) : ∑ n ∈ Ico a b, (G n - G (n + 1)) = G a - G b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih => rw [sum_Ico_succ_top hab, ih]; ring

/-- Unimodular `Θ` with the same pair sums as the disc coefficients `A`. -/
theorem round_pairs (A : ℕ → ℂ) (hA : ∀ n, ‖A n‖ ≤ 1) :
    ∃ Θ : ℕ → ℂ, (∀ n, ‖Θ n‖ = 1) ∧ ∀ i, Θ (2 * i) - A (2 * i) = -(Θ (2 * i + 1) - A (2 * i + 1)) := by
  set c : ℕ → ℂ := fun i => (A (2 * i) + A (2 * i + 1)) / 2
  have hc : ∀ i, ‖c i‖ ≤ 1 := fun i => by
    simp only [c, norm_div, Complex.norm_ofNat]
    have := (norm_add_le (A (2 * i)) (A (2 * i + 1))).trans (add_le_add (hA _) (hA _))
    linarith
  choose d hd using fun i => exists_unimod_pair (hc i)
  refine ⟨fun n => if n % 2 = 0 then c (n / 2) + d (n / 2) else c (n / 2) - d (n / 2), fun n => ?_, fun i => ?_⟩
  · dsimp only
    split_ifs
    · exact (hd _).1
    · exact (hd _).2
  · have h1 : (2 * i) % 2 = 0 := by omega
    have h2 : (2 * i + 1) % 2 ≠ 0 := by omega
    have h3 : 2 * i / 2 = i := by omega
    have h4 : (2 * i + 1) / 2 = i := by omega
    simp only [h1, h2, h3, h4, if_true, if_false, c]
    ring

/-- The pairing error bound. -/
theorem norm_round_le {Θ A : ℕ → ℂ} (hΘ : ∀ n, ‖Θ n‖ = 1) (hA : ∀ n, ‖A n‖ ≤ 1)
    (hpair : ∀ i, Θ (2 * i) - A (2 * i) = -(Θ (2 * i + 1) - A (2 * i + 1)))
    (f : ℕ → ℂ) (G : ℕ → ℝ) (hG : ∀ n, ‖f (n + 1) - f n‖ ≤ G n - G (n + 1)) {a b : ℕ} (hab : a ≤ b) :
    ‖∑ n ∈ Ico (2 * a) (2 * b), (Θ n - A n) * f n‖ ≤ 2 * (G (2 * a) - G (2 * b)) := by
  rw [pair_sum _ hab]
  have hanti : ∀ n, G (n + 1) ≤ G n := fun n => by linarith [hG n, norm_nonneg (f (n + 1) - f n)]
  calc ‖∑ i ∈ Ico a b, ((Θ (2 * i) - A (2 * i)) * f (2 * i) + (Θ (2 * i + 1) - A (2 * i + 1)) * f (2 * i + 1))‖
      ≤ ∑ i ∈ Ico a b, 2 * (G (2 * i) - G (2 * i + 1)) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
        rw [hpair i, show -(Θ (2 * i + 1) - A (2 * i + 1)) * f (2 * i) + (Θ (2 * i + 1) - A (2 * i + 1)) *
          f (2 * i + 1) = (Θ (2 * i + 1) - A (2 * i + 1)) * (f (2 * i + 1) - f (2 * i)) by ring, norm_mul]
        have h1 : ‖Θ (2 * i + 1) - A (2 * i + 1)‖ ≤ 2 := by
          have := (norm_sub_le (Θ (2 * i + 1)) (A (2 * i + 1))); rw [hΘ] at this; linarith [hA (2 * i + 1)]
        exact mul_le_mul h1 (hG _) (norm_nonneg _) (by norm_num)
    _ ≤ ∑ i ∈ Ico a b, 2 * ((G (2 * i) - G (2 * i + 1)) + (G (2 * i + 1) - G (2 * i + 1 + 1))) := by
        refine sum_le_sum fun i _ => ?_
        linarith [hanti (2 * i + 1)]
    _ = 2 * (G (2 * a) - G (2 * b)) := by
        rw [← mul_sum, ← pair_sum (fun n => G n - G (n + 1)) hab, tele G (by omega)]

/-- `|y^{-s} − x^{-s}| ≤ (|s|/σ)(x^{-σ} − y^{-σ})` for `0 < x ≤ y`, `σ = Re s > 0`. -/
theorem norm_cpow_sub_le {s : ℂ} (hs : 0 < s.re) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    ‖(y : ℂ) ^ (-s) - (x : ℂ) ^ (-s)‖ ≤ ‖s‖ / s.re * (x ^ (-s.re) - y ^ (-s.re)) := by
  set f : ℝ → ℂ := fun t => (t : ℂ) ^ (-s) - (x : ℂ) ^ (-s)
  set B : ℝ → ℝ := fun t => ‖s‖ / s.re * (x ^ (-s.re) - t ^ (-s.re))
  have hderf : ∀ t : ℝ, 0 < t → HasDerivAt f (-s * (t : ℂ) ^ (-s - 1)) t := fun t ht => by
    have := ((hasDerivAt_id (t : ℂ)).cpow_const (c := -s) (by simp [ht])).comp_ofReal
    simpa [f] using this.sub_const ((x : ℂ) ^ (-s))
  have hderB : ∀ t, 0 < t → HasDerivAt B (‖s‖ * t ^ (-s.re - 1)) t := fun t ht => by
    have := (Real.hasDerivAt_rpow_const (p := -s.re) (Or.inl ht.ne')).const_sub (x ^ (-s.re))
    have := this.const_mul (‖s‖ / s.re)
    refine this.congr_deriv ?_
    field_simp
  have hpos : ∀ t ∈ Set.Icc x y, 0 < t := fun t ht => hx.trans_le ht.1
  have := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := x) (b := y) (f := f)
    (fun t ht => (hderf t (hpos t ht)).continuousAt.continuousWithinAt)
    (fun t ht => (hderf t (hpos t (Set.Ico_subset_Icc_self ht))).hasDerivWithinAt)
    (B := B) (by simp [f, B]) (fun t ht => (hderB t (hpos t ht)).continuousAt.continuousWithinAt)
    (fun t ht => (hderB t (hpos t (Set.Ico_subset_Icc_self ht))).hasDerivWithinAt)
    (fun t ht => by
      have ht0 := hpos t (Set.Ico_subset_Icc_self ht)
      rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      simp only [sub_re, neg_re, one_re, le_refl])
    ⟨hxy, le_rfl⟩
  simpa [f, B] using this

end LeanClassics.UnimodRound
