/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/SekatskiiLine.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import LeanClassics.LiGeneral
import LeanClassics.Abscissa

/-
Sekatskii's generalized Li criterion on every line Re s = b: a two-parameter (b, a) family.

Sekatskii (arXiv:1304.7895, Theorem 1; `LiGeneral.riemannHypothesis_iff_liCoeffGen_nonneg`) needs a ≠ 1/2:
the coefficients k_{n,a} = ∑ m_ρ Re(1 − ((ρ − a)/(ρ + a − 1))ⁿ) compare each zero's distance to the foci
a and 1 − a, whose perpendicular bisector is Re s = 1/2, and at a = 1/2 the two foci coincide.

Moving the bisector to Re s = b gives the foci a and a' = 2b − a and

  k_{n}(b, a) = ∑_ρ m_ρ Re(1 − ((ρ − a)/(ρ − (2b − a)))ⁿ)        (`liCoeffLine b a n`).

For every real b and a < b:   ζ has no zero with Re s > b  ⇔  k_n(b, a) ≥ 0 for every n ≥ 1
(`zeroFreeRight_iff_liCoeffLine_nonneg`), and for a > b the same coefficients detect the reflected
half-plane: ⇔ ζ has no zero with Re s > 1 − b (`zeroFreeRight_one_sub_iff_liCoeffLine_nonneg`).
At b = 1/2 the family is Sekatskii's (`liCoeffLine_half`: k_n(1/2, a) = k_{n,a}), and both Sekatskii
criteria (a < 1/2 and a > 1/2) are re-derived (`riemannHypothesis_iff_liCoeffGen_nonneg_of_line`).

So Sekatskii's exception a ≠ 1/2 is the diagonal a = b of the (b, a) parameter plane, and it is genuine:
on the diagonal the two foci coincide, every coefficient is 0 (`liCoeffLine_diag`), and "k_n(b, b) ≥ 0
for every n" holds for every b, including the b < 1/2 where ζ does have zeros right of b
(`not_iff_liCoeffLine_diag`).

Proof: the rescaled zeros z_ρ = (ρ − a')/(2(a − b)) satisfy 1 − 1/z_ρ = (ρ − a)/(ρ − a') and
Re z_ρ − 1/2 = (Re ρ − b)/(2(a − b)); Bombieri–Lagarias for a general multiset (`LiGeneral.exists_blSum_neg`)
plus the one-sided lower bound |1 − 1/z| ≤ 1 when Re z ≥ 1/2 (`blSum_nonneg_of_half_le`, a one-sided
version of `LiGeneral.blSum_nonneg`).
-/

open Complex Filter Topology

noncomputable section

namespace LeanClassics.SekatskiiLine

open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree LeanClassics.ZeroSum LeanClassics.Li
open LeanClassics.LiGeneral LeanClassics.SBMGen

/-! ### One-sided Bombieri–Lagarias lower bound -/

lemma norm_one_sub_inv_le_one {w : ℂ} (h0 : w ≠ 0) (h : 1 / 2 ≤ w.re) : ‖1 - 1 / w‖ ≤ 1 := by
  rw [norm_one_sub_inv h0, div_le_one (norm_pos_iff.2 h0)]
  have : Complex.normSq (w - 1) ≤ Complex.normSq w := by rw [normSq_sub_one]; linarith
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at this
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

/-- If every point lies in Re z ≥ 1/2, every Bombieri–Lagarias sum is ≥ 0. -/
theorem blSum_nonneg_of_half_le {ι : Type*} {m : ι → ℝ} {z : ι → ℂ} (hm : ∀ i, 0 ≤ m i)
    (hz : ∀ i, z i ≠ 0) (hre : ∀ i, 1 / 2 ≤ (z i).re) (n : ℕ) : 0 ≤ blSum m z n := by
  refine tsum_nonneg fun i => mul_nonneg (hm i) ?_
  have hw := norm_one_sub_inv_le_one (hz i) (hre i)
  have h := re_le_norm' ((1 - 1 / z i) ^ n)
  rw [norm_pow] at h
  have h1 : ‖1 - 1 / z i‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) hw
  simp only [Complex.sub_re, Complex.one_re]
  linarith

/-! ### The two-parameter coefficients -/

/-- **Sekatskii's coefficients on the line Re s = b**:
k_n(b, a) = ∑_ρ m_ρ Re(1 − ((ρ − a)/(ρ − (2b − a)))ⁿ) over the nontrivial zeros of ζ. -/
def liCoeffLine (b a : ℝ) (n : ℕ) : ℝ :=
  ∑' ρ : StripZero, ((analyticOrderAt riemannZeta ρ.1).toNat : ℝ)
    * (1 - ((ρ.1 - a) / (ρ.1 - ((2 * b - a : ℝ) : ℂ))) ^ n).re

/-- At b = 1/2 the family is Sekatskii's k_{n,a}. -/
theorem liCoeffLine_half (a : ℝ) (n : ℕ) : liCoeffLine (1 / 2) a n = liCoeffGen a n := by
  rw [liCoeffLine, liCoeffGen]
  congr 1
  funext ρ
  have e : ρ.1 - ((2 * (1 / 2) - a : ℝ) : ℂ) = ρ.1 + a - 1 := by push_cast; ring
  rw [e]

/-- At b = 1/2, a = 1 the family is Li's λ_n. -/
theorem liCoeffLine_half_one (n : ℕ) : liCoeffLine (1 / 2) 1 n = liCoeff n := by
  rw [liCoeffLine_half, liCoeffGen_one]

/-- **The diagonal a = b is degenerate**: the two foci coincide and every coefficient is 0. -/
theorem liCoeffLine_diag (b : ℝ) (n : ℕ) : liCoeffLine b b n = 0 := by
  rw [liCoeffLine]
  have e : ∀ ρ : StripZero, (ρ.1 - (b : ℂ)) / (ρ.1 - ((2 * b - b : ℝ) : ℂ)) = 1 := by
    intro ρ
    have h : ρ.1 - ((2 * b - b : ℝ) : ℂ) = ρ.1 - b := by push_cast; ring
    rw [h, div_self]
    intro h0
    have hρ : ρ.1 = ((1 - (1 - b) : ℝ) : ℂ) := by push_cast; linear_combination h0
    exact shift_ne_zero (1 - b) ρ (by rw [hρ]; push_cast; ring)
  refine (tsum_congr fun ρ => ?_).trans tsum_zero
  rw [e ρ]
  simp

/-- On the diagonal "k_n(b, b) ≥ 0 for every n ≥ 1" is not a criterion: it holds at every b, while
ζ has zeros right of every b < 1/2. -/
theorem not_iff_liCoeffLine_diag :
    ¬ ∀ b : ℝ, (ZeroFreeRight b ↔ ∀ n : ℕ, 1 ≤ n → 0 ≤ liCoeffLine b b n) := by
  intro h
  have := (h 0).2 fun n _ => (liCoeffLine_diag 0 n).ge
  exact Abscissa.not_zeroFreeRight_of_lt_half (by norm_num) this

/-! ### The rescaled zeros -/

/-- z_ρ = (ρ − (2b − a))/(2(a − b)). -/
def zl (b a : ℝ) (ρ : StripZero) : ℂ := (ρ.1 - ((2 * b - a : ℝ) : ℂ)) / ((2 * (a - b) : ℝ) : ℂ)

lemma den_ne {a b : ℝ} (hab : a ≠ b) : ((2 * (a - b) : ℝ) : ℂ) ≠ 0 := by
  rw [Complex.ofReal_ne_zero]
  intro h; apply hab; linarith

lemma num_ne (b a : ℝ) (ρ : StripZero) : ρ.1 - ((2 * b - a : ℝ) : ℂ) ≠ 0 := by
  intro h0
  have hρ : ρ.1 + ((1 - (2 * b - a) : ℝ) : ℂ) - 1 = 0 := by
    push_cast at h0 ⊢; linear_combination h0
  exact shift_ne_zero (1 - (2 * b - a)) ρ hρ

lemma zl_ne_zero {a b : ℝ} (hab : a ≠ b) (ρ : StripZero) : zl b a ρ ≠ 0 :=
  div_ne_zero (num_ne b a ρ) (den_ne hab)

lemma one_sub_inv_zl {a b : ℝ} (hab : a ≠ b) (ρ : StripZero) :
    1 - 1 / zl b a ρ = (ρ.1 - a) / (ρ.1 - ((2 * b - a : ℝ) : ℂ)) := by
  have h1 := num_ne b a ρ
  have h2 := den_ne hab
  rw [zl]
  field_simp
  push_cast
  ring

lemma liCoeffLine_eq {a b : ℝ} (hab : a ≠ b) (n : ℕ) :
    liCoeffLine b a n = blSum mult (zl b a) n := by
  rw [liCoeffLine, blSum]
  congr 1
  funext ρ
  rw [one_sub_inv_zl hab]

lemma re_zl (b a : ℝ) (ρ : StripZero) :
    (zl b a ρ).re = (ρ.1.re - (2 * b - a)) / (2 * (a - b)) := by
  rw [zl, Complex.div_ofReal_re]
  simp

lemma re_zl_sub_half {a b : ℝ} (hab : a ≠ b) (ρ : StripZero) :
    (zl b a ρ).re - 1 / 2 = (ρ.1.re - b) / (2 * (a - b)) := by
  have hd : 2 * (a - b) ≠ 0 := fun h => hab (by linarith)
  rw [re_zl, eq_div_iff hd, sub_mul, div_mul_cancel₀ _ hd]
  ring

lemma abs_re_zl_le {a b : ℝ} (_hab : a ≠ b) (ρ : StripZero) :
    |(zl b a ρ).re| ≤ (1 + |2 * b - a|) / |2 * (a - b)| := by
  rw [re_zl, abs_div]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
  refine (abs_sub _ _).trans ?_
  have : |ρ.1.re| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ρ.2.2.1, ρ.2.2.2]
  linarith

lemma finite_norm_zl_lt {a b : ℝ} (hab : a ≠ b) (R : ℝ) :
    {ρ : StripZero | ‖zl b a ρ‖ < R}.Finite := by
  set c : ℂ := ((2 * b - a : ℝ) : ℂ)
  set d : ℂ := ((2 * (a - b) : ℝ) : ℂ)
  refine (finite_norm_lt (R * ‖d‖ + ‖c‖ + 1)).subset ?_
  intro ρ hρ
  have hρ' : ‖zl b a ρ‖ < R := hρ
  show ‖ρ.1‖ < R * ‖d‖ + ‖c‖ + 1
  have hn : 0 < ‖d‖ := norm_pos_iff.2 (den_ne hab)
  have hshift : ‖ρ.1 - c‖ ≤ R * ‖d‖ := by
    have : ‖zl b a ρ‖ = ‖ρ.1 - c‖ / ‖d‖ := by rw [zl, norm_div]
    rw [this, div_lt_iff₀ hn] at hρ'
    exact hρ'.le
  have h1 : ‖ρ.1‖ ≤ ‖ρ.1 - c‖ + ‖c‖ := by
    have := norm_add_le (ρ.1 - c) c
    rwa [sub_add_cancel] at this
  linarith

lemma summable_mult_div_normSq_zl {a b : ℝ} :
    Summable fun ρ : StripZero => mult ρ / Complex.normSq (zl b a ρ) := by
  refine ((summable_mult_div_normSq_shift (-((2 * b - a : ℝ) : ℂ))).mul_left
    (Complex.normSq ((2 * (a - b) : ℝ) : ℂ))).congr fun ρ => ?_
  rw [zl, Complex.normSq_div, ← sub_eq_add_neg, div_div_eq_mul_div]
  ring

/-! ### The criterion on every line -/

/-- A nontrivial zero gives a `StripZero`. -/
def toStrip {ρ : ℂ} (hρ : Zeta23.IsNontrivialZero ρ) : StripZero := ⟨ρ, hρ.1, hρ.2.1, hρ.2.2⟩

/-- No zero right of b, a < b: every rescaled zero has Re z_ρ ≥ 1/2. -/
lemma half_le_re_zl {a b : ℝ} (hab : a < b) (h : ZeroFreeRight b) (ρ : StripZero) :
    1 / 2 ≤ (zl b a ρ).re := by
  have e := re_zl_sub_half hab.ne ρ
  have hρ : ρ.1.re ≤ b := h ρ.1 ρ.2.1
  have : 0 ≤ (ρ.1.re - b) / (2 * (a - b)) :=
    div_nonneg_of_nonpos (by linarith) (by linarith)
  linarith

theorem liCoeffLine_nonneg {a b : ℝ} (hab : a < b) (h : ZeroFreeRight b) (n : ℕ) :
    0 ≤ liCoeffLine b a n := by
  rw [liCoeffLine_eq hab.ne]
  exact blSum_nonneg_of_half_le (fun ρ => mult_nonneg ρ) (zl_ne_zero hab.ne)
    (half_le_re_zl hab h) n

/-- A zero right of b, a < b, makes k_n(b, a) negative for arbitrarily large n. -/
theorem exists_liCoeffLine_neg {a b : ℝ} (hab : a < b) (h : ¬ ZeroFreeRight b) (L : ℕ) :
    ∃ n ≥ L, liCoeffLine b a n < 0 := by
  have hex : ∃ ρ : ℂ, Zeta23.IsNontrivialZero ρ ∧ b < ρ.re := by
    by_contra hc
    push Not at hc
    exact h (Abscissa.zeroFreeRight_of_nontrivial hc)
  obtain ⟨ρ, hρ, hlt⟩ := hex
  have hlt' : (zl b a (toStrip hρ)).re < 1 / 2 := by
    have e := re_zl_sub_half hab.ne (toStrip hρ)
    have : (ρ.re - b) / (2 * (a - b)) < 0 := div_neg_of_pos_of_neg (by linarith) (by linarith)
    have e' : (toStrip hρ).1.re = ρ.re := rfl
    rw [e'] at e
    linarith
  obtain ⟨n, hn, hneg⟩ := exists_blSum_neg one_le_mult (zl_ne_zero hab.ne) (abs_re_zl_le hab.ne)
    summable_mult_div_normSq_zl (finite_norm_zl_lt hab.ne) hlt' L
  exact ⟨n, hn, by rw [liCoeffLine_eq hab.ne]; exact hneg⟩

/-- **Sekatskii's criterion on every line.** For every real b and every a < b, ζ has no zero with
Re s > b iff k_n(b, a) = ∑ m_ρ Re(1 − ((ρ − a)/(ρ − (2b − a)))ⁿ) ≥ 0 for every n ≥ 1. -/
theorem zeroFreeRight_iff_liCoeffLine_nonneg {a b : ℝ} (hab : a < b) :
    ZeroFreeRight b ↔ ∀ n : ℕ, 1 ≤ n → 0 ≤ liCoeffLine b a n := by
  refine ⟨fun h n _ => liCoeffLine_nonneg hab h n, fun h => ?_⟩
  by_contra hb
  obtain ⟨n, hn, hneg⟩ := exists_liCoeffLine_neg hab hb 1
  exact absurd (h n hn) (not_le.2 hneg)

/-- In the Θ language: for a < b, Θ ≤ b iff every k_n(b, a) (n ≥ 1) is ≥ 0. -/
theorem zeroAbscissa_le_iff_liCoeffLine_nonneg {a b : ℝ} (hab : a < b) :
    Abscissa.zeroAbscissa ≤ b ↔ ∀ n : ℕ, 1 ≤ n → 0 ≤ liCoeffLine b a n :=
  (Abscissa.zeroFreeRight_iff_zeroAbscissa_le b).symm.trans (zeroFreeRight_iff_liCoeffLine_nonneg hab)

/-- Off the zero-free half-plane, k_n(b, a) < 0 for infinitely many n (a < b). -/
theorem frequently_liCoeffLine_neg {a b : ℝ} (hab : a < b) (h : ¬ ZeroFreeRight b) :
    ∃ᶠ n in atTop, liCoeffLine b a n < 0 :=
  frequently_atTop.2 fun L => exists_liCoeffLine_neg hab h L

/-! ### The other side of the diagonal: a > b detects the reflected half-plane -/

/-- The zeros are symmetric under ρ ↦ 1 − ρ̄: every zero has Re ρ ≥ b iff none has Re ρ > 1 − b. -/
lemma forall_le_re_iff (b : ℝ) :
    (∀ ρ : StripZero, b ≤ ρ.1.re) ↔ ZeroFreeRight (1 - b) := by
  constructor
  · intro h
    refine Abscissa.zeroFreeRight_of_nontrivial fun s hs => ?_
    have hmem := zetaZeroConfig.reflect_mem s hs
    have hrefl : (reflect s).re = 1 - s.re := by
      show (1 - (starRingEnd ℂ) s).re = 1 - s.re
      rw [Complex.sub_re, Complex.one_re, Complex.conj_re]
    have := h ⟨reflect s, hmem⟩
    simp only at this
    linarith
  · intro h ρ
    have hmem := zetaZeroConfig.reflect_mem ρ.1 ρ.2
    have hrefl : (reflect ρ.1).re = 1 - ρ.1.re := by
      show (1 - (starRingEnd ℂ) ρ.1).re = 1 - ρ.1.re
      rw [Complex.sub_re, Complex.one_re, Complex.conj_re]
    have := h (reflect ρ.1) hmem.1
    linarith

/-- **The reflected family.** For every real b and every a > b, ζ has no zero with Re s > 1 − b iff
k_n(b, a) ≥ 0 for every n ≥ 1. -/
theorem zeroFreeRight_one_sub_iff_liCoeffLine_nonneg {a b : ℝ} (hab : b < a) :
    ZeroFreeRight (1 - b) ↔ ∀ n : ℕ, 1 ≤ n → 0 ≤ liCoeffLine b a n := by
  rw [← forall_le_re_iff]
  constructor
  · intro h n _
    rw [liCoeffLine_eq hab.ne']
    refine blSum_nonneg_of_half_le (fun ρ => mult_nonneg ρ) (zl_ne_zero hab.ne') (fun ρ => ?_) n
    have e := re_zl_sub_half hab.ne' ρ
    have : 0 ≤ (ρ.1.re - b) / (2 * (a - b)) := div_nonneg (by linarith [h ρ]) (by linarith)
    linarith
  · intro h ρ
    by_contra hρ
    push Not at hρ
    have hlt : (zl b a ρ).re < 1 / 2 := by
      have e := re_zl_sub_half hab.ne' ρ
      have : (ρ.1.re - b) / (2 * (a - b)) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
      linarith
    obtain ⟨n, hn, hneg⟩ := exists_blSum_neg one_le_mult (zl_ne_zero hab.ne') (abs_re_zl_le hab.ne')
      summable_mult_div_normSq_zl (finite_norm_zl_lt hab.ne') hlt 1
    rw [← liCoeffLine_eq hab.ne'] at hneg
    exact absurd (h n hn) (not_le.2 hneg)

/-! ### The b = 1/2 slice: Sekatskii's criterion, both sides of a = 1/2 -/

/-- **Sekatskii's criterion re-derived from the line family**: for a ≠ 1/2, RH iff k_{n,a} ≥ 0 for
every n ≥ 1 (the statement of `LiGeneral.riemannHypothesis_iff_liCoeffGen_nonneg`). -/
theorem riemannHypothesis_iff_liCoeffGen_nonneg_of_line {a : ℝ} (ha : a ≠ 1 / 2) :
    RiemannHypothesis ↔ ∀ n : ℕ, 1 ≤ n → 0 ≤ liCoeffGen a n := by
  simp only [← liCoeffLine_half]
  rw [riemannHypothesis_iff_zeroFreeRight_half]
  rcases lt_or_gt_of_ne ha with h | h
  · exact zeroFreeRight_iff_liCoeffLine_nonneg h
  · have := zeroFreeRight_one_sub_iff_liCoeffLine_nonneg h
    rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at this

/-- The re-derived statement is the library's, verbatim. -/
example : @riemannHypothesis_iff_liCoeffGen_nonneg_of_line =
    @LiGeneral.riemannHypothesis_iff_liCoeffGen_nonneg := rfl

end LeanClassics.SekatskiiLine
