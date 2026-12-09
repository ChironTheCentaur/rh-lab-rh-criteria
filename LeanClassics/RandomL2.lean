/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/RandomL2.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import LeanClassics.WeylPrimes

/-!
# Weighted `L²` orthogonality of characters on the finite torus

`integral_W_normSq`: for a product weight `W(x) = ∏_q w_q(x_q)` on `(ℝ/ℤ)^Q` with `w_q = 1` off a set
`Z` of coordinates, and exponent vectors `m ∈ S` that all vanish on `Z`,
`∫ W · |∑_{m ∈ S} c_m e(m·x)|² dHaar = (∫ W dHaar) · ∑_{m ∈ S} |c_m|²`.
With `W = 1` this is Parseval for trigonometric polynomials; with `W` the indicator of a box in the
coordinates `Z` it says the characters in the other coordinates stay orthonormal on the box (the
independence step of Bagchi's argument, without independence machinery).
-/

open Complex Real Set Filter Topology MeasureTheory UnitAddTorus

noncomputable section

namespace LeanClassics.RandomL2

open LeanClassics.WeylPrimes

variable {Q : Finset ℕ}

/-- A product weight `W(x) = ∏_q w_q(x_q)`. -/
def W (w : Q → UnitAddCircle → ℝ) (x : UnitAddTorus Q) : ℝ := ∏ q, w q (x q)

lemma measurable_W {w : Q → UnitAddCircle → ℝ} (hw : ∀ q, Measurable (w q)) :
    Measurable (W w) :=
  Finset.measurable_prod _ fun q _ => (hw q).comp (measurable_pi_apply q)

lemma abs_W_le {w : Q → UnitAddCircle → ℝ} (hb : ∀ q y, |w q y| ≤ 1) (x : UnitAddTorus Q) :
    |W w x| ≤ 1 := by
  rw [W, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun q _ => abs_nonneg _) fun q _ => hb q _

lemma integral_fourier (n : ℤ) :
    ∫ y, fourier n y ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) = if n = 0 then 1 else 0 := by
  split_ifs with h
  · subst h; simp
  · exact integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle)
      (fourier_add_half_inv_index h one_pos)

lemma integral_W (w : Q → UnitAddCircle → ℝ) :
    ∫ x, W w x ∂haarTorus Q = ∏ q, ∫ y, w q y ∂AddCircle.haarAddCircle := by
  exact integral_fintype_prod_eq_prod (fun q (y : UnitAddCircle) => w q y)

/-- `∫ W · e(k·x) = [k = 0] ∫ W` when `k` vanishes on the weighted coordinates `Z`. -/
lemma integral_W_mFourier (w : Q → UnitAddCircle → ℝ) {Z : Set Q} (hZ : ∀ q ∉ Z, w q = 1)
    (k : Q → ℤ) (hk : ∀ q ∈ Z, k q = 0) :
    ∫ x, (W w x : ℂ) * mFourier k x ∂haarTorus Q =
      if k = 0 then ((∫ x, W w x ∂haarTorus Q : ℝ) : ℂ) else 0 := by
  have e : (fun x : UnitAddTorus Q => (W w x : ℂ) * mFourier k x) =
      fun x => ∏ q, ((w q (x q) : ℂ) * fourier (k q) (x q)) := by
    funext x
    simp only [W, mFourier, ContinuousMap.coe_mk, Complex.ofReal_prod, Finset.prod_mul_distrib]
  rw [e, haarTorus, integral_fintype_prod_eq_prod (fun q (y : UnitAddCircle) =>
    (w q y : ℂ) * fourier (k q) y)]
  split_ifs with h
  · subst h
    rw [← haarTorus, integral_W, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun q _ => ?_
    simp only [Pi.zero_apply, fourier_zero, mul_one]
    exact integral_ofReal
  · obtain ⟨q, hq⟩ := Function.ne_iff.mp h
    have hqZ : q ∉ Z := fun hz => hq (hk q hz)
    refine Finset.prod_eq_zero (Finset.mem_univ q) ?_
    simp only [hZ q hqZ, Pi.one_apply, Complex.ofReal_one, one_mul]
    rw [integral_fourier]; exact if_neg hq

lemma mFourier_mul_conj (m m' : Q → ℤ) (x : UnitAddTorus Q) :
    mFourier m x * (starRingEnd ℂ) (mFourier m' x) = mFourier (m - m') x := by
  rw [← mFourier_neg, ← mFourier_add, sub_eq_add_neg]

lemma integrable_W_mul {w : Q → UnitAddCircle → ℝ} (hw : ∀ q, Measurable (w q))
    (hb : ∀ q y, |w q y| ≤ 1) (k : Q → ℤ) :
    Integrable (fun x => (W w x : ℂ) * mFourier k x) (haarTorus Q) := by
  refine Integrable.of_bound ((Complex.measurable_ofReal.comp (measurable_W hw)).mul
    (mFourier k).continuous.measurable).aestronglyMeasurable 1 (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |W w x| * ‖mFourier k x‖ ≤ 1 * 1 := by
        gcongr
        · exact abs_W_le hb x
        · exact (mFourier k).norm_coe_le_norm x |>.trans_eq mFourier_norm
    _ = 1 := one_mul 1

/-- **Weighted Parseval on the torus.** -/
theorem integral_W_normSq {w : Q → UnitAddCircle → ℝ} (hw : ∀ q, Measurable (w q))
    (hb : ∀ q y, |w q y| ≤ 1) {Z : Set Q} (hZ : ∀ q ∉ Z, w q = 1)
    (S : Finset (Q → ℤ)) (c : (Q → ℤ) → ℂ) (hS : ∀ m ∈ S, ∀ q ∈ Z, m q = 0) :
    ∫ x, W w x * ‖∑ m ∈ S, c m * mFourier m x‖ ^ 2 ∂haarTorus Q =
      (∫ x, W w x ∂haarTorus Q) * ∑ m ∈ S, ‖c m‖ ^ 2 := by
  classical
  suffices key : ∫ x, ((W w x * ‖∑ m ∈ S, c m * mFourier m x‖ ^ 2 : ℝ) : ℂ) ∂haarTorus Q =
      (((∫ x, W w x ∂haarTorus Q) * ∑ m ∈ S, ‖c m‖ ^ 2 : ℝ) : ℂ) by
    exact Complex.ofReal_injective (integral_complex_ofReal.symm.trans key)
  have hexp : ∀ x, ((W w x * ‖∑ m ∈ S, c m * mFourier m x‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ S, ∑ m' ∈ S, c m * (starRingEnd ℂ) (c m') * ((W w x : ℂ) * mFourier (m - m') x) := by
    intro x
    rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum,
      Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [map_mul, ← mFourier_mul_conj]
    ring
  simp_rw [hexp]
  rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun m' _ =>
    (integrable_W_mul hw hb _).const_mul _]
  rw [Finset.sum_congr rfl fun m _ => integral_finsetSum _ fun m' _ =>
    (integrable_W_mul hw hb _).const_mul _]
  have hterm : ∀ m ∈ S, ∀ m' ∈ S, ∫ x, c m * (starRingEnd ℂ) (c m') *
      ((W w x : ℂ) * mFourier (m - m') x) ∂haarTorus Q =
        if m = m' then ((‖c m‖ ^ 2 * ∫ x, W w x ∂haarTorus Q : ℝ) : ℂ) else 0 := by
    intro m hm m' hm'
    rw [integral_const_mul, integral_W_mFourier w hZ (m - m') fun q hq => by
      simp [hS m hm q hq, hS m' hm' q hq]]
    by_cases h : m = m'
    · subst h
      rw [if_pos (sub_self _), if_pos rfl, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; ring
    · rw [if_neg (sub_ne_zero.mpr h), if_neg h, mul_zero]
  rw [Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun m' hm' => hterm m hm m' hm']
  simp only [Finset.sum_ite_eq]
  rw [Finset.sum_congr rfl fun m hm => if_pos hm]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

end LeanClassics.RandomL2
