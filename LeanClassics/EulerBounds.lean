/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/EulerBounds.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import LeanClassics.WeylPrimes

/-!
# Elementary bounds for finite Euler products

Deterministic estimates used to compare truncated, untruncated and perturbed Euler products:
`norm_prod_sub_prod_le` (`|∏ a − ∏ b| ≤ (∑ |a_i − b_i|) M^{|s|}` when all factors are bounded by
`M ≥ 1`), and for `|z|, |w| ≤ r < 1`: `|(1−z)^{-1}| ≤ 1/(1−r)`, `|∑_{j<k} z^j| ≤ 1/(1−r)`,
`|(1−z)^{-1} − ∑_{j<k} z^j| ≤ r^k/(1−r)` and `|(1−z)^{-1} − (1−w)^{-1}| ≤ |z − w|/(1−r)²`.
-/

open Complex

noncomputable section

namespace LeanClassics.EulerBounds

lemma norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) (a b : ι → ℂ) {M : ℝ} (hM : 1 ≤ M)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ M) (hb : ∀ i ∈ s, ‖b i‖ ≤ M) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ (∑ i ∈ s, ‖a i - b i‖) * M ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have ha' : ∀ i ∈ s, ‖a i‖ ≤ M := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hb' : ∀ i ∈ s, ‖b i‖ ≤ M := fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have hA : ‖∏ i ∈ s, a i‖ ≤ M ^ s.card := by
      rw [norm_prod]
      calc ∏ i ∈ s, ‖a i‖ ≤ ∏ _i ∈ s, M :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ha'
        _ = M ^ s.card := Finset.prod_const _
    have hbj := hb j (Finset.mem_insert_self j s)
    have hM0 : 0 ≤ M := zero_le_one.trans hM
    have hpow : M ^ s.card ≤ M ^ (s.card + 1) := pow_le_pow_right₀ hM (Nat.le_succ _)
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    have e : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i =
        (a j - b j) * ∏ i ∈ s, a i + b j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by ring
    rw [e]
    have hS : 0 ≤ ∑ i ∈ s, ‖a i - b i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    calc ‖(a j - b j) * ∏ i ∈ s, a i + b j * (∏ i ∈ s, a i - ∏ i ∈ s, b i)‖
        ≤ ‖a j - b j‖ * M ^ s.card + M * ((∑ i ∈ s, ‖a i - b i‖) * M ^ s.card) := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul]; exact mul_le_mul_of_nonneg_left hA (norm_nonneg _)
          · rw [norm_mul]; exact mul_le_mul hbj (ih ha' hb') (norm_nonneg _) hM0
      _ ≤ ‖a j - b j‖ * M ^ (s.card + 1) + (∑ i ∈ s, ‖a i - b i‖) * M ^ (s.card + 1) := by
          have h1 : ‖a j - b j‖ * M ^ s.card ≤ ‖a j - b j‖ * M ^ (s.card + 1) :=
            mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
          have h2 : M * ((∑ i ∈ s, ‖a i - b i‖) * M ^ s.card) =
              (∑ i ∈ s, ‖a i - b i‖) * M ^ (s.card + 1) := by ring
          linarith
      _ = _ := by ring

lemma one_sub_pos {r : ℝ} (hr : r < 1) : 0 < 1 - r := by linarith

lemma le_norm_one_sub {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) : 1 - r ≤ ‖1 - z‖ := by
  have := norm_sub_norm_le (1 : ℂ) z
  rw [norm_one] at this
  linarith

lemma norm_inv_one_sub_le {z : ℂ} {r : ℝ} (hr : r < 1) (hz : ‖z‖ ≤ r) :
    ‖(1 - z)⁻¹‖ ≤ 1 / (1 - r) := by
  rw [norm_inv, one_div]
  exact inv_anti₀ (one_sub_pos hr) (le_norm_one_sub hz)

lemma norm_geom_le {z : ℂ} {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (hz : ‖z‖ ≤ r) (k : ℕ) :
    ‖∑ j ∈ Finset.range k, z ^ j‖ ≤ 1 / (1 - r) := by
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∑ j ∈ Finset.range k, ‖z ^ j‖ ≤ ∑ j ∈ Finset.range k, r ^ j :=
    Finset.sum_le_sum fun j _ => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hz j
  refine h1.trans ?_
  have h2 := geom_sum_mul r k
  rw [le_div_iff₀ (one_sub_pos hr)]
  nlinarith [pow_nonneg hr0 k]

lemma inv_one_sub_sub_geom {z : ℂ} (hz : z ≠ 1) (k : ℕ) :
    (1 - z)⁻¹ - ∑ j ∈ Finset.range k, z ^ j = z ^ k * (1 - z)⁻¹ := by
  have h1 : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  have h2 := geom_sum_mul z k
  have h3 : ∑ j ∈ Finset.range k, z ^ j = (1 - z ^ k) * (1 - z)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ h1]
    linear_combination (-1 : ℂ) * h2
  rw [h3]
  field_simp
  ring

lemma norm_inv_sub_geom_le {z : ℂ} {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (hz : ‖z‖ ≤ r) (k : ℕ) :
    ‖(1 - z)⁻¹ - ∑ j ∈ Finset.range k, z ^ j‖ ≤ r ^ k / (1 - r) := by
  have hz1 : z ≠ 1 := fun h => by rw [h, norm_one] at hz; linarith
  rw [inv_one_sub_sub_geom hz1, norm_mul, norm_pow, div_eq_mul_one_div]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz k) (norm_inv_one_sub_le hr hz)
    (norm_nonneg _) (pow_nonneg hr0 k)

lemma norm_inv_sub_inv_le {z w : ℂ} {r : ℝ} (hr : r < 1) (hz : ‖z‖ ≤ r) (hw : ‖w‖ ≤ r) :
    ‖(1 - z)⁻¹ - (1 - w)⁻¹‖ ≤ ‖z - w‖ * (1 / (1 - r)) ^ 2 := by
  have h1 : 1 - z ≠ 0 := fun h => by
    have := le_norm_one_sub hz; rw [h, norm_zero] at this; linarith
  have h2 : 1 - w ≠ 0 := fun h => by
    have := le_norm_one_sub hw; rw [h, norm_zero] at this; linarith
  have e : (1 - z)⁻¹ - (1 - w)⁻¹ = (z - w) * ((1 - z)⁻¹ * (1 - w)⁻¹) := by
    field_simp; ring
  rw [e, norm_mul, norm_mul, sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (norm_inv_one_sub_le hr hz)
    (norm_inv_one_sub_le hr hw) (norm_nonneg _) (by have := one_sub_pos hr; positivity))
    (norm_nonneg _)

end LeanClassics.EulerBounds
