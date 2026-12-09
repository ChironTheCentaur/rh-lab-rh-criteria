/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/AmorosoFourier.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
Cosine series on `[0, 2π]` for Amoroso's criterion: orthogonality, termwise integration against a
continuous weight, and Parseval `∫₀^{2π} f² = π ∑ a_k²` for an absolutely convergent
`f(θ) = ∑ a_k cos kθ` with `a_0 = 0`.
-/
import LeanClassics.AmorosoBasic

open Real MeasureTheory intervalIntegral Finset Filter Topology

noncomputable section

namespace LeanClassics.Amoroso

lemma integral_cos_int_mul (m : ℤ) :
    ∫ θ in (0 : ℝ)..2 * π, Real.cos (m * θ) = if m = 0 then 2 * π else 0 := by
  split_ifs with h
  · subst h; simp
  · have hm : (m : ℝ) ≠ 0 := by exact_mod_cast h
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hm, integral_cos]
    rw [show (m : ℝ) * (2 * π) = ((2 * m : ℤ) : ℝ) * π by push_cast; ring, Real.sin_int_mul_pi]
    simp

/-- Orthogonality of `cos kθ` on `[0, 2π]`. -/
lemma integral_cos_mul_cos (k l : ℕ) :
    ∫ θ in (0 : ℝ)..2 * π, Real.cos (k * θ) * Real.cos (l * θ) =
      if k = l then (if k = 0 then 2 * π else π) else 0 := by
  have hpt : ∀ θ : ℝ, Real.cos (k * θ) * Real.cos (l * θ) =
      (Real.cos (((k - l : ℤ) : ℝ) * θ) + Real.cos (((k + l : ℤ) : ℝ) * θ)) / 2 := by
    intro θ
    push_cast
    rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]; ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    ((by fun_prop : Continuous fun x : ℝ => Real.cos (((k - l : ℤ) : ℝ) * x)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun x : ℝ => Real.cos (((k + l : ℤ) : ℝ) * x)).intervalIntegrable _ _),
    integral_cos_int_mul, integral_cos_int_mul]
  by_cases hkl : k = l
  · subst hkl
    by_cases hk : k = 0
    · subst hk; simp
    · have : ((k : ℤ) + k) ≠ 0 := by omega
      simp [hk, this]
  · have h1 : ((k : ℤ) - l) ≠ 0 := by omega
    have h2 : ((k : ℤ) + l) ≠ 0 := by omega
    simp [hkl, h1, h2]

/-- Termwise integration of an absolutely convergent cosine series against a continuous `g`. -/
theorem hasSum_integral_mul {a : ℕ → ℝ} (ha : Summable fun k => |a k|) {f g : ℝ → ℝ}
    (hg : Continuous g) (hf : ∀ θ, HasSum (fun k : ℕ => a k * Real.cos (k * θ)) (f θ)) :
    HasSum (fun k : ℕ => a k * ∫ θ in (0 : ℝ)..2 * π, Real.cos (k * θ) * g θ)
      (∫ θ in (0 : ℝ)..2 * π, f θ * g θ) := by
  obtain ⟨B, hB⟩ : ∃ B, ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * π), ‖g θ‖ ≤ B :=
    isCompact_uIcc.exists_bound_of_continuousOn hg.continuousOn
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := 0) (b := 2 * π) (F := fun (k : ℕ) θ => a k * Real.cos (k * θ) * g θ)
    (f := fun θ => f θ * g θ) (fun k _ => |a k| * B)
    (fun k => (by fun_prop : Continuous fun θ => a k * Real.cos (k * θ) * g θ).aestronglyMeasurable)
    (fun k => Filter.Eventually.of_forall fun θ hθ => by
      have hθ' := hB θ (Set.uIoc_subset_uIcc hθ)
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have := Real.abs_cos_le_one (k * θ)
      have h0 : 0 ≤ |a k| := abs_nonneg _
      calc |a k| * |Real.cos (k * θ)| * ‖g θ‖ ≤ |a k| * 1 * B := by gcongr
        _ = |a k| * B := by ring)
    (Filter.Eventually.of_forall fun θ _ => ha.mul_right B)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ _ => (hf θ).mul_right (g θ))
  refine h.congr_fun fun k => ?_
  simp only [mul_assoc]
  rw [intervalIntegral.integral_const_mul]

/-- The `k`-th cosine coefficient. -/
theorem integral_mul_cos_eq {a : ℕ → ℝ} (ha : Summable fun k => |a k|) {f : ℝ → ℝ}
    (hf : ∀ θ, HasSum (fun k : ℕ => a k * Real.cos (k * θ)) (f θ)) (k : ℕ) :
    ∫ θ in (0 : ℝ)..2 * π, f θ * Real.cos (k * θ) = a k * (if k = 0 then 2 * π else π) := by
  have h := hasSum_integral_mul ha (g := fun θ => Real.cos (k * θ)) (by fun_prop) hf
  simp_rw [integral_cos_mul_cos] at h
  refine h.unique ?_
  convert hasSum_single (f := fun l : ℕ => a l * if l = k then (if l = 0 then 2 * π else π) else 0)
    k (fun l hl => by simp [hl]) using 1
  simp

/-- **Parseval** for an absolutely convergent cosine series with no constant term. -/
theorem integral_sq_eq {a : ℕ → ℝ} (ha : Summable fun k => |a k|) (ha0 : a 0 = 0) {f : ℝ → ℝ}
    (hfc : Continuous f) (hf : ∀ θ, HasSum (fun k : ℕ => a k * Real.cos (k * θ)) (f θ)) :
    ∫ θ in (0 : ℝ)..2 * π, f θ ^ 2 = π * ∑' k, a k ^ 2 := by
  have h := hasSum_integral_mul ha hfc hf
  have hk : ∀ k : ℕ, a k * ∫ θ in (0 : ℝ)..2 * π, Real.cos (k * θ) * f θ = π * a k ^ 2 := by
    intro k
    simp_rw [mul_comm (Real.cos _) (f _)]
    rw [integral_mul_cos_eq ha hf k]
    split_ifs with h0
    · subst h0; simp [ha0]
    · ring
  simp_rw [hk] at h
  simp_rw [sq]
  rw [← h.tsum_eq, tsum_mul_left]
  simp_rw [sq]

/-- The height as an integral over `[0, 2π]`. -/
lemma height_eq (P : Polynomial ℂ) :
    height P = (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, Real.posLog ‖P.eval (Complex.exp (θ * Complex.I))‖ := by
  have hper : Function.Periodic
      (fun θ : ℝ => Real.posLog ‖P.eval (Complex.exp (θ * Complex.I))‖) (2 * π) := by
    intro θ
    simp only
    rw [show ((θ + 2 * π : ℝ) : ℂ) * Complex.I = θ * Complex.I + 2 * π * Complex.I by push_cast; ring,
      Complex.exp_periodic]
  have := hper.intervalIntegral_add_eq (-π) 0
  rw [show -π + 2 * π = π by ring, zero_add] at this
  rw [height, this]

end LeanClassics.Amoroso
