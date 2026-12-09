/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/SigmaTotientLSeries.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import Mathlib

/-!
# `∑ σ(n)/n^s = ζ(s)ζ(s − 1)` and `∑ φ(n)/n^s = ζ(s − 1)/ζ(s)` for `Re s > 2`

`LSeries_sigma_one`: for `Re s > 2`, `∑_{n ≥ 1} σ(n) n^{−s} = ζ(s) ζ(s − 1)`, where
`σ(n) = ∑_{d ∣ n} d` is Mathlib's `ArithmeticFunction.sigma 1`.

`LSeries_totient`: for `Re s > 2`, `∑_{n ≥ 1} φ(n) n^{−s} = ζ(s − 1)/ζ(s)`.

Both series are absolutely convergent there (`LSeriesSummable_sigma_one`,
`LSeriesSummable_totient`). Only the range `Re s > 2` is proved here.

Proof. `∑ n · n^{−s} = ζ(s − 1)` termwise (`LSeries_id`). `σ = ζ * id` (Mathlib's
`zeta_mul_pow_eq_sigma`) and `ζ * φ = id` (Mathlib's `Nat.sum_totient`), then Mathlib's
`LSeries_mul'` and `riemannZeta_ne_zero_of_one_lt_re`.
-/

open Complex ArithmeticFunction LSeries
open scoped LSeries.notation ArithmeticFunction.zeta ArithmeticFunction.sigma

noncomputable section

namespace LeanClassics.SigmaTotientLSeries

lemma term_id_eq (s : ℂ) (n : ℕ) :
    term (fun n : ℕ => (n : ℂ)) s n = term (fun n => ((ζ n : ℕ) : ℂ)) (s - 1) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [term_of_ne_zero hn, term_of_ne_zero hn, zeta_apply_ne hn]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have e : (n : ℂ) ^ s = (n : ℂ) ^ (s - 1) * n := by
    conv_lhs => rw [show s = (s - 1) + 1 by ring]
    rw [cpow_add _ _ hn', cpow_one]
  rw [e]
  push_cast
  field_simp

lemma LSeriesSummable_id {s : ℂ} (hs : 2 < s.re) : LSeriesSummable (fun n : ℕ => (n : ℂ)) s := by
  have h : 1 < (s - 1).re := by simp; linarith
  have := LSeriesSummable_zeta_iff.mpr h
  unfold LSeriesSummable at this ⊢
  convert this using 1
  funext n
  exact term_id_eq s n

/-- `∑ n · n^{−s} = ζ(s − 1)` for `Re s > 2`. -/
lemma LSeries_id {s : ℂ} (hs : 2 < s.re) :
    LSeries (fun n : ℕ => (n : ℂ)) s = riemannZeta (s - 1) := by
  have h : 1 < (s - 1).re := by simp; linarith
  rw [← LSeries_zeta_eq_riemannZeta h, LSeries, LSeries]
  exact tsum_congr fun n => term_id_eq s n

lemma LSeriesSummable_sigma_one {s : ℂ} (hs : 2 < s.re) :
    LSeriesSummable (fun n => ((σ 1 n : ℕ) : ℂ)) s := by
  set Z : ArithmeticFunction ℂ := ((ζ : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)
  set P : ArithmeticFunction ℂ := ((pow 1 : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)
  have hZ : ⇑Z = fun n => ((ζ n : ℕ) : ℂ) := by funext n; simp [Z]
  have hP : ⇑P = fun n : ℕ => (n : ℂ) := by funext n; simp [P]
  have h1 : (fun n => ((σ 1 n : ℕ) : ℂ)) = ⇑(Z * P) := by
    rw [← zeta_mul_pow_eq_sigma]
    funext n; simp only [Z, P, ← natCoe_mul, natCoe_apply]
  have hsZ : LSeriesSummable ⇑Z s := by
    rw [hZ]; exact LSeriesSummable_zeta_iff.mpr (by linarith)
  have hsP : LSeriesSummable ⇑P s := by rw [hP]; exact LSeriesSummable_id hs
  rw [h1]
  exact LSeriesSummable_mul hsZ hsP

/-- `∑ σ(n) n^{−s} = ζ(s) ζ(s − 1)` for `Re s > 2`. -/
theorem LSeries_sigma_one {s : ℂ} (hs : 2 < s.re) :
    LSeries (fun n => ((σ 1 n : ℕ) : ℂ)) s = riemannZeta s * riemannZeta (s - 1) := by
  set Z : ArithmeticFunction ℂ := ((ζ : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)
  set P : ArithmeticFunction ℂ := ((pow 1 : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)
  have hZ : ⇑Z = fun n => ((ζ n : ℕ) : ℂ) := by funext n; simp [Z]
  have hP : ⇑P = fun n : ℕ => (n : ℂ) := by funext n; simp [P]
  have h1 : (fun n => ((σ 1 n : ℕ) : ℂ)) = ⇑(Z * P) := by
    rw [← zeta_mul_pow_eq_sigma]
    funext n; simp only [Z, P, ← natCoe_mul, natCoe_apply]
  have hsZ : LSeriesSummable ⇑Z s := by
    rw [hZ]; exact LSeriesSummable_zeta_iff.mpr (by linarith)
  have hsP : LSeriesSummable ⇑P s := by rw [hP]; exact LSeriesSummable_id hs
  rw [h1, LSeries_mul' hsZ hsP, hZ, hP, LSeries_zeta_eq_riemannZeta (by linarith), LSeries_id hs]

/-- Euler's totient as an arithmetic function. -/
def T : ArithmeticFunction ℕ := ⟨Nat.totient, by simp⟩

lemma zeta_mul_T : (ζ : ArithmeticFunction ℕ) * T = pow 1 := by
  ext n
  rw [zeta_mul_apply]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  simp only [pow_apply, hn, and_false, if_false, pow_one]
  exact Nat.sum_totient n

lemma LSeriesSummable_totient {s : ℂ} (hs : 2 < s.re) :
    LSeriesSummable (fun n => (n.totient : ℂ)) s := by
  refine LSeriesSummable_of_le_const_mul_rpow (x := 2) hs ⟨1, fun n _ => ?_⟩
  rw [Complex.norm_natCast, one_mul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  exact_mod_cast Nat.totient_le n

/-- `∑ φ(n) n^{−s} = ζ(s − 1)/ζ(s)` for `Re s > 2`. -/
theorem LSeries_totient {s : ℂ} (hs : 2 < s.re) :
    LSeries (fun n => (n.totient : ℂ)) s = riemannZeta (s - 1) / riemannZeta s := by
  set Z : ArithmeticFunction ℂ := ((ζ : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)
  set F : ArithmeticFunction ℂ := ((T : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)
  have hZ : ⇑Z = fun n => ((ζ n : ℕ) : ℂ) := by funext n; simp [Z]
  have hF : ⇑F = fun n => (n.totient : ℂ) := by funext n; simp only [F, natCoe_apply]; rfl
  have hsZ : LSeriesSummable ⇑Z s := by
    rw [hZ]; exact LSeriesSummable_zeta_iff.mpr (by linarith)
  have hsF : LSeriesSummable ⇑F s := by rw [hF]; exact LSeriesSummable_totient hs
  have h1 : ⇑(Z * F) = fun n : ℕ => (n : ℂ) := by
    funext n
    simp only [Z, F, ← natCoe_mul, natCoe_apply, zeta_mul_T, pow_apply]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn]
  have h2 := LSeries_mul' hsZ hsF
  rw [h1, LSeries_id hs, hZ, LSeries_zeta_eq_riemannZeta (by linarith), hF] at h2
  have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by linarith)
  rw [eq_div_iff hζ, h2, mul_comm]

end LeanClassics.SigmaTotientLSeries
