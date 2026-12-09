/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/UnifyFarey.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
**Franel, Landau and Amoroso for every b.** For every real b (no range condition):

* `zeroFreeRight_iff_franel_bound`: Θ ≤ b ⇔ ∑_ν (r_ν − ν/Φ)² = O(N^{2b−2+ε}) for every ε > 0;
* `zeroFreeRight_iff_landau_bound`: Θ ≤ b ⇔ ∑_ν |r_ν − ν/Φ| = O(N^{b+ε}) for every ε > 0;
* `zeroFreeRight_iff_amoroso`: Θ ≤ b ⇔ h̃(F_N) = O(N^{b+ε}) for every ε > 0.

The library proofs (`Franel`, `Farey`, `Amoroso`) only use RH through a Mertens bound |M(n)| ≤ K n^θ with
1/2 < θ ≤ 1, and the converses only produce a Mertens bound; `Unify.zeroFreeRight_iff_mertens_bound` re-centres both
at any b. Below 1/2 the left side is false (`half_le_of_zeroFreeRight`) and so is each right side, because each
gives a Mertens bound at b + ε. Above 1 the trivial bound |M(n)| ≤ n is used (θ = 1).
-/
import LeanClassics.Franel
import LeanClassics.Amoroso
import LeanClassics.Unify

open Filter Asymptotics Finset
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace LeanClassics.UnifyFarey

open LeanClassics.SBMGen LeanClassics.Abscissa

/-- No zero right of b gives a global Mertens bound |M(n)| ≤ K n^θ with 1/2 < θ ≤ min(b + ε, 1). -/
lemma mertens_global_of_zeroFreeRight {b : ℝ} (h : ZeroFreeRight b) {ε : ℝ} (hε : 0 < ε) :
    ∃ θ K : ℝ, 1 / 2 < θ ∧ θ ≤ 1 ∧ θ ≤ b + ε ∧ 0 ≤ K ∧ ∀ n : ℕ, |Amoroso.M n| ≤ K * (n : ℝ) ^ θ := by
  have hb := half_le_of_zeroFreeRight h
  by_cases hc : b + ε ≤ 1
  · obtain ⟨C, hC0, hC⟩ := Amoroso.global_bound (a := b + ε) (by linarith)
      ((Unify.zeroFreeRight_iff_mertens_bound b).1 h ε hε)
    exact ⟨b + ε, C, by linarith, hc, le_rfl, hC0, hC⟩
  · refine ⟨1, 1, by norm_num, le_rfl, by linarith, zero_le_one, fun n => ?_⟩
    simpa using Amoroso.abs_M_le n

lemma M_eq (n : ℕ) : Amoroso.M n = ∑ d ∈ Ioc 0 n, (μ d : ℝ) := by
  rw [Amoroso.M, LiouvilleRH.icc_eq]

/-- A Mertens bound at exponent `a` for `n ≥ 2`, from any `f(N)` with `‖M(N)‖ ≤ c f(N)` for `N ≥ 2`. -/
lemma zeroFreeRight_of_dominated {b : ℝ} {f : ℕ → ℝ} {c : ℝ}
    (hf : ∀ N : ℕ, 2 ≤ N → ‖∑ k ∈ Finset.Icc 1 N, (μ k : ℂ)‖ ≤ c * f N)
    (h : ∀ ε > 0, (fun N : ℕ => f N) =O[atTop] fun N : ℕ => (N : ℝ) ^ (b + ε)) : ZeroFreeRight b := by
  refine (Unify.zeroFreeRight_iff_mertens_bound b).2 fun ε hε => ?_
  refine IsBigO.trans ?_ (h ε hε)
  refine IsBigO.of_bound |c| ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  refine (hf N hN).trans ?_
  rw [Real.norm_eq_abs]
  calc c * f N ≤ |c * f N| := le_abs_self _
    _ = |c| * |f N| := abs_mul _ _

/-! ### Franel and Landau -/

open Franel in
/-- **No zero right of b ⇒ Franel at b**: `∑_ν (r_ν − ν/Φ)² = O(N^{2b−2+ε})` (the library proof, θ re-centred). -/
theorem franel_bound_of_zeroFreeRight {b : ℝ} (h : ZeroFreeRight b) :
    ∀ ε : ℝ, 0 < ε → (fun N : ℕ => Farey.D2 N) =O[atTop] fun N : ℕ => (N : ℝ) ^ (2 * b - 2 + ε) := by
  intro ε hε
  have hb := half_le_of_zeroFreeRight h
  obtain ⟨θ, K, hθ, -, hθb, hK0, hK'⟩ := mertens_global_of_zeroFreeRight h (half_pos hε)
  have hK : ∀ n : ℕ, |∑ d ∈ Ioc 0 n, (μ d : ℝ)| ≤ K * (n : ℝ) ^ θ := fun n => by
    rw [← M_eq]; exact hK' n
  obtain ⟨Z, hZ⟩ := integral_Ef_sq_le hθ hK0 hK
  refine IsBigO.of_bound (256 * (5 / 2 + 2 * |Z|)) ?_
  filter_upwards [Phi_eventually, eventually_ge_atTop 1] with N hΦ hN1
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hx0 : (0 : ℝ) < N := by linarith
  set x : ℝ := (N : ℝ) with hxdef
  set y : ℝ := x ^ (2 * b - 2 + ε) with hydef
  have hy0 : 0 < y := by positivity
  have hD2 : 0 ≤ Farey.D2 N := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.norm_of_nonneg hD2, Real.norm_of_nonneg hy0.le]
  have hxy : x ^ ((2 : ℝ) + (2 * b - 2 + ε)) = x ^ 2 * y := by
    rw [Real.rpow_add hx0, Real.rpow_two]
  have hy1 : x ^ (2 * θ) ≤ x ^ 2 * y := by
    rw [← hxy]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hy2 : 1 ≤ x ^ 2 * y := by
    rw [← hxy]; exact Real.one_le_rpow hx1 (by linarith)
  have hint := hZ N hN1
  have hmain := D2_le hN1
  have hΦN : (Farey.Φ N : ℝ) ≤ x ^ 2 := by
    have := Farey.card_farey_le N
    have : ((Farey.farey N).card : ℝ) ≤ (N : ℝ) * N := by exact_mod_cast this
    simpa [Farey.Φ, sq] using this
  have hZb : Z * x ^ (2 * θ) ≤ |Z| * (x ^ 2 * y) :=
    (mul_le_mul_of_nonneg_right (le_abs_self Z) (by positivity)).trans
      (mul_le_mul_of_nonneg_left hy1 (abs_nonneg Z))
  have hx2 : 0 ≤ x ^ 2 := by positivity
  have hup : (Farey.Φ N : ℝ) ^ 2 * Farey.D2 N ≤ (5 / 2 + 2 * |Z|) * (x ^ 2 * (x ^ 2 * y)) := by
    have hI : 2 * x ^ 2 * (∫ t in (0 : ℝ)..1, Ef N t ^ 2) ≤
        2 * x ^ 2 * (1 / 4 + |Z| * (x ^ 2 * y)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hA : x ^ 2 ≤ x ^ 2 * (x ^ 2 * y) := by nlinarith
    nlinarith
  have hlo : x ^ 2 * x ^ 2 / 256 * Farey.D2 N ≤ (Farey.Φ N : ℝ) ^ 2 * Farey.D2 N := by
    apply mul_le_mul_of_nonneg_right _ hD2
    have : 0 ≤ x ^ 2 / 16 := by positivity
    nlinarith
  have hx4 : 0 < x ^ 2 * x ^ 2 := by positivity
  have : x ^ 2 * x ^ 2 * Farey.D2 N ≤ x ^ 2 * x ^ 2 * (256 * (5 / 2 + 2 * |Z|) * y) := by
    nlinarith
  exact le_of_mul_le_mul_left this hx4

/-- A Franel bound at 2b − 2 + 2ε gives a Landau bound at b + ε, by `D² ≤ N² D2` (any real b). -/
lemma landau_of_franel {b ε : ℝ}
    (h : (fun N : ℕ => Farey.D2 N) =O[atTop] fun N : ℕ => (N : ℝ) ^ (2 * b - 2 + 2 * ε)) :
    (fun N : ℕ => Farey.D N) =O[atTop] fun N : ℕ => (N : ℝ) ^ (b + ε) := by
  obtain ⟨C, hC⟩ := h.bound
  refine IsBigO.of_bound (Real.sqrt |C|) ?_
  filter_upwards [hC, eventually_ge_atTop 1] with N hN hN1
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hx0 : (0 : ℝ) < N := by linarith
  set x : ℝ := (N : ℝ) with hxdef
  have hD2 : 0 ≤ Farey.D2 N := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hD0 : 0 ≤ Farey.D N := by unfold Farey.D; positivity
  have hw : 0 < x ^ (b + ε) := by positivity
  rw [Real.norm_of_nonneg hD2, Real.norm_of_nonneg (by positivity)] at hN
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hw.le]
  have hsq : x ^ 2 * x ^ (2 * b - 2 + 2 * ε) = (x ^ (b + ε)) ^ 2 := by
    rw [← Real.rpow_two (x ^ _), ← Real.rpow_mul hx0.le, ← Real.rpow_two x, ← Real.rpow_add hx0]
    ring_nf
  have h1 := Farey.D_sq_le N
  have h2 : Farey.D N ^ 2 ≤ |C| * (x ^ (b + ε)) ^ 2 := by
    rw [← hsq]
    have := mul_le_mul_of_nonneg_left (hN.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
      (by positivity))) (sq_nonneg x)
    nlinarith
  calc |Farey.D N| ≤ Real.sqrt (|C| * (x ^ (b + ε)) ^ 2) := Real.abs_le_sqrt h2
    _ = Real.sqrt |C| * x ^ (b + ε) := by
      rw [Real.sqrt_mul (abs_nonneg C), Real.sqrt_sq hw.le]

/-- A Landau bound at b + ε for every ε gives no zero right of b (any real b): `|M(N)| ≤ 2π D(N)`. -/
lemma zeroFreeRight_of_landau_bound {b : ℝ}
    (h : ∀ ε > 0, (fun N : ℕ => Farey.D N) =O[atTop] fun N : ℕ => (N : ℝ) ^ (b + ε)) :
    ZeroFreeRight b :=
  zeroFreeRight_of_dominated (fun _ hN => Farey.mertens_le_D hN) h

/-- **Franel for every b**: Θ ≤ b ⇔ `∑_ν (r_ν − ν/Φ)² = O(N^{2b−2+ε})` for every ε > 0. -/
theorem zeroFreeRight_iff_franel_bound (b : ℝ) :
    ZeroFreeRight b ↔ ∀ ε : ℝ, 0 < ε →
      (fun N : ℕ => Farey.D2 N) =O[atTop] fun N : ℕ => (N : ℝ) ^ (2 * b - 2 + ε) :=
  ⟨franel_bound_of_zeroFreeRight, fun h => zeroFreeRight_of_landau_bound fun ε hε =>
    landau_of_franel (h (2 * ε) (by positivity))⟩

/-- **Landau for every b**: Θ ≤ b ⇔ `∑_ν |r_ν − ν/Φ| = O(N^{b+ε})` for every ε > 0. -/
theorem zeroFreeRight_iff_landau_bound (b : ℝ) :
    ZeroFreeRight b ↔ ∀ ε > 0,
      (fun N : ℕ => Farey.D N) =O[atTop] fun N : ℕ => (N : ℝ) ^ (b + ε) :=
  ⟨fun h ε hε => landau_of_franel (franel_bound_of_zeroFreeRight h (2 * ε) (by positivity)),
    zeroFreeRight_of_landau_bound⟩

/-! ### Amoroso -/

/-- **Amoroso for every b**: Θ ≤ b ⇔ `h̃(F_N) = O(N^{b+ε})` for every ε > 0. -/
theorem zeroFreeRight_iff_amoroso (b : ℝ) :
    ZeroFreeRight b ↔ ∀ ε : ℝ, 0 < ε →
      (fun N : ℕ => Amoroso.height (Amoroso.F N)) =O[atTop] fun N : ℕ => (N : ℝ) ^ (b + ε) := by
  constructor
  · intro h ε hε
    obtain ⟨θ, K, hθ, hθ1, hθb, hK0, hK⟩ := mertens_global_of_zeroFreeRight h hε
    obtain ⟨B, hB⟩ := Amoroso.height_F_le hK0 hθ hθ1 hK
    refine IsBigO.of_bound |B| ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (Amoroso.height_nonneg _), abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)]
    calc Amoroso.height (Amoroso.F N) ≤ B * (N : ℝ) ^ θ := hB N hN
      _ ≤ |B| * (N : ℝ) ^ θ := by gcongr; exact le_abs_self B
      _ ≤ |B| * (N : ℝ) ^ (b + ε) := by
          gcongr
  · intro h
    refine zeroFreeRight_of_dominated (c := 4) (fun N _ => ?_) h
    rw [Amoroso.mertens_complex_eq, Complex.norm_real, Real.norm_eq_abs]
    exact Amoroso.abs_M_le_four_mul_height N

end LeanClassics.UnifyFarey
