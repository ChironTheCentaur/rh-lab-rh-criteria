/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/Redheffer.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
Redheffer's criterion (1977), sufficient direction. The Redheffer matrix R_n (n × n, entries 0/1)
has R[i][j] = 1 iff j = 1 or i ∣ j (1-indexed). Then

  det R_n = M(n) = ∑_{k ≤ n} μ(k)                         (`det_redheffer`),

so det R_n = O(n^{1/2+ε}) for every ε > 0 implies RH (`riemannHypothesis_of_det_redheffer_bound`,
via Littlewood's criterion `LeanClassics.Mertens.littlewood_criterion`). The converse is not proved.

Proof of the identity: R = Z with its first column replaced by all ones, where Z[i][j] = [i ∣ j] is
unit upper triangular. Splitting that column as Z's own first column e₁ plus u = (0, 1, …, 1) gives
det R = det Z + det(Z with first column u) = 1 + (adj Z · u)₁ by Cramer's rule, and the first row of
adj Z = Z⁻¹ is (μ(1), …, μ(n)) because ∑_{d ∣ k} μ(d) = [k = 1].
-/
import LeanClassics.MertensCriterion

open Matrix Filter Asymptotics
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace LeanClassics.Redheffer

/-- The divisibility matrix Z[i][j] = [i+1 ∣ j+1] (0-indexed). -/
def Z (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := fun i j => if (i : ℕ) + 1 ∣ (j : ℕ) + 1 then 1 else 0

/-- The Redheffer matrix R[i][j] = 1 iff j = 0 or i+1 ∣ j+1 (0-indexed). -/
def redheffer (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if (j : ℕ) = 0 ∨ (i : ℕ) + 1 ∣ (j : ℕ) + 1 then 1 else 0

lemma Z_upper (n : ℕ) : (Z n).IsUpperTriangular := by
  intro i j hij
  simp only [Z, id] at hij ⊢
  rw [if_neg]
  intro hd
  have := Nat.le_of_dvd (by omega) hd
  have : (j : ℕ) < i := hij
  omega

lemma det_Z (n : ℕ) : (Z n).det = 1 := by
  rw [det_of_isUpperTriangular (Z_upper n)]
  exact Finset.prod_eq_one (fun i _ => by simp [Z])

/-- The row vector μ = (μ(1), …, μ(n)) satisfies μ Z = e₁. -/
lemma vecMul_mu_Z (n : ℕ) :
    vecMul (fun i : Fin (n + 1) => (μ ((i : ℕ) + 1) : ℤ)) (Z (n + 1)) = Pi.single 0 1 := by
  funext j
  simp only [vecMul, dotProduct, Z, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => (i : ℕ) + 1 ∣ (j : ℕ) + 1),
      (μ ((i : ℕ) + 1) : ℤ) = ∑ d ∈ ((j : ℕ) + 1).divisors, (μ d : ℤ) := by
    refine Finset.sum_nbij' (fun i => (i : ℕ) + 1) (fun d => ⟨(d - 1) % (n + 1), Nat.mod_lt _ (by omega)⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [Nat.mem_divisors, hi]
    · intro d hd
      simp only [Nat.mem_divisors] at hd
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd.1 (by omega)
      have hdle : d ≤ (j : ℕ) + 1 := Nat.le_of_dvd (by omega) hd.1
      have hj := j.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Nat.mod_eq_of_lt (by omega), Nat.sub_add_cancel hd0]
      exact hd.1
    · intro i _
      apply Fin.ext
      simp [Nat.mod_eq_of_lt i.2]
    · intro d hd
      simp only [Nat.mem_divisors] at hd
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd.1 (by omega)
      have hdle : d ≤ (j : ℕ) + 1 := Nat.le_of_dvd (by omega) hd.1
      have hj := j.2
      simp only
      rw [Nat.mod_eq_of_lt (by omega), Nat.sub_add_cancel hd0]
    · intro i _; rfl
  rw [hsum]
  have := congrArg (fun f : ArithmeticFunction ℤ => f ((j : ℕ) + 1))
    ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at this
  rw [this]
  by_cases hj : j = 0
  · subst hj; simp
  · have hj' : (j : ℕ) + 1 ≠ 1 := by
      intro h; apply hj; apply Fin.ext; rw [Fin.val_zero]; omega
    rw [if_neg hj', Pi.single_eq_of_ne hj]

/-- Redheffer (1977): det R_n = M(n). -/
theorem det_redheffer (n : ℕ) :
    (redheffer (n + 1)).det = ∑ k ∈ Finset.Icc 1 (n + 1), (μ k : ℤ) := by
  set u : Fin (n + 1) → ℤ := fun i => if (i : ℕ) = 0 then 0 else 1 with hu
  have hR : redheffer (n + 1) = (Z (n + 1)).updateCol 0 ((fun i => Z (n + 1) i 0) + u) := by
    ext i j
    by_cases hj : j = 0
    · subst hj
      simp only [updateCol_self, Pi.add_apply, redheffer, Z, hu, Fin.val_zero, true_or, if_true,
        zero_add, Nat.dvd_one]
      by_cases hi : (i : ℕ) = 0 <;> simp [hi]
    · have hj' : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
      rw [updateCol_ne hj]
      simp [redheffer, Z, hj']
  have hadj : ∀ k, adjugate (Z (n + 1)) 0 k = (μ ((k : ℕ) + 1) : ℤ) := by
    have h1 := congrArg (fun v => vecMul v (adjugate (Z (n + 1)))) (vecMul_mu_Z n)
    simp only [vecMul_vecMul, mul_adjugate, det_Z, one_smul, vecMul_one] at h1
    intro k
    have := congrFun h1 k
    rw [this]
    simp [vecMul, dotProduct, Pi.single_apply]
  rw [hR, det_updateCol_add, updateCol_eq_self, det_Z, ← cramer_apply,
    cramer_eq_adjugate_mulVec]
  simp only [mulVec, dotProduct, hadj, hu, mul_ite, mul_zero, mul_one]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, if_true, Fin.val_succ, Nat.add_one_ne_zero, if_false, zero_add]
  rw [Fin.sum_univ_eq_sum_range (fun i => (μ (i + 1 + 1) : ℤ)) n]
  clear hR hadj hu u
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega), ← ih]
    ring

/-- **Redheffer's criterion**, sufficient direction: if det R_n = O(n^{1/2+ε}) for every ε > 0,
then the Riemann hypothesis holds. -/
theorem riemannHypothesis_of_det_redheffer_bound
    (h : ∀ ε > 0, (fun n : ℕ => ((redheffer n).det : ℂ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 2 + ε)) :
    RiemannHypothesis := by
  refine LeanClassics.Mertens.littlewood_criterion fun ε hε => ?_
  refine (h ε hε).congr' ?_ (Eventually.of_forall fun _ => rfl)
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [det_redheffer]
  push_cast
  rfl

end LeanClassics.Redheffer
