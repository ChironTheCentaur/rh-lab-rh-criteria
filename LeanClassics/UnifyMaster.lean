/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/UnifyMaster.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
**The master statement, thirty ways.** For every real b (no range condition), the seventeen conditions of
`UnifyAll.master_tfae_all`, eight prime-counting ones, three Farey/height ones and two Bagchi ones are equivalent
(`master_tfae_full`):

18. von Koch: ψ(x) = x + O(x^{b+ε}) for every ε > 0;
19. θ(x) = x + O(x^{b+ε});
20. π(x) = Li(x) + O(x^{b+ε});
21. ψ₁(x) = x²/2 + O(x^{b+1+ε});
22. Mertens I: ∑_{p ≤ N} log p/p = log N + E + O(N^{b−1+ε});
23. Mertens II: ∑_{p ≤ x} 1/p = log log x + B + O(x^{b−1+ε});
24. Mertens III (log form): log ∏_{p ≤ x} (1 − 1/p)⁻¹ = log log x + γ + O(x^{b−1+ε});
25. Mertens III (product form): ∏_{p ≤ x} (1 − 1/p)⁻¹ = e^γ log x (1 + O(x^{b−1+ε}));
26. Franel: ∑_ν (r_ν − ν/Φ)² = O(N^{2b−2+ε});
27. Landau: ∑_ν |r_ν − ν/Φ| = O(N^{b+ε});
28. Amoroso: h̃(∏_{n ≤ N} Φ_n) = O(N^{b+ε});
29. Bagchi: b ≥ 1/2 and ζ is strongly recurrent on b < Re s < 1;
30. b ≥ 1/2 and ζ is a uniform limit on compacts of b < Re s < 1 of twisted Euler products
    ∏_{p ≤ P} (1 − θ_p p^{-s})^{-1}, |θ_p| = 1 (`BagchiSupport.EulerDense`).

Rows 18–21 are `UnifyPsi`, rows 22–25 `UnifyMertens`, rows 26–28 `UnifyFarey`, rows 29–30 `BagchiConverse`
(the `b ≥ 1/2` conjunct is automatic on the other rows: `Abscissa.half_le_of_zeroFreeRight`).
At b = 1/2 each is a library criterion; they are re-derived below from the master and checked `rfl`-identical
to the library statements (b + 1, b − 1 and 2b − 2 at b = 1/2 are rewritten to the library's 3/2, −1/2 and −1).
-/
import LeanClassics.UnifyAll
import LeanClassics.UnifyMertens
import LeanClassics.UnifyFarey
import LeanClassics.BagchiConverse

open Complex Filter Topology Asymptotics
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace LeanClassics.UnifyMaster

open LeanClassics.SBMGen LeanClassics.Abscissa LeanClassics.Unify
open LeanClassics.Lagarias (ξ)

/-- **The master statement.** For every real b, thirty conditions are equivalent. -/
theorem master_tfae_full (b : ℝ) : List.TFAE
    [ZeroFreeRight b,
     zeroAbscissa ≤ b,
     ∀ s : ℂ, b < s.re → ξ s ≠ 0 → 0 < (logDeriv ξ s).re,
     ∀ t : ℝ, StrictMonoOn (fun σ : ℝ => ‖ξ ((σ : ℂ) + t * I)‖) (Set.Ioi b),
     ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {s | b < s.re} ∧ ∀ s : ℂ, 1 < s.re → g s = (riemannZeta s)⁻¹,
     ∀ σ : ℝ, b < σ → 0 < σ → σ < 1 → Salem.SalemCondition σ,
     ∀ ε > 0, (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)) =O[atTop]
       fun n : ℕ => (n : ℝ) ^ (b + ε),
     ∀ ε : ℝ, 0 < ε → (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n : ℝ)) =O[atTop]
       fun N : ℕ => (N : ℝ) ^ (b + ε),
     ∀ ε > 0, (fun n : ℕ => ((Redheffer.redheffer n).det : ℂ)) =O[atTop]
       fun n : ℕ => (n : ℝ) ^ (b + ε),
     ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {s | b < s.re} ∧
       ∀ s : ℂ, 1 < s.re → g s = deriv riemannZeta s / riemannZeta s + (s - 1)⁻¹,
     ∀ σ : ℝ, b < σ → ∃ L : ℝ,
       Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) / (n : ℝ) ^ σ) atTop (𝓝 L),
     ∀ σ : ℝ, b < σ → ∃ L : ℝ,
       Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n : ℝ) / (n : ℝ) ^ σ)
         atTop (𝓝 L),
     ∀ ε : ℝ, 0 < ε → (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) / n) =O[atTop]
       fun N : ℕ => (N : ℝ) ^ (b - 1 + ε),
     ∀ ε > 0, Riesz.riesz =O[atTop] fun x : ℝ => x ^ (b / 2 + ε),
     ∀ ε > 0, BaezDuarte.c =O[atTop] fun k : ℕ => (k : ℝ) ^ (b / 2 - 1 + ε),
     ∀ ε > 0, HardyLittlewood.hl =O[atTop] fun x : ℝ => x ^ (b / 2 - 1 / 2 + ε),
     ∀ ε : ℝ, 0 < ε → (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n : ℝ) / n)
       =O[atTop] fun N : ℕ => (N : ℝ) ^ (b - 1 + ε),
     ∀ ε > 0, (fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => x ^ (b + ε),
     ∀ ε > 0, (fun x : ℝ => Chebyshev.theta x - x) =O[atTop] fun x : ℝ => x ^ (b + ε),
     ∀ ε > 0, (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t)
       =O[atTop] fun x : ℝ => x ^ (b + ε),
     ∀ ε : ℝ, 0 < ε → (fun x : ℝ => PsiOne.psi1 x - x ^ 2 / 2) =O[atTop] fun x : ℝ => x ^ (b + 1 + ε),
     ∀ ε : ℝ, 0 < ε →
       (fun N : ℕ => ∑ p ∈ Finset.Icc 1 N with p.Prime, Real.log p / p - Real.log N - MertensFirstRH.E)
         =O[atTop] fun N : ℕ => (N : ℝ) ^ (b - 1 + ε),
     ∀ ε : ℝ, 0 < ε → (fun x : ℝ => MertensSecondRH.P x - Real.log (Real.log x) - MertensSecondRH.B)
       =O[atTop] fun x : ℝ => x ^ (b - 1 + ε),
     ∀ ε : ℝ, 0 < ε →
       (fun x : ℝ => Real.log (MertensThirdRH.Q x) - Real.log (Real.log x) - Real.eulerMascheroniConstant)
         =O[atTop] fun x : ℝ => x ^ (b - 1 + ε),
     ∀ ε : ℝ, 0 < ε →
       (fun x : ℝ => MertensThirdRH.Q x / (Real.exp Real.eulerMascheroniConstant * Real.log x) - 1)
         =O[atTop] fun x : ℝ => x ^ (b - 1 + ε),
     ∀ ε : ℝ, 0 < ε → (fun N : ℕ => Farey.D2 N) =O[atTop] fun N : ℕ => (N : ℝ) ^ (2 * b - 2 + ε),
     ∀ ε > 0, (fun N : ℕ => Farey.D N) =O[atTop] fun N : ℕ => (N : ℝ) ^ (b + ε),
     ∀ ε : ℝ, 0 < ε →
       (fun N : ℕ => Amoroso.height (Amoroso.F N)) =O[atTop] fun N : ℕ => (N : ℝ) ^ (b + ε),
     1 / 2 ≤ b ∧ BagchiRecurrence.StronglyRecurrent b,
     1 / 2 ≤ b ∧ BagchiSupport.EulerDense b] := by
  have h := UnifyAll.master_tfae_all b
  tfae_have 1 ↔ 2 := h.out 1 2
  tfae_have 1 ↔ 3 := h.out 1 3
  tfae_have 1 ↔ 4 := h.out 1 4
  tfae_have 1 ↔ 5 := h.out 1 5
  tfae_have 1 ↔ 6 := h.out 1 6
  tfae_have 1 ↔ 7 := h.out 1 7
  tfae_have 1 ↔ 8 := h.out 1 8
  tfae_have 1 ↔ 9 := h.out 1 9
  tfae_have 1 ↔ 10 := h.out 1 10
  tfae_have 1 ↔ 11 := h.out 1 11
  tfae_have 1 ↔ 12 := h.out 1 12
  tfae_have 1 ↔ 13 := h.out 1 13
  tfae_have 1 ↔ 14 := h.out 1 14
  tfae_have 1 ↔ 15 := h.out 1 15
  tfae_have 1 ↔ 16 := h.out 1 16
  tfae_have 1 ↔ 17 := h.out 1 17
  tfae_have 1 ↔ 18 := UnifyPsi.zeroFreeRight_iff_psi_bound b
  tfae_have 1 ↔ 19 := UnifyPsi.zeroFreeRight_iff_theta_bound b
  tfae_have 1 ↔ 20 := UnifyPsi.zeroFreeRight_iff_primeCounting_bound b
  tfae_have 1 ↔ 21 := UnifyPsi.zeroFreeRight_iff_psi1_bound b
  tfae_have 1 ↔ 22 := UnifyMertens.zeroFreeRight_iff_sum_log_prime_div b
  tfae_have 1 ↔ 23 := UnifyMertens.zeroFreeRight_iff_sum_inv_prime b
  tfae_have 1 ↔ 24 := UnifyMertens.zeroFreeRight_iff_log_prod b
  tfae_have 1 ↔ 25 := UnifyMertens.zeroFreeRight_iff_prod b
  tfae_have 1 ↔ 26 := UnifyFarey.zeroFreeRight_iff_franel_bound b
  tfae_have 1 ↔ 27 := UnifyFarey.zeroFreeRight_iff_landau_bound b
  tfae_have 1 ↔ 28 := UnifyFarey.zeroFreeRight_iff_amoroso b
  tfae_have 1 ↔ 29 := ⟨fun h => ⟨half_le_of_zeroFreeRight h,
      (BagchiConverse.stronglyRecurrent_iff_zeroFreeRight (half_le_of_zeroFreeRight h)).mpr h⟩,
    fun h => (BagchiConverse.stronglyRecurrent_iff_zeroFreeRight h.1).mp h.2⟩
  tfae_have 1 ↔ 30 := ⟨fun h => ⟨half_le_of_zeroFreeRight h,
      (BagchiConverse.eulerDense_iff_zeroFreeRight (half_le_of_zeroFreeRight h)).mpr h⟩,
    fun h => (BagchiConverse.eulerDense_iff_zeroFreeRight h.1).mp h.2⟩
  tfae_finish

/-! ### The b = 1/2 criteria, re-derived from the master -/

theorem riemannHypothesis_iff_psi_bound_of_master :
    RiemannHypothesis ↔ ∀ ε > 0, (fun x : ℝ => Chebyshev.psi x - x) =O[atTop]
      fun x : ℝ => x ^ ((1 : ℝ) / 2 + ε) :=
  riemannHypothesis_iff_zeroFreeRight_half.trans ((master_tfae_full (1 / 2)).out 1 18)

example : type_of% @riemannHypothesis_iff_psi_bound_of_master = type_of% @LeanClassics.VonKoch.riemannHypothesis_iff_psi_bound := rfl

theorem riemannHypothesis_iff_theta_bound_of_master :
    RiemannHypothesis ↔ ∀ ε > 0, (fun x : ℝ => Chebyshev.theta x - x) =O[atTop]
      fun x : ℝ => x ^ ((1 : ℝ) / 2 + ε) :=
  riemannHypothesis_iff_zeroFreeRight_half.trans ((master_tfae_full (1 / 2)).out 1 19)

example : type_of% @riemannHypothesis_iff_theta_bound_of_master = type_of% @LeanClassics.PiCriterion.riemannHypothesis_iff_theta_bound := rfl

theorem riemannHypothesis_iff_primeCounting_bound_of_master :
    RiemannHypothesis ↔ ∀ ε > 0,
      (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t)
        =O[atTop] fun x : ℝ => x ^ ((1 : ℝ) / 2 + ε) :=
  riemannHypothesis_iff_zeroFreeRight_half.trans ((master_tfae_full (1 / 2)).out 1 20)

example : type_of% @riemannHypothesis_iff_primeCounting_bound_of_master = type_of% @LeanClassics.PiCriterion.riemannHypothesis_iff_primeCounting_bound := rfl

theorem riemannHypothesis_iff_psi1_bound_of_master :
    RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε →
      (fun x : ℝ => PsiOne.psi1 x - x ^ 2 / 2) =O[atTop] fun x : ℝ => x ^ ((3 : ℝ) / 2 + ε) := by
  have e : (1 : ℝ) / 2 + 1 = 3 / 2 := by norm_num
  refine riemannHypothesis_iff_zeroFreeRight_half.trans (((master_tfae_full (1 / 2)).out 1 21).trans ?_)
  simp only [e]

example : type_of% @riemannHypothesis_iff_psi1_bound_of_master =
    type_of% @LeanClassics.PsiOne.riemannHypothesis_iff_psi1_bound := rfl

theorem riemannHypothesis_iff_sum_log_prime_div_of_master :
    RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε →
      (fun N : ℕ => ∑ p ∈ Finset.Icc 1 N with p.Prime, Real.log p / p - Real.log N - MertensFirstRH.E)
        =O[atTop] fun N : ℕ => (N : ℝ) ^ (-(1 : ℝ) / 2 + ε) := by
  have e : ∀ ε : ℝ, (1 : ℝ) / 2 - 1 + ε = -(1 : ℝ) / 2 + ε := fun ε => by ring
  refine riemannHypothesis_iff_zeroFreeRight_half.trans (((master_tfae_full (1 / 2)).out 1 22).trans ?_)
  simp only [e]

example : type_of% @riemannHypothesis_iff_sum_log_prime_div_of_master = type_of% @LeanClassics.MertensFirstRH.riemannHypothesis_iff_sum_log_prime_div := rfl

theorem riemannHypothesis_iff_sum_inv_prime_of_master :
    RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε →
      (fun x : ℝ => MertensSecondRH.P x - Real.log (Real.log x) - MertensSecondRH.B) =O[atTop]
        fun x : ℝ => x ^ (-(1 : ℝ) / 2 + ε) := by
  have e : ∀ ε : ℝ, (1 : ℝ) / 2 - 1 + ε = -(1 : ℝ) / 2 + ε := fun ε => by ring
  refine riemannHypothesis_iff_zeroFreeRight_half.trans (((master_tfae_full (1 / 2)).out 1 23).trans ?_)
  simp only [e]

example : type_of% @riemannHypothesis_iff_sum_inv_prime_of_master = type_of% @LeanClassics.MertensSecondRH.riemannHypothesis_iff_sum_inv_prime := rfl

theorem riemannHypothesis_iff_log_prod_of_master :
    RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε →
      (fun x : ℝ => Real.log (MertensThirdRH.Q x) - Real.log (Real.log x) - Real.eulerMascheroniConstant)
        =O[atTop] fun x : ℝ => x ^ (-(1 : ℝ) / 2 + ε) := by
  have e : ∀ ε : ℝ, (1 : ℝ) / 2 - 1 + ε = -(1 : ℝ) / 2 + ε := fun ε => by ring
  refine riemannHypothesis_iff_zeroFreeRight_half.trans (((master_tfae_full (1 / 2)).out 1 24).trans ?_)
  simp only [e]

example : type_of% @riemannHypothesis_iff_log_prod_of_master = type_of% @LeanClassics.MertensThirdRH.riemannHypothesis_iff_log_prod := rfl

theorem riemannHypothesis_iff_prod_of_master :
    RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε →
      (fun x : ℝ => MertensThirdRH.Q x / (Real.exp Real.eulerMascheroniConstant * Real.log x) - 1)
        =O[atTop] fun x : ℝ => x ^ (-(1 : ℝ) / 2 + ε) := by
  have e : ∀ ε : ℝ, (1 : ℝ) / 2 - 1 + ε = -(1 : ℝ) / 2 + ε := fun ε => by ring
  refine riemannHypothesis_iff_zeroFreeRight_half.trans (((master_tfae_full (1 / 2)).out 1 25).trans ?_)
  simp only [e]

example : type_of% @riemannHypothesis_iff_prod_of_master = type_of% @LeanClassics.MertensThirdRH.riemannHypothesis_iff_prod := rfl

theorem riemannHypothesis_iff_franel_bound_of_master :
    RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε →
      (fun N : ℕ => Farey.D2 N) =O[atTop] fun N : ℕ => (N : ℝ) ^ (-1 + ε) := by
  have e : ∀ ε : ℝ, 2 * ((1 : ℝ) / 2) - 2 + ε = -1 + ε := fun ε => by ring
  refine riemannHypothesis_iff_zeroFreeRight_half.trans (((master_tfae_full (1 / 2)).out 1 26).trans ?_)
  simp only [e]

example : type_of% @riemannHypothesis_iff_franel_bound_of_master = type_of% @LeanClassics.Franel.riemannHypothesis_iff_franel_bound := rfl

theorem riemannHypothesis_iff_landau_bound_of_master :
    RiemannHypothesis ↔ ∀ ε > 0,
      (fun N : ℕ => Farey.D N) =O[atTop] fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 2 + ε) :=
  riemannHypothesis_iff_zeroFreeRight_half.trans ((master_tfae_full (1 / 2)).out 1 27)

example : type_of% @riemannHypothesis_iff_landau_bound_of_master = type_of% @LeanClassics.Franel.riemannHypothesis_iff_landau_bound := rfl

theorem riemannHypothesis_iff_amoroso_of_master :
    RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε →
      (fun N : ℕ => Amoroso.height (Amoroso.F N)) =O[atTop] fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 2 + ε) :=
  riemannHypothesis_iff_zeroFreeRight_half.trans ((master_tfae_full (1 / 2)).out 1 28)

example : type_of% @riemannHypothesis_iff_amoroso_of_master = type_of% @LeanClassics.Amoroso.riemannHypothesis_iff_amoroso := rfl

end LeanClassics.UnifyMaster
