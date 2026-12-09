/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/UnifyAll.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
**The master statement, seventeen ways.** For every real b (no range condition), the nine conditions of
`UnifyArith.master_tfae_arith` and eight more are equivalent (`master_tfae_all`):

10. ζ'/ζ(s) + 1/(s − 1) continues holomorphically from Re s > 1 to Re s > b;
11. ∑ μ(n)/n^σ converges for every σ > b;
12. ∑ λ(n)/n^σ converges for every σ > b;
13. ∑_{n ≤ N} μ(n)/n = O(N^{b−1+ε}) for every ε > 0;
14. Riesz: R(x) = O(x^{b/2+ε}) for every ε > 0;
15. Báez-Duarte: c_k = O(k^{b/2−1+ε}) for every ε > 0;
16. Hardy–Littlewood: H(x) = O(x^{b/2−1/2+ε}) for every ε > 0;
17. ∑_{n ≤ N} λ(n)/n = O(N^{b−1+ε}) for every ε > 0.

At b = 1/2 each is a library criterion; they are re-derived below from the master and checked `rfl`-identical to
the library statements (the exponents b − 1, b/2, b/2 − 1, b/2 − 1/2 at b = 1/2 are rewritten to the library's
−1/2, 1/4, −3/4, −1/4 by `ring`).
-/
import LeanClassics.UnifyHL
import LeanClassics.UnifyLiouvilleDiv

open Complex Filter Topology Asymptotics
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace LeanClassics.UnifyAll

open LeanClassics.SBMGen LeanClassics.Abscissa LeanClassics.Unify
open LeanClassics.Lagarias (ξ)

/-- **The master statement.** For every real b, seventeen conditions are equivalent. -/
theorem master_tfae_all (b : ℝ) : List.TFAE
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
       =O[atTop] fun N : ℕ => (N : ℝ) ^ (b - 1 + ε)] := by
  have h := UnifyArith.master_tfae_arith b
  tfae_have 1 ↔ 2 := h.out 1 2
  tfae_have 1 ↔ 3 := h.out 1 3
  tfae_have 1 ↔ 4 := h.out 1 4
  tfae_have 1 ↔ 5 := h.out 1 5
  tfae_have 1 ↔ 6 := h.out 1 6
  tfae_have 1 ↔ 7 := h.out 1 7
  tfae_have 1 ↔ 8 := h.out 1 8
  tfae_have 1 ↔ 9 := h.out 1 9
  tfae_have 1 ↔ 10 := UnifySeries.zeroFreeRight_iff_logDeriv_continuation b
  tfae_have 1 ↔ 11 := UnifySeries.zeroFreeRight_iff_moebius_series_converges b
  tfae_have 1 ↔ 12 := UnifySeries.zeroFreeRight_iff_liouville_series_converges b
  tfae_have 1 ↔ 13 := UnifySeries.zeroFreeRight_iff_sum_moebius_div_isBigO b
  tfae_have 1 ↔ 14 := UnifyRiesz.zeroFreeRight_iff_riesz_bound b
  tfae_have 1 ↔ 15 := UnifyRiesz.zeroFreeRight_iff_c_bound b
  tfae_have 1 ↔ 16 := UnifyHL.zeroFreeRight_iff_hl_bound b
  tfae_have 1 ↔ 17 := UnifyLiouvilleDiv.zeroFreeRight_iff_sum_liouville_div_isBigO b
  tfae_finish

/-! ### The b = 1/2 criteria, re-derived from the master -/

theorem riemannHypothesis_iff_logDeriv_continuation_of_master :
    RiemannHypothesis ↔ ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {s | 1 / 2 < s.re} ∧
      ∀ s : ℂ, 1 < s.re → g s = deriv riemannZeta s / riemannZeta s + (s - 1)⁻¹ :=
  riemannHypothesis_iff_zeroFreeRight_half.trans ((master_tfae_all (1 / 2)).out 1 10)

theorem riemannHypothesis_iff_moebius_series_converges_of_master :
    RiemannHypothesis ↔ ∀ σ : ℝ, 1 / 2 < σ → ∃ L : ℝ,
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) / (n : ℝ) ^ σ) atTop (𝓝 L) :=
  riemannHypothesis_iff_zeroFreeRight_half.trans ((master_tfae_all (1 / 2)).out 1 11)

theorem riemannHypothesis_iff_liouville_series_converges_of_master :
    RiemannHypothesis ↔ ∀ σ : ℝ, 1 / 2 < σ → ∃ L : ℝ,
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N,
        (ArithmeticFunction.liouville n : ℝ) / (n : ℝ) ^ σ) atTop (𝓝 L) :=
  riemannHypothesis_iff_zeroFreeRight_half.trans ((master_tfae_all (1 / 2)).out 1 12)

theorem riemannHypothesis_iff_sum_moebius_div_isBigO_of_master :
    RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε →
      (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) / n) =O[atTop]
        fun N : ℕ => (N : ℝ) ^ (-(1 : ℝ) / 2 + ε) := by
  refine riemannHypothesis_iff_zeroFreeRight_half.trans (((master_tfae_all (1 / 2)).out 1 13).trans ?_)
  have e : ∀ ε : ℝ, (1 : ℝ) / 2 - 1 + ε = -(1 : ℝ) / 2 + ε := fun ε => by ring
  simp only [e]

theorem riemannHypothesis_iff_riesz_bound_of_master :
    RiemannHypothesis ↔ ∀ ε > 0, Riesz.riesz =O[atTop] fun x : ℝ => x ^ ((1 : ℝ) / 4 + ε) := by
  refine riemannHypothesis_iff_zeroFreeRight_half.trans (((master_tfae_all (1 / 2)).out 1 14).trans ?_)
  have e : ∀ ε : ℝ, (1 : ℝ) / 2 / 2 + ε = (1 : ℝ) / 4 + ε := fun ε => by ring
  simp only [e]

theorem riemannHypothesis_iff_c_bound_of_master :
    RiemannHypothesis ↔
      ∀ ε > 0, BaezDuarte.c =O[atTop] fun k : ℕ => (k : ℝ) ^ (-(3 : ℝ) / 4 + ε) := by
  refine riemannHypothesis_iff_zeroFreeRight_half.trans (((master_tfae_all (1 / 2)).out 1 15).trans ?_)
  have e : ∀ ε : ℝ, (1 : ℝ) / 2 / 2 - 1 + ε = -(3 : ℝ) / 4 + ε := fun ε => by ring
  simp only [e]

theorem riemannHypothesis_iff_hl_bound_of_master :
    RiemannHypothesis ↔
      ∀ ε > 0, HardyLittlewood.hl =O[atTop] fun x : ℝ => x ^ (-(1 : ℝ) / 4 + ε) := by
  refine riemannHypothesis_iff_zeroFreeRight_half.trans (((master_tfae_all (1 / 2)).out 1 16).trans ?_)
  have e : ∀ ε : ℝ, (1 : ℝ) / 2 / 2 - 1 / 2 + ε = -(1 : ℝ) / 4 + ε := fun ε => by ring
  simp only [e]

theorem riemannHypothesis_iff_sum_liouville_div_isBigO_of_master :
    RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε →
      (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n : ℝ) / n) =O[atTop]
        fun N : ℕ => (N : ℝ) ^ (-(1 : ℝ) / 2 + ε) := by
  refine riemannHypothesis_iff_zeroFreeRight_half.trans (((master_tfae_all (1 / 2)).out 1 17).trans ?_)
  have e : ∀ ε : ℝ, (1 : ℝ) / 2 - 1 + ε = -(1 : ℝ) / 2 + ε := fun ε => by ring
  simp only [e]

/-- Each derived statement is literally the library's b = 1/2 criterion. -/
example : type_of% @riemannHypothesis_iff_logDeriv_continuation_of_master =
    type_of% @LeanClassics.ZetaContinuation.riemannHypothesis_iff_logDeriv_continuation := rfl
example : type_of% @riemannHypothesis_iff_moebius_series_converges_of_master =
    type_of% @LeanClassics.MoebiusSeries.riemannHypothesis_iff_moebius_series_converges := rfl
example : type_of% @riemannHypothesis_iff_liouville_series_converges_of_master =
    type_of% @LeanClassics.LiouvilleSeries.riemannHypothesis_iff_liouville_series_converges := rfl
example : type_of% @riemannHypothesis_iff_sum_moebius_div_isBigO_of_master =
    type_of% @LeanClassics.MoebiusDivN.riemannHypothesis_iff_sum_moebius_div_isBigO := rfl
example : type_of% @riemannHypothesis_iff_riesz_bound_of_master =
    type_of% @LeanClassics.Riesz.riemannHypothesis_iff_riesz_bound := rfl
example : type_of% @riemannHypothesis_iff_c_bound_of_master =
    type_of% @LeanClassics.BaezDuarte.riemannHypothesis_iff_c_bound := rfl

example : type_of% @riemannHypothesis_iff_hl_bound_of_master =
    type_of% @LeanClassics.HardyLittlewood.riemannHypothesis_iff_hl_bound := rfl
example : type_of% @riemannHypothesis_iff_sum_liouville_div_isBigO_of_master =
    type_of% @LeanClassics.LiouvilleDivN.riemannHypothesis_iff_sum_liouville_div_isBigO := rfl

end LeanClassics.UnifyAll
