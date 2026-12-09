/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/Unify.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
**One statement over the RH criteria.** For every real b the following are equivalent
(`master_tfae`), with no range condition on b:

1. ζ has no zero with Re s > b (`SBMGen.ZeroFreeRight b`);
2. Θ ≤ b, where Θ = sup Re ρ is the zero abscissa (`Abscissa.zeroAbscissa`);
3. Re ξ'/ξ(s) > 0 whenever Re s > b and ξ(s) ≠ 0 (Lagarias);
4. σ ↦ |ξ(σ + it)| is strictly increasing on (b, ∞) for every t (Sondow–Dumitrescu);
5. 1/ζ continues holomorphically from Re s > 1 to Re s > b;
6. Salem's integral equation has only the zero solution at every σ ∈ (b, 1) with σ > 0;
7. M(x) = ∑_{n ≤ x} μ(n) = O(x^{b+ε}) for every ε > 0 (Littlewood).

RH is the case b = 1/2 (`riemannHypothesis_iff_zeroAbscissa_eq_half`), and the seven b = 1/2 criteria of
the library are re-derived from the master with the same statements (`*_of_master`; the `example`s at the end
check by `rfl` that each derived statement is literally the library's). For b < 1/2 all seven fail (zeros on the
critical line); for b ≥ 1 all seven hold. On 1/2 ≤ b < 1 the Sekatskii–Beltraminelli–Merlini identity is an
eighth equivalent (`zeroAbscissa_le_iff_sbm_mul`, from `SBMGen.zeroFreeRight_iff_sbm_mul`).
-/
import LeanClassics.MertensB

open Complex Filter Asymptotics
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace LeanClassics.Unify

open LeanClassics.SBMGen LeanClassics.Abscissa
open LeanClassics.Lagarias (ξ)

/-- |M(n)| ≤ n. -/
lemma norm_mertens_le (n : ℕ) : ‖∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)‖ ≤ n := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k ∈ Finset.Icc 1 n, ‖(μ k : ℂ)‖ ≤ ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [Complex.norm_intCast]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    _ = n := by simp

/-- **Littlewood's criterion for every real b.** ζ has no zero with Re s > b iff M(x) = O(x^{b+ε}) for
every ε > 0. -/
theorem zeroFreeRight_iff_mertens_bound (b : ℝ) :
    ZeroFreeRight b ↔ ∀ ε > 0, (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (b + ε) := by
  refine ⟨fun h => ?_, fun h => zeroFreeRight_of_mertens_bound h⟩
  have hb := half_le_of_zeroFreeRight h
  rcases lt_or_ge b 1 with hb1 | hb1
  · exact MertensB.mertens_bound_of_zeroFreeRight h hb hb1
  intro ε hε
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc ‖∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)‖ ≤ n := norm_mertens_le n
    _ = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (n : ℝ) ^ (b + ε) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)

/-- **The master statement.** For every real b, seven conditions are equivalent; each b = 1/2 criterion of
the library is one of them at b = 1/2. -/
theorem master_tfae (b : ℝ) : List.TFAE
    [ZeroFreeRight b,
     zeroAbscissa ≤ b,
     ∀ s : ℂ, b < s.re → ξ s ≠ 0 → 0 < (logDeriv ξ s).re,
     ∀ t : ℝ, StrictMonoOn (fun σ : ℝ => ‖ξ ((σ : ℂ) + t * I)‖) (Set.Ioi b),
     ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {s | b < s.re} ∧ ∀ s : ℂ, 1 < s.re → g s = (riemannZeta s)⁻¹,
     ∀ σ : ℝ, b < σ → 0 < σ → σ < 1 → Salem.SalemCondition σ,
     ∀ ε > 0, (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)) =O[atTop]
       fun n : ℕ => (n : ℝ) ^ (b + ε)] := by
  tfae_have 1 ↔ 2 := zeroFreeRight_iff_zeroAbscissa_le b
  tfae_have 1 ↔ 3 := zeroFreeRight_iff_re_logDeriv_xi_pos b
  tfae_have 1 ↔ 4 := zeroFreeRight_iff_strictMonoOn_norm_xi b
  tfae_have 1 ↔ 5 := zeroFreeRight_iff_inv_zeta_continuation b
  tfae_have 1 ↔ 6 := zeroFreeRight_iff_salem b
  tfae_have 1 ↔ 7 := zeroFreeRight_iff_mertens_bound b
  tfae_finish

/-- The Sekatskii–Beltraminelli–Merlini identity on the line b as a statement about Θ (1/2 ≤ b < 1, a > 0). -/
theorem zeroAbscissa_le_iff_sbm_mul {a b : ℝ} (ha : 0 < a) (hb : 1 / 2 ≤ b) (hb1 : b < 1) :
    zeroAbscissa ≤ b ↔
      a / Real.pi * ∫ t : ℝ,
          Real.log ‖riemannZeta ((b : ℂ) + (t : ℂ) * I) * ((b : ℂ) - 1 + (t : ℂ) * I)‖
            / (a ^ 2 + t ^ 2)
        = Real.log ‖riemannZeta ((a : ℂ) + b) * ((a : ℂ) + b - 1)‖ :=
  (zeroFreeRight_iff_zeroAbscissa_le b).symm.trans (zeroFreeRight_iff_sbm_mul ha hb hb1)

/-! ### The b = 1/2 criteria, re-derived from the master -/

theorem riemannHypothesis_iff_re_logDeriv_xi_pos_of_master :
    RiemannHypothesis ↔ ∀ s : ℂ, 1 / 2 < s.re → ξ s ≠ 0 → 0 < (logDeriv ξ s).re :=
  riemannHypothesis_iff_zeroFreeRight_half.trans ((master_tfae (1 / 2)).out 1 3)

theorem riemannHypothesis_iff_strictMonoOn_norm_xi_of_master :
    RiemannHypothesis ↔
      ∀ t : ℝ, StrictMonoOn (fun σ : ℝ => ‖ξ ((σ : ℂ) + t * I)‖) (Set.Ioi (1 / 2)) :=
  riemannHypothesis_iff_zeroFreeRight_half.trans ((master_tfae (1 / 2)).out 1 4)

theorem riemannHypothesis_iff_inv_zeta_continuation_of_master :
    RiemannHypothesis ↔ ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {s | 1 / 2 < s.re} ∧
      ∀ s : ℂ, 1 < s.re → g s = (riemannZeta s)⁻¹ :=
  riemannHypothesis_iff_zeroFreeRight_half.trans ((master_tfae (1 / 2)).out 1 5)

theorem riemannHypothesis_iff_salem_of_master :
    RiemannHypothesis ↔ ∀ σ : ℝ, 1 / 2 < σ → σ < 1 → Salem.SalemCondition σ := by
  refine riemannHypothesis_iff_zeroFreeRight_half.trans (((master_tfae (1 / 2)).out 1 6).trans ?_)
  exact ⟨fun h σ h1 h2 => h σ h1 (by linarith) h2, fun h σ h1 _ h2 => h σ h1 h2⟩

theorem riemannHypothesis_iff_mertens_bound_of_master :
    RiemannHypothesis ↔ ∀ ε > 0, (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 2 + ε) :=
  riemannHypothesis_iff_zeroFreeRight_half.trans ((master_tfae (1 / 2)).out 1 7)

/-- Each derived statement is literally the library's b = 1/2 criterion. -/
example : type_of% @riemannHypothesis_iff_re_logDeriv_xi_pos_of_master =
    type_of% @LeanClassics.Lagarias.riemannHypothesis_iff_re_logDeriv_xi_pos := rfl
example : type_of% @riemannHypothesis_iff_strictMonoOn_norm_xi_of_master =
    type_of% @LeanClassics.Lagarias.riemannHypothesis_iff_strictMonoOn_norm_xi := rfl
example : type_of% @riemannHypothesis_iff_inv_zeta_continuation_of_master =
    type_of% @LeanClassics.ZetaContinuation.riemannHypothesis_iff_inv_zeta_continuation := rfl
example : type_of% @riemannHypothesis_iff_salem_of_master =
    type_of% @LeanClassics.SalemConverse.riemannHypothesis_iff_salem := rfl
example : type_of% @riemannHypothesis_iff_mertens_bound_of_master =
    type_of% @LeanClassics.MertensRH.riemannHypothesis_iff_mertens_bound := rfl

end LeanClassics.Unify
