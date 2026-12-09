/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/UnifyArith.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
Two more arithmetic criteria on every line Re s = b, for every real b, added to the master statement of
`LeanClassics.Unify`:

* `zeroFreeRight_iff_liouville_bound`: ζ has no zero with Re s > b iff L(N) = ∑_{n ≤ N} λ(n) = O(N^{b+ε})
  for every ε > 0. For b ≥ 1/2 both directions go through Littlewood on the line b
  (`Unify.zeroFreeRight_iff_mertens_bound`) and `LiouvilleRH`'s convolution transfer (θ = b + ε > 1/2);
  for b < 1/2 the left side fails (zeros on the line) and so does the right (`LiouvilleOmega.liouville_not_isBigO`).
* `zeroFreeRight_iff_det_redheffer_bound`: the same with det R_n (Redheffer's matrix), since det R_n = M(n).
* `master_tfae_arith`: the seven conditions of `Unify.master_tfae` plus these two, for every real b.

At b = 1/2 these are `LiouvilleRH.riemannHypothesis_iff_liouville_bound` and
`RedhefferRH.riemannHypothesis_iff_det_redheffer_bound`, re-derived below and checked `rfl`-identical.
-/
import LeanClassics.Unify
import LeanClassics.LiouvilleRH
import LeanClassics.LiouvilleOmega
import LeanClassics.RedhefferRH

open Complex Filter Asymptotics ArithmeticFunction
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace LeanClassics.UnifyArith

open LeanClassics.SBMGen LeanClassics.Abscissa LeanClassics.Unify
open LeanClassics.Lagarias (ξ)

lemma mertens_real_iff {θ : ℝ} :
    (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ θ) ↔
      (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ((μ k : ℤ) : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ θ) := by
  rw [← isBigO_norm_left]
  simp_rw [LiouvilleRH.norm_mertens]
  rw [isBigO_norm_left]

/-- **Liouville's criterion for every real b.** ζ has no zero with Re s > b iff
L(N) = ∑_{n ≤ N} λ(n) = O(N^{b+ε}) for every ε > 0. -/
theorem zeroFreeRight_iff_liouville_bound (b : ℝ) :
    ZeroFreeRight b ↔ ∀ ε : ℝ, 0 < ε →
      (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (liouville n : ℝ)) =O[atTop]
        fun N : ℕ => (N : ℝ) ^ (b + ε) := by
  rcases lt_or_ge b (1 / 2) with hb | hb
  · refine ⟨fun h => absurd h (not_zeroFreeRight_of_lt_half hb), fun h => ?_⟩
    exact absurd (h ((1 / 2 - b) / 2) (by linarith))
      (LiouvilleOmega.liouville_not_isBigO (by linarith))
  rw [zeroFreeRight_iff_mertens_bound]
  constructor
  · intro h ε hε
    have hM := mertens_real_iff.mp (h ε hε)
    rw [LiouvilleRH.liouville_eq]
    exact LiouvilleRH.isBigO_mul LiouvilleRH.q_support (by linarith) hM
  · intro h ε hε
    rw [mertens_real_iff, LiouvilleRH.moebius_eq]
    exact LiouvilleRH.isBigO_mul LiouvilleRH.nu_support (by linarith) (h ε hε)

/-- **Redheffer's criterion for every real b.** ζ has no zero with Re s > b iff det R_n = O(n^{b+ε}) for
every ε > 0. -/
theorem zeroFreeRight_iff_det_redheffer_bound (b : ℝ) :
    ZeroFreeRight b ↔ ∀ ε > 0, (fun n : ℕ => ((Redheffer.redheffer n).det : ℂ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (b + ε) := by
  have hev : (fun n : ℕ => ((Redheffer.redheffer n).det : ℂ)) =ᶠ[atTop]
      fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Redheffer.det_redheffer]
    push_cast
    rfl
  rw [zeroFreeRight_iff_mertens_bound]
  exact forall₂_congr fun ε _ => isBigO_congr hev (Eventually.of_forall fun _ => rfl) |>.symm

/-- **The master statement with the arithmetic criteria.** For every real b, nine conditions are
equivalent: those of `Unify.master_tfae` and the Liouville and Redheffer bounds. -/
theorem master_tfae_arith (b : ℝ) : List.TFAE
    [ZeroFreeRight b,
     zeroAbscissa ≤ b,
     ∀ s : ℂ, b < s.re → ξ s ≠ 0 → 0 < (logDeriv ξ s).re,
     ∀ t : ℝ, StrictMonoOn (fun σ : ℝ => ‖ξ ((σ : ℂ) + t * I)‖) (Set.Ioi b),
     ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {s | b < s.re} ∧ ∀ s : ℂ, 1 < s.re → g s = (riemannZeta s)⁻¹,
     ∀ σ : ℝ, b < σ → 0 < σ → σ < 1 → Salem.SalemCondition σ,
     ∀ ε > 0, (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)) =O[atTop]
       fun n : ℕ => (n : ℝ) ^ (b + ε),
     ∀ ε : ℝ, 0 < ε → (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (liouville n : ℝ)) =O[atTop]
       fun N : ℕ => (N : ℝ) ^ (b + ε),
     ∀ ε > 0, (fun n : ℕ => ((Redheffer.redheffer n).det : ℂ)) =O[atTop]
       fun n : ℕ => (n : ℝ) ^ (b + ε)] := by
  have h := master_tfae b
  tfae_have 1 ↔ 2 := h.out 1 2
  tfae_have 1 ↔ 3 := h.out 1 3
  tfae_have 1 ↔ 4 := h.out 1 4
  tfae_have 1 ↔ 5 := h.out 1 5
  tfae_have 1 ↔ 6 := h.out 1 6
  tfae_have 1 ↔ 7 := h.out 1 7
  tfae_have 1 ↔ 8 := zeroFreeRight_iff_liouville_bound b
  tfae_have 1 ↔ 9 := zeroFreeRight_iff_det_redheffer_bound b
  tfae_finish

theorem riemannHypothesis_iff_liouville_bound_of_master :
    RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε →
      (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (liouville n : ℝ)) =O[atTop]
        fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 2 + ε) :=
  riemannHypothesis_iff_zeroFreeRight_half.trans ((master_tfae_arith (1 / 2)).out 1 8)

theorem riemannHypothesis_iff_det_redheffer_bound_of_master :
    RiemannHypothesis ↔ ∀ ε > 0, (fun n : ℕ => ((Redheffer.redheffer n).det : ℂ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 2 + ε) :=
  riemannHypothesis_iff_zeroFreeRight_half.trans ((master_tfae_arith (1 / 2)).out 1 9)

/-- Each derived statement is literally the library's b = 1/2 criterion. -/
example : type_of% @riemannHypothesis_iff_liouville_bound_of_master =
    type_of% @LeanClassics.LiouvilleRH.riemannHypothesis_iff_liouville_bound := rfl
example : type_of% @riemannHypothesis_iff_det_redheffer_bound_of_master =
    type_of% @LeanClassics.RedhefferRH.riemannHypothesis_iff_det_redheffer_bound := rfl

end LeanClassics.UnifyArith
