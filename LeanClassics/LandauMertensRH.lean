/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/LandauMertensRH.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
Glue: Landau's Mertens bound under RH alone (Titchmarsh (14.26.1)),

  RH ⇒ M(x) = ∑_{n ≤ x} μ(n) = O(√x exp(A log x / log log x)) for some A,

from `LandauMertens.mertens_landau_of_riemannHypothesis` (which also assumes `LowLineZeroFree`) and
`ZetaLowLine.zeta_ne_zero_line` (which proves `LowLineZeroFree` unconditionally).
-/
import LeanClassics.LandauMertens
import LeanClassics.ZetaLowLine

open scoped ArithmeticFunction.Moebius

namespace LeanClassics.LandauMertensRH

/-- `ζ(1/2 + it) ≠ 0` for `|t| ≤ 2`, unconditionally. -/
theorem lowLineZeroFree : LandauMertens.LowLineZeroFree :=
  fun _ ht => ZetaLowLine.zeta_ne_zero_line ht

/-- **Landau's Mertens bound under RH.** If the Riemann hypothesis holds, then
`M(n) = ∑_{k ≤ n} μ(k) = O(√n exp(A log n / log log n))` for some constant `A`. -/
theorem mertens_landau_of_riemannHypothesis (hRH : RiemannHypothesis) :
    ∃ A : ℝ, (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)) =O[Filter.atTop]
      fun n : ℕ => Real.sqrt n * Real.exp (A * (Real.log n / Real.log (Real.log n))) :=
  LandauMertens.mertens_landau_of_riemannHypothesis hRH lowLineZeroFree

end LeanClassics.LandauMertensRH
