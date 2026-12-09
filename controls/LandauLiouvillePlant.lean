import LeanClassics.LandauLiouville
-- Control for LandauLiouville: every example before "Positive controls" MUST fail
-- (lines pinned in controls/plant_landau_liouville.sh); the positive controls after it MUST NOT.
open Filter LeanClassics.LandauLiouville
open scoped ArithmeticFunction.Moebius
open ArithmeticFunction (liouville)

-- 1. Liouville's rate with no RH
example : ∃ A : ℝ, (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (liouville k : ℝ)) =O[atTop]
    fun n : ℕ => Real.sqrt n * Real.exp (A * (Real.log n / Real.log (Real.log n))) :=
  LeanClassics.LandauLiouville.liouville_landau_of_riemannHypothesis
-- 2. log log squared in the denominator
example (hRH : RiemannHypothesis) : ∃ A : ℝ, (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (liouville k : ℝ)) =O[atTop]
    fun n : ℕ => Real.sqrt n * Real.exp (A * (Real.log n / Real.log (Real.log n) ^ 2)) :=
  LeanClassics.LandauLiouville.liouville_landau_of_riemannHypothesis hRH
-- 3. n^{1/4} in place of √n
example (hRH : RiemannHypothesis) : ∃ A : ℝ, (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (liouville k : ℝ)) =O[atTop]
    fun n : ℕ => (n : ℝ) ^ (1 / 4 : ℝ) * Real.exp (A * (Real.log n / Real.log (Real.log n))) :=
  LeanClassics.LandauLiouville.liouville_landau_of_riemannHypothesis hRH
-- 4. the criterion with "for every A" in place of "for some A"
example : RiemannHypothesis ↔ ∀ A : ℝ, (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (liouville k : ℝ)) =O[atTop]
    fun n : ℕ => Real.sqrt n * Real.exp (A * (Real.log n / Real.log (Real.log n))) :=
  LeanClassics.LandauLiouville.riemannHypothesis_iff_liouville_landau
-- 5. the square-support sum with 1/2 + log N
example (N : ℕ) : ∑ n ∈ Finset.Ioc 0 N, |(LeanClassics.LiouvilleRH.q n : ℝ)| / Real.sqrt n ≤
    1 / 2 + Real.log N := sum_q_le N
-- 6. the log absorption from N ≥ e^16 instead of N ≥ e^{e^16}
example {N : ℝ} (hN : Real.exp 16 ≤ N) : 1 + Real.log N ≤ 2 * Real.exp (g N) := one_add_log_le hN

-- Positive controls: the true statements, retyped, are accepted.
example (hRH : RiemannHypothesis) : ∃ A : ℝ, (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (liouville k : ℝ)) =O[atTop]
    fun n : ℕ => Real.sqrt n * Real.exp (A * (Real.log n / Real.log (Real.log n))) :=
  LeanClassics.LandauLiouville.liouville_landau_of_riemannHypothesis hRH
example : RiemannHypothesis ↔ ∃ A : ℝ, (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (liouville k : ℝ)) =O[atTop]
    fun n : ℕ => Real.sqrt n * Real.exp (A * (Real.log n / Real.log (Real.log n))) :=
  LeanClassics.LandauLiouville.riemannHypothesis_iff_liouville_landau
example : RiemannHypothesis ↔ ∃ A : ℝ, (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)) =O[atTop]
    fun n : ℕ => Real.sqrt n * Real.exp (A * (Real.log n / Real.log (Real.log n))) :=
  LeanClassics.LandauLiouville.riemannHypothesis_iff_mertens_landau
example (N : ℕ) : ∑ n ∈ Finset.Ioc 0 N, |(LeanClassics.LiouvilleRH.q n : ℝ)| / Real.sqrt n ≤
    1 + Real.log N := sum_q_le N
