/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/Amoroso.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
**Amoroso's criterion** (F. Amoroso, MR 98f:11113; statement as given on the American Institute of
Mathematics RH page "Amoroso's criterion", https://aimath.org/WWN/rh/articles/html/21a, read 2026-10-25,
for λ = 1/2). With `F_N = ∏_{n=1}^{N} Φ_n` and the normalised height
`h̃(F) = (1/2π) ∫_{−π}^{π} log⁺ |F(e^{iθ})| dθ`,

  RH  ⇔  for every ε > 0, h̃(F_N) = O(N^{1/2+ε}).

Both directions go through the Mertens function: `|M(N)| ≤ 4 h̃(F_N)` (`AmorosoLower`), and a bound
`|M(n)| ≤ C n^a` with `1/2 < a ≤ 1` gives `h̃(F_N) ≤ B N^a` (`AmorosoUpper`); RH is equivalent to
`M(n) = O(n^{1/2+ε})` for every ε > 0 (`LeanClassics.MertensRH.riemannHypothesis_iff_mertens_bound`).
-/
import LeanClassics.AmorosoLower
import LeanClassics.MertensRH

open Real Finset Filter Asymptotics

noncomputable section

namespace LeanClassics.Amoroso

lemma height_nonneg (P : Polynomial ℂ) : 0 ≤ height P := by
  unfold height
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by linarith [pi_pos])
    fun θ _ => Real.posLog_nonneg)

lemma mertens_complex_eq (n : ℕ) :
    ∑ k ∈ Icc 1 n, (ArithmeticFunction.moebius k : ℂ) = ((M n : ℝ) : ℂ) := by
  simp [M]

/-- A big-O Mertens bound holds for every `n` with a larger constant. -/
lemma global_bound {a : ℝ} (ha : 0 < a)
    (h : (fun n : ℕ => ∑ k ∈ Icc 1 n, (ArithmeticFunction.moebius k : ℂ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |M n| ≤ C * (n : ℝ) ^ a := by
  obtain ⟨c, hc⟩ := h.bound
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hc
  refine ⟨max c 0 + n₀, by positivity, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [M, Finset.Icc_eq_empty_of_lt zero_lt_one, sum_empty, abs_zero]
    exact mul_nonneg (add_nonneg (le_max_right _ _) (Nat.cast_nonneg _))
      (Real.rpow_nonneg (Nat.cast_nonneg 0) _)
  have hna : 1 ≤ (n : ℝ) ^ a := Real.one_le_rpow (by exact_mod_cast hn) ha.le
  by_cases hle : n₀ ≤ n
  · have := hn₀ n hle
    rw [mertens_complex_eq, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ a)] at this
    calc |M n| ≤ c * (n : ℝ) ^ a := this
      _ ≤ (max c 0 + n₀) * (n : ℝ) ^ a := by
          gcongr
          linarith [le_max_left c 0, (Nat.cast_nonneg n₀ : (0 : ℝ) ≤ n₀)]
  · push Not at hle
    calc |M n| ≤ n := abs_M_le n
      _ ≤ n₀ := by exact_mod_cast hle.le
      _ ≤ (max c 0 + n₀) * 1 := by linarith [le_max_right c 0]
      _ ≤ (max c 0 + n₀) * (n : ℝ) ^ a := by gcongr

/-- **Amoroso's criterion.** RH holds iff `h̃(F_N) = O(N^{1/2+ε})` for every `ε > 0`, where
`F_N = ∏_{n=1}^{N} Φ_n` and `h̃(P) = (1/2π) ∫_{−π}^{π} log⁺ ‖P(e^{iθ})‖ dθ`. -/
theorem riemannHypothesis_iff_amoroso :
    RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε →
      (fun N : ℕ => height (F N)) =O[atTop] fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  rw [LeanClassics.MertensRH.riemannHypothesis_iff_mertens_bound]
  constructor
  · intro hM ε hε
    set ε' := min ε (1 / 2) with hε'
    have hε'0 : 0 < ε' := lt_min hε (by norm_num)
    have hε'1 : ε' ≤ 1 / 2 := min_le_right _ _
    have hε'2 : ε' ≤ ε := min_le_left _ _
    obtain ⟨C, hC, hCb⟩ := global_bound (by linarith) (hM ε' hε'0)
    obtain ⟨B, hB⟩ := height_F_le hC (by linarith) (by linarith) hCb
    refine IsBigO.of_bound |B| ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (height_nonneg _), abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)]
    calc height (F N) ≤ B * (N : ℝ) ^ ((1 : ℝ) / 2 + ε') := hB N hN
      _ ≤ |B| * (N : ℝ) ^ ((1 : ℝ) / 2 + ε') := by gcongr; exact le_abs_self B
      _ ≤ |B| * (N : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
          gcongr
  · intro h ε hε
    refine IsBigO.trans ?_ (h ε hε)
    refine IsBigO.of_bound 4 (Eventually.of_forall fun n => ?_)
    rw [mertens_complex_eq, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (height_nonneg _)]
    exact abs_M_le_four_mul_height n

end LeanClassics.Amoroso
