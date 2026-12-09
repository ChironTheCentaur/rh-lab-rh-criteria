/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/Landau.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
Landau (1899): the prime number theorem implies M(x) = ∑_{n ≤ x} μ(n) = o(x).

Proof. With H(N) = ∑_{n ≤ N} μ(n) log n, the identity μ·log = −μ ∗ Λ (from Mathlib's
`sum_moebius_mul_log_eq` and ζ ∗ μ = 1) and `sum_Ioc_mul_eq_sum_sum` give
H(N) = −∑_{d ≤ N} μ(d) ψ(N/d). Write ψ(y) = y + R(y). Since ∑_{d ≤ N} μ(d)⌊N/d⌋ = 1,
|∑_{d ≤ N} μ(d) N/d| ≤ N + 1. By ψ ~ x (`PNT.psi_isEquivalent`), |R(y)| ≤ εy + C_ε for y ≥ 0, so
|H(N)| ≤ N + 1 + εN(1 + log N) + C_ε N. Finally |M(N) log N − H(N)| ≤ ∑ log(N/n) = N log N − log N! ≤ N
(Stirling's lower bound), so |M(N)| ≤ εN + O_ε(N/log N).
-/
import LeanClassics.PNT

open Real Filter Asymptotics Finset

noncomputable section

namespace LeanClassics.Landau

local notation "μ" => ArithmeticFunction.moebius
local notation "Λ" => ArithmeticFunction.vonMangoldt

/-- `μ(n) log n = −(μ ∗ Λ)(n)`. -/
lemma pmul_moebius_log :
    (μ : ArithmeticFunction ℝ).pmul ArithmeticFunction.log = -((μ : ArithmeticFunction ℝ) * Λ) := by
  have h1 : (μ : ArithmeticFunction ℝ).pmul ArithmeticFunction.log * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
      = -Λ := by
    ext n
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.neg_apply,
      ← ArithmeticFunction.sum_moebius_mul_log_eq]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [ArithmeticFunction.pmul_apply, ArithmeticFunction.intCoe_apply]
  calc (μ : ArithmeticFunction ℝ).pmul ArithmeticFunction.log
      = (μ : ArithmeticFunction ℝ).pmul ArithmeticFunction.log
          * ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * (μ : ArithmeticFunction ℝ)) := by
        rw [ArithmeticFunction.coe_zeta_mul_coe_moebius, mul_one]
    _ = -Λ * (μ : ArithmeticFunction ℝ) := by rw [← mul_assoc, h1]
    _ = -((μ : ArithmeticFunction ℝ) * Λ) := by ring

/-- `H(N) = −∑_{d ≤ N} μ(d) ψ(N/d)`. -/
lemma H_eq (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (μ n : ℝ) * Real.log n
      = -∑ d ∈ Ioc 0 N, (μ d : ℝ) * Chebyshev.psi ((N : ℝ) / d) := by
  have h := ArithmeticFunction.sum_Ioc_mul_eq_sum_sum (μ : ArithmeticFunction ℝ) Λ N
  have hl : ∑ n ∈ Ioc 0 N, ((μ : ArithmeticFunction ℝ) * Λ) n
      = -∑ n ∈ Ioc 0 N, (μ n : ℝ) * Real.log n := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    have := congrArg (fun F : ArithmeticFunction ℝ => F n) pmul_moebius_log
    simp only [ArithmeticFunction.pmul_apply, ArithmeticFunction.log_apply,
      ArithmeticFunction.neg_apply, ArithmeticFunction.intCoe_apply] at this
    linarith
  rw [hl] at h
  rw [show (∑ n ∈ Ioc 0 N, (μ n : ℝ) * Real.log n) = -(-∑ n ∈ Ioc 0 N, (μ n : ℝ) * Real.log n) by ring, h]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [ArithmeticFunction.intCoe_apply, Chebyshev.psi, Nat.floor_div_eq_div]

lemma sum_Ioc_eq_range (g : ℕ → ℝ) (N : ℕ) : ∑ n ∈ Ioc 0 N, g n = ∑ i ∈ range N, g (i + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_Ioc_succ_top (Nat.zero_le N), ih, Finset.sum_range_succ]

lemma sum_inv_le (N : ℕ) : ∑ n ∈ Ioc 0 N, (1 / n : ℝ) ≤ 1 + Real.log N := by
  have h := harmonic_le_one_add_log N
  rw [sum_Ioc_eq_range]
  have e : (harmonic N : ℝ) = ∑ i ∈ range N, (1 / ((i + 1 : ℕ) : ℝ)) := by
    simp [harmonic]
  rw [e] at h
  simpa using h

lemma sum_log_le (N : ℕ) : ∑ n ∈ Ioc 0 N, (Real.log N - Real.log n) ≤ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hfac : ∑ n ∈ Ioc 0 N, Real.log n = Real.log (N.factorial) := by
    rw [sum_Ioc_eq_range, Nat.factorial_eq_prod_range_add_one, Nat.cast_prod,
      Real.log_prod (fun i _ => by positivity)]
  have hS := Stirling.le_log_factorial_stirling hN.ne'
  have hl : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have h2 : 0 < Real.log (2 * π) := Real.log_pos (by linarith [Real.pi_gt_three])
  rw [Finset.sum_sub_distrib, hfac, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.sub_zero]
  linarith

lemma sum_moebius_floor {N : ℕ} (hN : 1 ≤ N) :
    ∑ d ∈ Ioc 0 N, (μ d : ℝ) * ((N / d : ℕ) : ℝ) = 1 := by
  have h := ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum (μ : ArithmeticFunction ℝ) N
  rw [ArithmeticFunction.coe_moebius_mul_coe_zeta] at h
  simp only [ArithmeticFunction.one_apply, ArithmeticFunction.intCoe_apply] at h
  rw [← h, Finset.sum_ite_eq']
  simp [hN]

lemma abs_moebius_le (n : ℕ) : |(μ n : ℝ)| ≤ 1 := by
  have := ArithmeticFunction.abs_moebius_le_one (n := n)
  rw [← Int.cast_abs]; exact_mod_cast this

/-- `|ψ(y) − y| ≤ εy + C_ε` for `y ≥ 0`. -/
lemma R_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C, 0 ≤ C ∧ ∀ y : ℝ, 0 ≤ y → |Chebyshev.psi y - y| ≤ ε * y + C := by
  have h := PNT.psi_isEquivalent.def hε
  obtain ⟨Y, hY⟩ := eventually_atTop.mp h
  set Y' := max Y 0 with hY'
  have hY0 : 0 ≤ Y' := le_max_right _ _
  refine ⟨Chebyshev.psi Y' + Y', by linarith [Chebyshev.psi_nonneg Y'], fun y hy => ?_⟩
  have hp := Chebyshev.psi_nonneg Y'
  rcases le_or_gt Y y with h | h
  · have := hY y h
    simp only [Pi.sub_apply, id, Real.norm_eq_abs, abs_of_nonneg hy] at this
    linarith
  · have hyY : y ≤ Y' := (le_of_lt h).trans (le_max_left _ _)
    have h1 := Chebyshev.psi_mono hyY
    have h2 := Chebyshev.psi_nonneg y
    have : |Chebyshev.psi y - y| ≤ Chebyshev.psi Y' + Y' := by
      rw [abs_le]; constructor <;> linarith
    nlinarith

lemma H_bound {ε C : ℝ} (hε : 0 < ε)
    (hC : ∀ y : ℝ, 0 ≤ y → |Chebyshev.psi y - y| ≤ ε * y + C) {N : ℕ} (hN : 1 ≤ N) :
    |∑ n ∈ Ioc 0 N, (μ n : ℝ) * Real.log n| ≤ N + 1 + ε * N * (1 + Real.log N) + C * N := by
  rw [H_eq, abs_neg]
  have hsplit : ∑ d ∈ Ioc 0 N, (μ d : ℝ) * Chebyshev.psi ((N : ℝ) / d)
      = 1 + ∑ d ∈ Ioc 0 N, (μ d : ℝ) * ((N : ℝ) / d - ((N / d : ℕ) : ℝ))
        + ∑ d ∈ Ioc 0 N, (μ d : ℝ) * (Chebyshev.psi ((N : ℝ) / d) - (N : ℝ) / d) := by
    rw [← sum_moebius_floor hN, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  rw [hsplit]
  have hA : |∑ d ∈ Ioc 0 N, (μ d : ℝ) * ((N : ℝ) / d - ((N / d : ℕ) : ℝ))| ≤ N := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∑ d ∈ Ioc 0 N, |(μ d : ℝ) * ((N : ℝ) / d - ((N / d : ℕ) : ℝ))| ≤ ∑ d ∈ Ioc 0 N, (1 : ℝ) := by
      refine Finset.sum_le_sum fun d _ => ?_
      rw [abs_mul]
      have hf : ((N / d : ℕ) : ℝ) = (⌊(N : ℝ) / d⌋₊ : ℝ) := by rw [Nat.floor_div_eq_div]
      have h0 : 0 ≤ (N : ℝ) / d := by positivity
      have h1 := Nat.floor_le h0
      have h2 := Nat.lt_floor_add_one ((N : ℝ) / d)
      have hfr : |(N : ℝ) / d - ((N / d : ℕ) : ℝ)| ≤ 1 := by
        rw [hf, abs_le]; constructor <;> linarith
      calc |(μ d : ℝ)| * |(N : ℝ) / d - ((N / d : ℕ) : ℝ)| ≤ 1 * 1 :=
            mul_le_mul (abs_moebius_le d) hfr (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    simpa using this
  have hB : |∑ d ∈ Ioc 0 N, (μ d : ℝ) * (Chebyshev.psi ((N : ℝ) / d) - (N : ℝ) / d)|
      ≤ ε * N * (1 + Real.log N) + C * N := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∑ d ∈ Ioc 0 N, |(μ d : ℝ) * (Chebyshev.psi ((N : ℝ) / d) - (N : ℝ) / d)|
        ≤ ∑ d ∈ Ioc 0 N, (ε * N * (1 / d : ℝ) + C) := by
      refine Finset.sum_le_sum fun d _ => ?_
      rw [abs_mul]
      have h0 : 0 ≤ (N : ℝ) / d := by positivity
      calc |(μ d : ℝ)| * |Chebyshev.psi ((N : ℝ) / d) - (N : ℝ) / d|
          ≤ 1 * (ε * ((N : ℝ) / d) + C) :=
            mul_le_mul (abs_moebius_le d) (hC _ h0) (abs_nonneg _) zero_le_one
        _ = ε * N * (1 / d : ℝ) + C := by ring
    refine h1.trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ioc, Nat.sub_zero,
      nsmul_eq_mul]
    have := sum_inv_le N
    have hεN : 0 ≤ ε * N := by positivity
    nlinarith
  calc |1 + ∑ d ∈ Ioc 0 N, (μ d : ℝ) * ((N : ℝ) / d - ((N / d : ℕ) : ℝ))
        + ∑ d ∈ Ioc 0 N, (μ d : ℝ) * (Chebyshev.psi ((N : ℝ) / d) - (N : ℝ) / d)|
      ≤ |(1 : ℝ)| + |∑ d ∈ Ioc 0 N, (μ d : ℝ) * ((N : ℝ) / d - ((N / d : ℕ) : ℝ))|
        + |∑ d ∈ Ioc 0 N, (μ d : ℝ) * (Chebyshev.psi ((N : ℝ) / d) - (N : ℝ) / d)| :=
        PiCriterion.abs_add3_le _ _ _
    _ ≤ N + 1 + ε * N * (1 + Real.log N) + C * N := by rw [abs_one]; linarith

/-- **Landau (1899)**: `M(N) = ∑_{n ≤ N} μ(n) = o(N)`. -/
theorem mertens_isLittleO :
    (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ)) =o[atTop] fun N => (N : ℝ) := by
  refine isLittleO_iff.mpr fun c hc => ?_
  obtain ⟨C, hC0, hC⟩ := R_bound (half_pos hc)
  set K := 3 + c / 2 + C with hK
  have hK0 : 0 < K := by positivity
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop (2 * K / c), eventually_ge_atTop 1] with N hlN hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hl0 : 0 < Real.log N := lt_of_lt_of_le (by positivity) hlN
  have hIcc : Finset.Icc 1 N = Ioc 0 N := by ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hIcc, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ N)]
  set Msum := ∑ n ∈ Ioc 0 N, (μ n : ℝ) with hM
  have hH := H_bound (half_pos hc) hC hN
  have hdiff : |Msum * Real.log N - ∑ n ∈ Ioc 0 N, (μ n : ℝ) * Real.log n| ≤ N := by
    rw [hM, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun n hn => ?_).trans (sum_log_le N))
    rw [show (μ n : ℝ) * Real.log N - (μ n : ℝ) * Real.log n = (μ n : ℝ) * (Real.log N - Real.log n) by ring,
      abs_mul]
    have hn := Finset.mem_Ioc.mp hn
    have hle : Real.log n ≤ Real.log N :=
      Real.log_le_log (by exact_mod_cast hn.1) (by exact_mod_cast hn.2)
    calc |(μ n : ℝ)| * |Real.log N - Real.log n| ≤ 1 * |Real.log N - Real.log n| :=
          mul_le_mul_of_nonneg_right (abs_moebius_le n) (abs_nonneg _)
      _ = Real.log N - Real.log n := by rw [one_mul, abs_of_nonneg (by linarith)]
  -- |M| log N ≤ (c/2) N log N + K N
  have hML : |Msum| * Real.log N ≤ c / 2 * N * Real.log N + K * N := by
    have h1 : |Msum * Real.log N| ≤ |∑ n ∈ Ioc 0 N, (μ n : ℝ) * Real.log n| + N := by
      have := abs_sub_abs_le_abs_sub (Msum * Real.log N) (∑ n ∈ Ioc 0 N, (μ n : ℝ) * Real.log n)
      linarith
    rw [abs_mul, abs_of_pos hl0] at h1
    have : (N : ℝ) + 1 ≤ 2 * N := by linarith
    rw [hK]; nlinarith
  have hKN : K * N ≤ c / 2 * N * Real.log N := by
    have hK' : K ≤ c / 2 * Real.log N := by
      calc K = c / 2 * (2 * K / c) := by field_simp
        _ ≤ c / 2 * Real.log N := mul_le_mul_of_nonneg_left hlN (by positivity)
    have := mul_le_mul_of_nonneg_right hK' (by positivity : (0 : ℝ) ≤ N)
    linarith
  have hfin : |Msum| * Real.log N ≤ c * N * Real.log N := by linarith
  have := le_of_mul_le_mul_right (by linarith : |Msum| * Real.log N ≤ (c * N) * Real.log N) hl0
  exact this

end LeanClassics.Landau
