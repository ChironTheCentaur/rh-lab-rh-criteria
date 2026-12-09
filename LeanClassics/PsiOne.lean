/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/PsiOne.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import LeanClassics.VonKoch
import LeanClassics.ZetaContinuation
import LeanClassics.VonMangoldtDivN

/-!
# RH ⇔ ψ₁(x) = x²/2 + O(x^{3/2+ε})

`riemannHypothesis_iff_psi1_bound`: RH holds iff `ψ₁(x) − x²/2 = O(x^{3/2+ε})` for every `ε > 0`,
where `ψ₁(x) = ∑_{n ≤ x} Λ(n)(x − n)`, the integrated form of the ψ criterion (classically
`ψ₁(x) = ∫₀ˣ ψ(t) dt`; that identity is not proved or used here).

Write `b(n) = Λ(n) − 1` for `n ≥ 1`, `b(0) = 0`, and `F(x) = ∑_{n ≥ 1} b(n) max(x − n, 0)`, so
`F(x) = ψ₁(x) − ∑_{n ≤ x} (x − n)` and `ψ₁(x) − x²/2 − F(x) = −(x − ⌊x⌋)²/2 − ⌊x⌋/2 = O(x)`.
* (⇒) `F(x) = ∑_{n < N} A(n) + A(N)(x − N)` with `N = ⌊x⌋` and `A(n) = ψ(n) − n`, and von Koch's
  `A(n) = O(n^{1/2+ε})` (`VonKoch.psi_bound_of_riemannHypothesis`) gives `F(x) = O(x^{3/2+ε})`.
* (⇐) For `Re s > 1`, `∫_n^∞ (t − n) t^{−s−2} dt = n^{−s}/(s(s + 1))`, so termwise integration
  (the norms are summable because `∑ |b(n)| n^{−σ}` converges) gives
  `s(s + 1) ∫_0^∞ F(t) t^{−s−2} dt = ∑ b(n) n^{−s} = −ζ'/ζ(s) − ζ(s)` (`PsiCriterion.LSeries_a`).
  `F = O(x^{3/2+ε})` makes the left side holomorphic on `Re s > 1/2` (Mathlib's
  `mellin_differentiableAt_of_isBigO_rpow`, `F` being continuous and `0` on `(0, 1)`), and with
  `ζ(s) = 1/(s − 1) + ζ₀(s)` this continues `ζ'/ζ(s) + 1/(s − 1)` to `Re s > 1/2`, which is RH
  (`ZetaContinuation.riemannHypothesis_iff_logDeriv_continuation`).
-/

open Filter Topology Asymptotics MeasureTheory
open scoped ArithmeticFunction.vonMangoldt

noncomputable section

namespace LeanClassics.PsiOne

/-- `ψ₁(x) = ∑_{n ≤ x} Λ(n)(x − n)`. -/
def psi1 (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n * (x - n)

/-- `b(n) = Λ(n) − 1` for `n ≥ 1`, `b(0) = 0`. -/
def b (n : ℕ) : ℝ := if n = 0 then 0 else Λ n - 1

/-- `F(x) = ∑_{n ≥ 1} b(n) max(x − n, 0)`. -/
def F (x : ℝ) : ℝ := ∑' k, b k * max (x - k) 0

/-- `A(n) = ∑_{1 ≤ k ≤ n} b(k)`. -/
def A (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, b k

lemma b_zero : b 0 = 0 := by simp [b]

lemma F_eq_sum (x : ℝ) : F x = ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, b k * (x - k) := by
  rw [F, tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_Icc.1 hk
    have hx : 0 ≤ x := by
      by_contra hx
      rw [Nat.floor_of_nonpos (by linarith)] at hk'
      omega
    have : (k : ℝ) ≤ x := (Nat.le_floor_iff hx).1 hk'.2
    rw [max_eq_left (by linarith)]
  · intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [b_zero]
    · have : ⌊x⌋₊ < k := by
        by_contra h
        exact hk (Finset.mem_Icc.2 ⟨hk0, by omega⟩)
      have := Nat.lt_of_floor_lt this
      rw [max_eq_right (by linarith), mul_zero]

lemma F_eq_range {x : ℝ} {M : ℕ} (hx : x < M) :
    F x = ∑ k ∈ Finset.range M, b k * max (x - k) 0 := by
  rw [F, tsum_eq_sum (s := Finset.range M)]
  intro k hk
  have : (M : ℝ) ≤ k := by exact_mod_cast not_lt.1 (Finset.mem_range.not.1 hk)
  rw [max_eq_right (by linarith), mul_zero]

lemma continuous_F : Continuous F := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  have hM : x₀ < ((⌊x₀⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one x₀
  have hc : Continuous fun x : ℝ => ∑ k ∈ Finset.range (⌊x₀⌋₊ + 1), b k * max (x - k) 0 :=
    continuous_finsetSum _ fun k _ =>
      continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)
  refine hc.continuousAt.congr ?_
  filter_upwards [Iio_mem_nhds hM] with x hx
  exact (F_eq_range hx).symm

lemma F_eq_zero {x : ℝ} (hx : x < 1) : F x = 0 := by
  rw [F_eq_sum]
  have : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.2 hx
  simp [this]

lemma sum_Icc_sub (x : ℝ) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (x - k) = N * x - N * (N + 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast; ring

lemma psi1_sub (x : ℝ) :
    psi1 x - x ^ 2 / 2 - F x = -(x - ⌊x⌋₊) ^ 2 / 2 - (⌊x⌋₊ : ℝ) / 2 := by
  have h : F x = psi1 x - ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (x - k) := by
    rw [F_eq_sum, psi1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have : k ≠ 0 := by have := (Finset.mem_Icc.1 hk).1; omega
    simp only [b, this, if_false]; ring
  rw [h, sum_Icc_sub]; ring

lemma abs_psi1_sub_le {x : ℝ} (hx : 1 ≤ x) : |psi1 x - x ^ 2 / 2 - F x| ≤ x := by
  rw [psi1_sub]
  have h0 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have h1 : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  have h2 : 0 ≤ (⌊x⌋₊ : ℝ) := Nat.cast_nonneg _
  rw [abs_le]; constructor <;> nlinarith

lemma O_x {r : ℝ} (hr : 1 ≤ r) :
    (fun x : ℝ => psi1 x - x ^ 2 / 2 - F x) =O[atTop] fun x : ℝ => x ^ r := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), one_mul]
  exact (abs_psi1_sub_le hx).trans (by simpa using Real.self_le_rpow_of_one_le hx hr)

/-! ### RH ⇒ the bound -/

lemma A_eq (n : ℕ) : A n = Chebyshev.psi n - n := by
  have hI : Finset.Ioc 0 n = Finset.Icc 1 n := by ext k; simp; omega
  have : ∀ k ∈ Finset.Icc 1 n, b k = Λ k - 1 := fun k hk => by
    have : k ≠ 0 := by have := (Finset.mem_Icc.1 hk).1; omega
    simp [b, this]
  rw [A, Finset.sum_congr rfl this, Finset.sum_sub_distrib, Chebyshev.psi, Nat.floor_natCast, hI]
  simp

lemma sum_Icc_eq (y : ℝ) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, b k * (y - k) = ∑ n ∈ Finset.range N, A n + A N * (y - N) := by
  induction N with
  | zero => simp [A]
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ,
      show A (N + 1) = A N + b (N + 1) from Finset.sum_Icc_succ_top (by omega) _]
    push_cast; ring

lemma F_isBigO_of_riemannHypothesis (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    F =O[atTop] fun x : ℝ => x ^ ((3 : ℝ) / 2 + ε) := by
  set θ : ℝ := 1 / 2 + ε with hθ
  have hψ := (VonKoch.psi_bound_of_riemannHypothesis hRH ε hε).comp_tendsto
    tendsto_natCast_atTop_atTop
  have hA : (fun n : ℕ => A n) =O[atTop] fun n : ℕ => (n : ℝ) ^ (-(-θ)) := by
    rw [neg_neg]
    refine hψ.congr' (Eventually.of_forall fun n => ?_) EventuallyEq.rfl
    simp [A_eq]
  obtain ⟨K, hK0, hK⟩ := VonMangoldtDivN.global_bound hA
  simp only [neg_neg] at hK
  refine IsBigO.of_bound (2 * K) ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  set N := ⌊x⌋₊ with hN
  have hN1 : 1 ≤ N := Nat.one_le_floor_iff _ |>.2 hx
  have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxN : x - N < 1 := by have := Nat.lt_floor_add_one x; linarith
  have hθ0 : 0 ≤ θ := by rw [hθ]; linarith
  have hAn : ∀ n ≤ N, |A n| ≤ K * (N : ℝ) ^ θ := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp [A]; positivity
    · refine (hK n hn0).trans (mul_le_mul_of_nonneg_left ?_ hK0)
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hn) hθ0
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), F_eq_sum, sum_Icc_eq]
  have h1 : |∑ n ∈ Finset.range N, A n| ≤ N * (K * (N : ℝ) ^ θ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have := Finset.sum_le_sum fun n (hn : n ∈ Finset.range N) =>
      hAn n (Finset.mem_range.1 hn).le
    simpa using this
  have h2 : |A N * (x - N)| ≤ K * (N : ℝ) ^ θ := by
    rw [abs_mul]
    have := hAn N le_rfl
    have h3 : |x - N| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    nlinarith [abs_nonneg (A N), abs_nonneg (x - N)]
  have hNθ : (N : ℝ) ^ θ ≤ x ^ θ := Real.rpow_le_rpow (Nat.cast_nonneg _) hNx hθ0
  have hx32 : x ^ ((3 : ℝ) / 2 + ε) = x * x ^ θ := by
    rw [show (3 : ℝ) / 2 + ε = 1 + θ by rw [hθ]; ring, Real.rpow_add (by linarith), Real.rpow_one]
  rw [hx32]
  have hpos : 0 ≤ K * (N : ℝ) ^ θ := by positivity
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  calc |∑ n ∈ Finset.range N, A n + A N * (x - N)|
      ≤ N * (K * (N : ℝ) ^ θ) + K * (N : ℝ) ^ θ := (abs_add_le _ _).trans (add_le_add h1 h2)
    _ ≤ 2 * K * (x * x ^ θ) := by
      have := mul_le_mul_of_nonneg_left hNθ hK0
      nlinarith

/-- **Under RH, `ψ₁(x) = x²/2 + O(x^{3/2+ε})` for every `ε > 0`.** -/
theorem psi1_bound_of_riemannHypothesis (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    (fun x : ℝ => psi1 x - x ^ 2 / 2) =O[atTop] fun x : ℝ => x ^ ((3 : ℝ) / 2 + ε) := by
  refine ((O_x (by linarith)).add (F_isBigO_of_riemannHypothesis hRH hε)).congr' ?_
    EventuallyEq.rfl
  exact Eventually.of_forall fun x => by simp

/-! ### The bound ⇒ RH -/

/-- The kernel `∫_0^∞ t^{−s−2} c max(t − k, 0) dt = c k^{−s}/(s(s + 1))`, `Re s > 1`, `k ≥ 1`. -/
lemma kernel (c : ℂ) {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s - 2) * (c * ((max (t - k) 0 : ℝ) : ℂ))) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (-s - 2) * (c * ((max (t - k) 0 : ℝ) : ℂ)) =
        c * (k : ℂ) ^ (-s) / (s * (s + 1)) := by
  have hK : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : (-s - 1).re < -1 := by simp; linarith
  have h2 : (-s - 2).re < -1 := by simp; linarith
  have heq : Set.EqOn (fun t : ℝ => (t : ℂ) ^ (-s - 2) * (c * ((max (t - k) 0 : ℝ) : ℂ)))
      (fun t : ℝ => c * ((t : ℂ) ^ (-s - 1) - (k : ℂ) * (t : ℂ) ^ (-s - 2))) (Set.Ioi (k : ℝ)) := by
    intro t ht
    have ht0 : (t : ℂ) ≠ 0 := by
      have : (0 : ℝ) < t := hK.trans ht
      exact_mod_cast this.ne'
    have hm : max (t - k) 0 = t - k := max_eq_left (by linarith [show (k : ℝ) < t from ht])
    simp only [hm]
    have hc : (t : ℂ) ^ (-s - 1) = (t : ℂ) ^ (-s - 2) * t := by
      rw [show -s - 1 = (-s - 2) + 1 by ring, Complex.cpow_add _ _ ht0, Complex.cpow_one]
    rw [hc]; push_cast; ring
  have hzero : Set.EqOn (fun t : ℝ => (t : ℂ) ^ (-s - 2) * (c * ((max (t - k) 0 : ℝ) : ℂ)))
      (fun _ => 0) (Set.Ioc 0 (k : ℝ)) := by
    intro t ht
    have hm : max (t - k) 0 = 0 := max_eq_right (by linarith [ht.2])
    simp [hm]
  have hI1 := integrableOn_Ioi_cpow_of_lt h1 hK
  have hI2 := integrableOn_Ioi_cpow_of_lt h2 hK
  have hIk : IntegrableOn (fun t : ℝ => c * ((t : ℂ) ^ (-s - 1) - (k : ℂ) * (t : ℂ) ^ (-s - 2)))
      (Set.Ioi (k : ℝ)) := (hI1.sub (hI2.const_mul _)).const_mul _
  constructor
  · rw [← Set.Ioc_union_Ioi_eq_Ioi hK.le]
    exact (integrableOn_zero.congr_fun hzero.symm measurableSet_Ioc).union
      (hIk.congr_fun heq.symm measurableSet_Ioi)
  · rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (Set.Ioi_subset_Ioi hK.le) (fun t ht => hzero ⟨ht.1, not_lt.1 ht.2⟩),
      setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
      integral_sub hI1 (hI2.const_mul _), integral_const_mul,
      integral_Ioi_cpow_of_lt h1 hK, integral_Ioi_cpow_of_lt h2 hK]
    have hs0 : s ≠ 0 := fun h => by simp [h] at hs; linarith
    have hs1 : s + 1 ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
    have e1 : (k : ℂ) ^ (-s - 1 + 1) = (k : ℂ) ^ (-s) := by ring_nf
    have e2 : (k : ℂ) ^ (-s - 2 + 1) = (k : ℂ) ^ (-s) * (k : ℂ)⁻¹ := by
      rw [show -s - 2 + 1 = -s + (-1) by ring, Complex.cpow_add _ _ hk0, Complex.cpow_neg_one]
    simp only [Complex.ofReal_natCast]
    rw [e1, e2, show -s - 1 + 1 = -s by ring, show -s - 2 + 1 = -(s + 1) by ring]
    field_simp
    ring

lemma b_norm_summable {s : ℂ} (hs : 1 < s.re) :
    Summable fun k : ℕ => |b k| * (k : ℝ) ^ (-s.re) := by
  have hS : LSeriesSummable Psi.a s :=
    (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).sub (LSeriesSummable_one_iff.mpr hs)
  refine hS.norm.congr fun k => ?_
  rw [LSeries.norm_term_eq]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [b_zero]
  · have hk0 : k ≠ 0 := hk.ne'
    simp only [hk0, if_false, b, Psi.a]
    rw [Real.rpow_neg (Nat.cast_nonneg k), div_eq_mul_inv]
    congr 1
    rw [show (Λ k : ℂ) - 1 = ((Λ k - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs]

/-- The `k`-th integrand `t^{−s−2} b(k) max(t − k, 0)`. -/
def Φ (s : ℂ) (k : ℕ) (t : ℝ) : ℂ := (t : ℂ) ^ (-s - 2) * (((b k * max (t - k) 0 : ℝ)) : ℂ)

lemma Φ_eq (s : ℂ) (k : ℕ) (t : ℝ) :
    Φ s k t = (t : ℂ) ^ (-s - 2) * ((b k : ℂ) * ((max (t - k) 0 : ℝ) : ℂ)) := by
  simp [Φ]

lemma integrable_Φ {s : ℂ} (hs : 1 < s.re) (k : ℕ) : IntegrableOn (Φ s k) (Set.Ioi 0) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [show Φ s 0 = fun _ => 0 from funext fun t => by simp [Φ, b_zero]]
    exact integrableOn_zero
  · rw [show Φ s k = _ from funext (Φ_eq s k)]
    exact (kernel (b k) hk hs).1

lemma integral_Φ {s : ℂ} (hs : 1 < s.re) (k : ℕ) :
    ∫ t in Set.Ioi (0 : ℝ), Φ s k t = LSeries.term (fun n => (b n : ℂ)) s k / (s * (s + 1)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Φ, b_zero]
  · rw [funext (Φ_eq s k), (kernel (b k) hk hs).2, LSeries.term_of_ne_zero hk.ne',
      Complex.cpow_neg, div_eq_mul_inv (b k : ℂ)]

lemma integral_norm_Φ {s : ℂ} (hs : 1 < s.re) (k : ℕ) :
    ∫ t in Set.Ioi (0 : ℝ), ‖Φ s k t‖ = |b k| * (k : ℝ) ^ (-s.re) / (s.re * (s.re + 1)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Φ, b_zero]
  have hσ : 1 < ((s.re : ℝ) : ℂ).re := by simpa using hs
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ), ((‖Φ s k t‖ : ℝ) : ℂ) =
      (t : ℂ) ^ (-((s.re : ℝ) : ℂ) - 2) * (((|b k| : ℝ) : ℂ) * ((max (t - k) 0 : ℝ) : ℂ)) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    rw [Φ, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (le_max_right (t - k) 0)]
    push_cast
    rw [Complex.ofReal_cpow ht0.le]
    simp
  have h := (kernel ((|b k| : ℝ) : ℂ) hk hσ).2
  rw [← setIntegral_congr_fun measurableSet_Ioi hpt, integral_complex_ofReal] at h
  have hk' : ((k : ℂ) ^ (-((s.re : ℝ) : ℂ))) = (((k : ℝ) ^ (-s.re) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (Nat.cast_nonneg k)]; push_cast; rfl
  rw [hk'] at h
  exact_mod_cast h

lemma summable_integral_norm_Φ {s : ℂ} (hs : 1 < s.re) :
    Summable fun k => ∫ t in Set.Ioi (0 : ℝ), ‖Φ s k t‖ := by
  simp_rw [integral_norm_Φ hs]
  exact (b_norm_summable hs).div_const _

/-- `G(s) = s(s + 1) ∫_0^∞ F(t) t^{−s−2} dt`. -/
def G (s : ℂ) : ℂ := s * (s + 1) * mellin (fun t : ℝ => (F t : ℂ)) (-s - 1)

lemma G_eq {s : ℂ} (hs : 1 < s.re) : G s = LSeries (fun n => (b n : ℂ)) s := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs; linarith
  have hs1 : s + 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hm : mellin (fun t : ℝ => (F t : ℂ)) (-s - 1) = ∫ t in Set.Ioi (0 : ℝ), ∑' k, Φ s k t := by
    rw [mellin]
    congr 1; funext t
    rw [F, Complex.ofReal_tsum, smul_eq_mul, ← tsum_mul_left, show -s - 1 - 1 = -s - 2 by ring]
    rfl
  rw [G, hm, ← integral_tsum_of_summable_integral_norm (integrable_Φ hs)
    (summable_integral_norm_Φ hs)]
  simp_rw [integral_Φ hs]
  rw [tsum_div_const, LSeries]
  field_simp

/-- `g(s) = −G(s) − ζ₀(s)`, the candidate continuation of `ζ'/ζ(s) + 1/(s − 1)`. -/
def g (s : ℂ) : ℂ := -G s - riemannZeta₀ s

lemma g_eq {s : ℂ} (hs : 1 < s.re) :
    g s = deriv riemannZeta s / riemannZeta s + (s - 1)⁻¹ := by
  have hs1 : s ≠ 1 := fun h => by simp [h] at hs
  have hL : LSeries (fun n => (b n : ℂ)) s = LSeries Psi.a s :=
    LSeries_congr (fun {n} hn => by simp [b, hn, Psi.a]) s
  rw [g, G_eq hs, hL, Psi.LSeries_a hs, riemannZeta_eq_inv_sub_add hs1]
  ring

lemma F_bot (c : ℝ) : (fun t : ℝ => (F t : ℂ)) =O[𝓝[>] 0] fun t : ℝ => t ^ (-c) := by
  refine IsBigO.of_bound 0 ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  simp [F_eq_zero ht.2]

lemma g_differentiableAt
    (h : ∀ ε : ℝ, 0 < ε → F =O[atTop] fun x : ℝ => x ^ ((3 : ℝ) / 2 + ε))
    {s : ℂ} (hs : 1 / 2 < s.re) : DifferentiableAt ℂ g s := by
  set ε := (s.re - 1 / 2) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hloc : LocallyIntegrableOn (fun t : ℝ => (F t : ℂ)) (Set.Ioi 0) :=
    (Complex.continuous_ofReal.comp continuous_F).locallyIntegrable.locallyIntegrableOn _
  have htop : (fun t : ℝ => (F t : ℂ)) =O[atTop] fun t : ℝ => t ^ (-(-((3 : ℝ) / 2 + ε))) := by
    rw [neg_neg]
    refine (IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)).trans (h ε hε0)
    simp
  have hm : DifferentiableAt ℂ (mellin fun t : ℝ => (F t : ℂ)) (-s - 1) :=
    mellin_differentiableAt_of_isBigO_rpow hloc htop (by simp; rw [hε]; linarith)
      (F_bot ((-s - 1).re - 1)) (by linarith)
  have hG : DifferentiableAt ℂ G s := by
    have hc : DifferentiableAt ℂ (fun z : ℂ => -z - 1) s :=
      (differentiableAt_id.neg).sub_const 1
    have hmc := DifferentiableAt.comp (f := fun z : ℂ => -z - 1)
      (g := mellin fun t : ℝ => (F t : ℂ)) s hm hc
    exact ((differentiableAt_id.mul (differentiableAt_id.add_const 1))).mul hmc
  exact hG.neg.sub (differentiable_riemannZeta₀ s)

/-- **`ψ₁(x) = x²/2 + O(x^{3/2+ε})` for every `ε > 0` implies RH.** -/
theorem riemannHypothesis_of_psi1_bound
    (h : ∀ ε : ℝ, 0 < ε → (fun x : ℝ => psi1 x - x ^ 2 / 2) =O[atTop]
      fun x : ℝ => x ^ ((3 : ℝ) / 2 + ε)) :
    RiemannHypothesis := by
  have hF : ∀ ε : ℝ, 0 < ε → F =O[atTop] fun x : ℝ => x ^ ((3 : ℝ) / 2 + ε) := by
    intro ε hε
    refine ((h ε hε).sub (O_x (by linarith))).congr' ?_ EventuallyEq.rfl
    exact Eventually.of_forall fun x => by simp
  exact ZetaContinuation.riemannHypothesis_iff_logDeriv_continuation.2
    ⟨g, fun s hs => (g_differentiableAt hF hs).differentiableWithinAt, fun s hs => g_eq hs⟩

/-- **RH ⇔ `ψ₁(x) = ∑_{n ≤ x} Λ(n)(x − n) = x²/2 + O(x^{3/2+ε})` for every `ε > 0`.** -/
theorem riemannHypothesis_iff_psi1_bound :
    RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε →
      (fun x : ℝ => psi1 x - x ^ 2 / 2) =O[atTop] fun x : ℝ => x ^ ((3 : ℝ) / 2 + ε) :=
  ⟨fun hRH _ hε => psi1_bound_of_riemannHypothesis hRH hε, riemannHypothesis_of_psi1_bound⟩

end LeanClassics.PsiOne
