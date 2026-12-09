/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/LiouvilleSeries.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
RH holds iff ∑_{n ≥ 1} λ(n)/n^σ converges for every real σ > 1/2 (Mathlib's `liouville`).

The general statement: for a real sequence a with a(0) = 0 and A(N) = ∑_{n ≤ N} a(n),
(∀ ε > 0, A(N) = O(N^{1/2+ε})) ⇔ (∀ σ > 1/2, ∑ a(n)/n^σ converges). Both directions are Abel
summation, as in `MoebiusSeries`:
* S_σ(N) = A(N) N^{−σ} + ∑_{n<N} A(n)(n^{−σ} − (n+1)^{−σ}); with |A(n)| ≤ C n^θ, θ = (σ + 1/2)/2 < σ,
  and n^{−σ} − (n+1)^{−σ} ≤ σ n^{−σ−1}, the sum converges absolutely and A(N)N^{−σ} → 0.
* A(N) = S_σ(N) N^σ − ∑_{n<N} S_σ(n)((n+1)^σ − n^σ); a convergent S_σ is bounded by B and the sum
  telescopes, so |A(N)| ≤ 2B N^σ.
With a = λ, `LiouvilleRH` turns the bound into RH and back.
-/
import LeanClassics.LiouvilleRH
import LeanClassics.MoebiusSeries

open Filter Topology Asymptotics

noncomputable section

namespace LeanClassics.LiouvilleSeries

/-- A(N) = ∑_{k ≤ N} a(k). -/
def A (a : ℕ → ℝ) (N : ℕ) : ℝ := ∑ k ∈ Finset.range (N + 1), a k

/-- S_σ(N) = ∑_{k ≤ N} a(k) k^{−σ}. -/
def S (a : ℕ → ℝ) (σ : ℝ) (N : ℕ) : ℝ := ∑ k ∈ Finset.range (N + 1), a k * (k : ℝ) ^ (-σ)

section General

variable (a : ℕ → ℝ) (h0 : a 0 = 0)
include h0

lemma A_eq_icc (N : ℕ) : ∑ n ∈ Finset.Icc 1 N, a n = A a N := by
  rw [A, MoebiusSeries.icc_eq_range _ h0]

lemma S_eq_icc (σ : ℝ) (N : ℕ) : ∑ n ∈ Finset.Icc 1 N, a n / (n : ℝ) ^ σ = S a σ N := by
  rw [MoebiusSeries.icc_eq_range _ (by simp [h0])]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Real.rpow_neg (Nat.cast_nonneg k), div_eq_mul_inv]

omit h0 in
lemma S_eq (σ : ℝ) (N : ℕ) :
    S a σ N = A a N * (N : ℝ) ^ (-σ) +
      ∑ n ∈ Finset.range N, A a n * ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ)) := by
  induction N with
  | zero => simp [S, A]
  | succ N ih =>
    have hS : S a σ (N + 1) = S a σ N + a (N + 1) * ((N + 1 : ℕ) : ℝ) ^ (-σ) := by
      simp only [S]; rw [Finset.sum_range_succ _ (N + 1)]
    have hA : A a (N + 1) = A a N + a (N + 1) := by
      simp only [A]; rw [Finset.sum_range_succ _ (N + 1)]
    rw [hS, hA, Finset.sum_range_succ]
    linear_combination ih

lemma A_eq (σ : ℝ) (N : ℕ) :
    A a N = S a σ N * (N : ℝ) ^ σ -
      ∑ n ∈ Finset.range N, S a σ n * (((n + 1 : ℕ) : ℝ) ^ σ - (n : ℝ) ^ σ) := by
  induction N with
  | zero => simp [S, A, h0]
  | succ N ih =>
    have hS : S a σ (N + 1) = S a σ N + a (N + 1) * ((N + 1 : ℕ) : ℝ) ^ (-σ) := by
      simp only [S]; rw [Finset.sum_range_succ _ (N + 1)]
    have hA : A a (N + 1) = A a N + a (N + 1) := by
      simp only [A]; rw [Finset.sum_range_succ _ (N + 1)]
    have hc : ((N + 1 : ℕ) : ℝ) ^ (-σ) * ((N + 1 : ℕ) : ℝ) ^ σ = 1 := by
      rw [Real.rpow_neg (by positivity), inv_mul_cancel₀ (by positivity)]
    rw [hS, hA, Finset.sum_range_succ]
    linear_combination ih + (-a (N + 1)) * hc

lemma bound_of_converges {σ : ℝ} (hσ : 0 < σ) {L : ℝ}
    (h : Tendsto (S a σ) atTop (𝓝 L)) : ∃ B, ∀ N : ℕ, |A a N| ≤ B * (N : ℝ) ^ σ := by
  obtain ⟨B, hB'⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _ h)
  have hB : ∀ n, |S a σ n| ≤ B := fun n => by
    simpa [Real.norm_eq_abs] using hB' _ (Set.mem_range_self n)
  refine ⟨2 * B, fun N => ?_⟩
  have hmono : ∀ n : ℕ, 0 ≤ ((n + 1 : ℕ) : ℝ) ^ σ - (n : ℝ) ^ σ := fun n =>
    sub_nonneg.2 (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.le_succ n) hσ.le)
  have htel : ∑ n ∈ Finset.range N, (((n + 1 : ℕ) : ℝ) ^ σ - (n : ℝ) ^ σ) = (N : ℝ) ^ σ := by
    rw [Finset.sum_range_sub (fun i : ℕ => (i : ℝ) ^ σ)]
    simp [Real.zero_rpow hσ.ne']
  rw [A_eq a h0 σ N]
  calc |S a σ N * (N : ℝ) ^ σ -
        ∑ n ∈ Finset.range N, S a σ n * (((n + 1 : ℕ) : ℝ) ^ σ - (n : ℝ) ^ σ)|
      ≤ |S a σ N * (N : ℝ) ^ σ| +
        |∑ n ∈ Finset.range N, S a σ n * (((n + 1 : ℕ) : ℝ) ^ σ - (n : ℝ) ^ σ)| := abs_sub _ _
    _ ≤ B * (N : ℝ) ^ σ + ∑ n ∈ Finset.range N, B * (((n + 1 : ℕ) : ℝ) ^ σ - (n : ℝ) ^ σ) := by
        refine add_le_add ?_ ?_
        · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) σ)]
          exact mul_le_mul_of_nonneg_right (hB N) (by positivity)
        · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
          rw [abs_mul, abs_of_nonneg (hmono n)]
          exact mul_le_mul_of_nonneg_right (hB n) (hmono n)
    _ = 2 * B * (N : ℝ) ^ σ := by rw [← Finset.mul_sum, htel]; ring

omit h0 in
lemma converges_of_bound {σ θ C : ℝ} (hθ : θ < σ) (hσ : 0 ≤ σ)
    (hM : ∀ᶠ n : ℕ in atTop, |A a n| ≤ C * (n : ℝ) ^ θ) :
    ∃ L, Tendsto (S a σ) atTop (𝓝 L) := by
  set f : ℕ → ℝ := fun n => A a n * ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ)) with hf
  have hsum : Summable f := by
    refine Summable.of_norm_bounded_eventually
      (g := fun n : ℕ => C * σ * (n : ℝ) ^ (θ - σ - 1)) ?_ ?_
    · exact (Real.summable_nat_rpow.2 (by linarith)).mul_left _
    · rw [Nat.cofinite_eq_atTop]
      filter_upwards [hM, eventually_ge_atTop 1] with n hn hn1
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
      have hc : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      have hd := MoebiusSeries.rpow_neg_sub_le hn0 hσ
      have hd0 : 0 ≤ (n : ℝ) ^ (-σ) - ((n : ℝ) + 1) ^ (-σ) :=
        sub_nonneg.2 (Real.rpow_le_rpow_of_nonpos hn0 (by linarith) (by linarith))
      simp only [hf, hc]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hd0]
      calc |A a n| * ((n : ℝ) ^ (-σ) - ((n : ℝ) + 1) ^ (-σ))
          ≤ C * (n : ℝ) ^ θ * (σ * (n : ℝ) ^ (-σ - 1)) :=
            mul_le_mul hn hd hd0 ((abs_nonneg _).trans hn)
        _ = C * σ * (n : ℝ) ^ (θ - σ - 1) := by
            rw [show C * (n : ℝ) ^ θ * (σ * (n : ℝ) ^ (-σ - 1)) =
              C * σ * ((n : ℝ) ^ θ * (n : ℝ) ^ (-σ - 1)) by ring, ← Real.rpow_add hn0]
            congr 2; ring
  have hlim1 : Tendsto (fun n : ℕ => A a n * (n : ℝ) ^ (-σ)) atTop (𝓝 0) := by
    have hg : Tendsto (fun n : ℕ => C * (n : ℝ) ^ (-(σ - θ))) atTop (𝓝 0) := by
      have := ((tendsto_rpow_neg_atTop (by linarith : 0 < σ - θ)).comp
        tendsto_natCast_atTop_atTop).const_mul C
      simpa using this
    refine squeeze_zero_norm' ?_ hg
    filter_upwards [hM, eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (-σ))]
    calc |A a n| * (n : ℝ) ^ (-σ) ≤ C * (n : ℝ) ^ θ * (n : ℝ) ^ (-σ) :=
          mul_le_mul_of_nonneg_right hn (by positivity)
      _ = C * (n : ℝ) ^ (-(σ - θ)) := by
          rw [mul_assoc, ← Real.rpow_add hn0]; congr 2; ring
  refine ⟨0 + ∑' n, f n, (hlim1.add hsum.hasSum.tendsto_sum_nat).congr fun N => ?_⟩
  exact (S_eq a σ N).symm

/-- For a(0) = 0: A(N) = O(N^{1/2+ε}) for every ε > 0 iff ∑ a(n)/n^σ converges for every σ > 1/2. -/
theorem bound_iff_series_converges :
    (∀ ε : ℝ, 0 < ε → (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, a n) =O[atTop]
        fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 2 + ε)) ↔
      ∀ σ : ℝ, 1 / 2 < σ → ∃ L : ℝ,
        Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, a n / (n : ℝ) ^ σ) atTop (𝓝 L) := by
  simp only [A_eq_icc a h0, S_eq_icc a h0]
  constructor
  · intro h σ hσ
    obtain ⟨C, hC⟩ := (h ((σ - 1 / 2) / 2) (by linarith)).bound
    refine converges_of_bound a (θ := 1 / 2 + (σ - 1 / 2) / 2) (C := C) (by linarith)
      (by linarith) ?_
    filter_upwards [hC] with n hn
    rwa [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hn
  · intro h ε hε
    obtain ⟨L, hL⟩ := h (1 / 2 + ε) (by linarith)
    obtain ⟨B, hB⟩ := bound_of_converges a h0 (by linarith) hL
    refine IsBigO.of_bound B (Eventually.of_forall fun N => ?_)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2 + ε))]
    exact hB N

end General

/-- **RH ⇔ ∑ λ(n)/n^σ converges for every real σ > 1/2** (Mathlib's `liouville`). -/
theorem riemannHypothesis_iff_liouville_series_converges :
    RiemannHypothesis ↔ ∀ σ : ℝ, 1 / 2 < σ → ∃ L : ℝ,
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N,
        (ArithmeticFunction.liouville n : ℝ) / (n : ℝ) ^ σ) atTop (𝓝 L) := by
  rw [LiouvilleRH.riemannHypothesis_iff_liouville_bound]
  exact bound_iff_series_converges (fun n => (ArithmeticFunction.liouville n : ℝ)) (by simp)

end LeanClassics.LiouvilleSeries
