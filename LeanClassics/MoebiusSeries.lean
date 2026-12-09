/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/MoebiusSeries.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
Littlewood (1912): RH holds iff ∑_{n ≥ 1} μ(n)/n^σ converges for every real σ > 1/2.

Both directions are Abel summation against Littlewood's criterion (`MertensRH`). Write
M(N) = ∑_{n ≤ N} μ(n) and S_σ(N) = ∑_{n ≤ N} μ(n) n^{−σ}.
* S_σ(N) = M(N) N^{−σ} + ∑_{n<N} M(n)(n^{−σ} − (n+1)^{−σ}). Under RH, |M(n)| ≤ C n^θ with
  θ = (σ + 1/2)/2 < σ, and n^{−σ} − (n+1)^{−σ} ≤ σ n^{−σ−1}, so the sum converges absolutely and
  M(N)N^{−σ} → 0.
* M(N) = S_σ(N) N^σ − ∑_{n<N} S_σ(n)((n+1)^σ − n^σ). If S_σ converges it is bounded by B, and the
  sum telescopes, so |M(N)| ≤ 2B N^σ; σ = 1/2 + ε and Littlewood's criterion give RH.
-/
import LeanClassics.MertensRH

open Filter Topology Asymptotics
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace LeanClassics.MoebiusSeries

/-- M(N) = ∑_{k ≤ N} μ(k) (μ(0) = 0). -/
def M (N : ℕ) : ℝ := ∑ k ∈ Finset.range (N + 1), (μ k : ℝ)

/-- S_σ(N) = ∑_{k ≤ N} μ(k) k^{−σ}. -/
def S (σ : ℝ) (N : ℕ) : ℝ := ∑ k ∈ Finset.range (N + 1), (μ k : ℝ) * (k : ℝ) ^ (-σ)

lemma icc_eq_range (f : ℕ → ℝ) (h0 : f 0 = 0) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, f k = ∑ k ∈ Finset.range (N + 1), f k := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), h0, zero_add,
    Finset.Ico_add_one_right_eq_Icc]

lemma mertens_cast (N : ℕ) : ∑ k ∈ Finset.Icc 1 N, (μ k : ℂ) = ((M N : ℝ) : ℂ) := by
  have := icc_eq_range (fun k => (μ k : ℝ)) (by simp) N
  simp only [M, ← this]
  push_cast
  rfl

lemma S_eq_icc (σ : ℝ) (N : ℕ) : ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) / (n : ℝ) ^ σ = S σ N := by
  rw [icc_eq_range _ (by simp)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Real.rpow_neg (Nat.cast_nonneg k), div_eq_mul_inv]

lemma S_eq (σ : ℝ) (N : ℕ) :
    S σ N = M N * (N : ℝ) ^ (-σ) +
      ∑ n ∈ Finset.range N, M n * ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ)) := by
  induction N with
  | zero => simp [S, M]
  | succ N ih =>
    have hS : S σ (N + 1) = S σ N + (μ (N + 1) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-σ) := by
      simp only [S]; rw [Finset.sum_range_succ _ (N + 1)]
    have hM : M (N + 1) = M N + (μ (N + 1) : ℝ) := by
      simp only [M]; rw [Finset.sum_range_succ _ (N + 1)]
    rw [hS, hM, Finset.sum_range_succ]
    linear_combination ih

lemma M_eq (σ : ℝ) (N : ℕ) :
    M N = S σ N * (N : ℝ) ^ σ -
      ∑ n ∈ Finset.range N, S σ n * (((n + 1 : ℕ) : ℝ) ^ σ - (n : ℝ) ^ σ) := by
  induction N with
  | zero => simp [S, M]
  | succ N ih =>
    have hS : S σ (N + 1) = S σ N + (μ (N + 1) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-σ) := by
      simp only [S]; rw [Finset.sum_range_succ _ (N + 1)]
    have hM : M (N + 1) = M N + (μ (N + 1) : ℝ) := by
      simp only [M]; rw [Finset.sum_range_succ _ (N + 1)]
    have hc : ((N + 1 : ℕ) : ℝ) ^ (-σ) * ((N + 1 : ℕ) : ℝ) ^ σ = 1 := by
      rw [Real.rpow_neg (by positivity), inv_mul_cancel₀ (by positivity)]
    rw [hS, hM, Finset.sum_range_succ]
    linear_combination ih + (-(μ (N + 1) : ℝ)) * hc

/-- x^{−σ} − (x+1)^{−σ} ≤ σ x^{−σ−1}. -/
lemma rpow_neg_sub_le {x σ : ℝ} (hx : 0 < x) (hσ : 0 ≤ σ) :
    x ^ (-σ) - (x + 1) ^ (-σ) ≤ σ * x ^ (-σ - 1) := by
  set L := Real.log (x + 1) - Real.log x with hL
  have hlog : L ≤ 1 / x := by
    rw [hL, ← Real.log_div (by linarith) hx.ne']
    have := Real.log_le_sub_one_of_pos (show 0 < (x + 1) / x by positivity)
    have h' : (x + 1) / x - 1 = 1 / x := by field_simp; ring
    linarith
  have h1 : (x + 1) ^ (-σ) = x ^ (-σ) * Real.exp (-(σ * L)) := by
    rw [Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos hx, ← Real.exp_add]
    congr 1; rw [hL]; ring
  have h2 : x ^ (-σ - 1) = x ^ (-σ) * (1 / x) := by
    rw [Real.rpow_sub hx, Real.rpow_one]; ring
  rw [h1, h2]
  have hexp := Real.add_one_le_exp (-(σ * L))
  have hxs : 0 ≤ x ^ (-σ) := by positivity
  have h3 : x ^ (-σ) * (1 - Real.exp (-(σ * L))) ≤ x ^ (-σ) * (σ * (1 / x)) :=
    mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_left hlog hσ]) hxs
  linarith

lemma mertens_bound_of_converges {σ : ℝ} (hσ : 0 < σ) {L : ℝ}
    (h : Tendsto (S σ) atTop (𝓝 L)) : ∃ B, ∀ N : ℕ, |M N| ≤ B * (N : ℝ) ^ σ := by
  obtain ⟨B, hB'⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _ h)
  have hB : ∀ n, |S σ n| ≤ B := fun n => by
    simpa [Real.norm_eq_abs] using hB' _ (Set.mem_range_self n)
  refine ⟨2 * B, fun N => ?_⟩
  have hmono : ∀ n : ℕ, 0 ≤ ((n + 1 : ℕ) : ℝ) ^ σ - (n : ℝ) ^ σ := fun n =>
    sub_nonneg.2 (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.le_succ n) hσ.le)
  have htel : ∑ n ∈ Finset.range N, (((n + 1 : ℕ) : ℝ) ^ σ - (n : ℝ) ^ σ) = (N : ℝ) ^ σ := by
    rw [Finset.sum_range_sub (fun i : ℕ => (i : ℝ) ^ σ)]
    simp [Real.zero_rpow hσ.ne']
  rw [M_eq σ N]
  calc |S σ N * (N : ℝ) ^ σ -
        ∑ n ∈ Finset.range N, S σ n * (((n + 1 : ℕ) : ℝ) ^ σ - (n : ℝ) ^ σ)|
      ≤ |S σ N * (N : ℝ) ^ σ| +
        |∑ n ∈ Finset.range N, S σ n * (((n + 1 : ℕ) : ℝ) ^ σ - (n : ℝ) ^ σ)| := abs_sub _ _
    _ ≤ B * (N : ℝ) ^ σ + ∑ n ∈ Finset.range N, B * (((n + 1 : ℕ) : ℝ) ^ σ - (n : ℝ) ^ σ) := by
        refine add_le_add ?_ ?_
        · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) σ)]
          exact mul_le_mul_of_nonneg_right (hB N) (by positivity)
        · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
          rw [abs_mul, abs_of_nonneg (hmono n)]
          exact mul_le_mul_of_nonneg_right (hB n) (hmono n)
    _ = 2 * B * (N : ℝ) ^ σ := by rw [← Finset.mul_sum, htel]; ring

lemma converges_of_riemannHypothesis (hRH : RiemannHypothesis) {σ : ℝ} (hσ : 1 / 2 < σ) :
    ∃ L, Tendsto (S σ) atTop (𝓝 L) := by
  set θ : ℝ := 1 / 2 + (σ - 1 / 2) / 2 with hθ
  obtain ⟨C, hC⟩ :=
    (MertensRH.mertens_bound_of_riemannHypothesis hRH ((σ - 1 / 2) / 2) (by linarith)).bound
  have hM : ∀ᶠ n : ℕ in atTop, |M n| ≤ C * (n : ℝ) ^ θ := by
    filter_upwards [hC] with n hn
    rwa [mertens_cast, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg (by positivity)] at hn
  set f : ℕ → ℝ := fun n => M n * ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ)) with hf
  have hsum : Summable f := by
    refine Summable.of_norm_bounded_eventually
      (g := fun n : ℕ => C * σ * (n : ℝ) ^ (θ - σ - 1)) ?_ ?_
    · exact (Real.summable_nat_rpow.2 (by linarith)).mul_left _
    · rw [Nat.cofinite_eq_atTop]
      filter_upwards [hM, eventually_ge_atTop 1] with n hn hn1
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
      have hc : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      have hd := rpow_neg_sub_le hn0 (by linarith : 0 ≤ σ)
      have hd0 : 0 ≤ (n : ℝ) ^ (-σ) - ((n : ℝ) + 1) ^ (-σ) :=
        sub_nonneg.2 (Real.rpow_le_rpow_of_nonpos hn0 (by linarith) (by linarith))
      simp only [hf, hc]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hd0]
      calc |M n| * ((n : ℝ) ^ (-σ) - ((n : ℝ) + 1) ^ (-σ))
          ≤ C * (n : ℝ) ^ θ * (σ * (n : ℝ) ^ (-σ - 1)) :=
            mul_le_mul hn hd hd0 ((abs_nonneg _).trans hn)
        _ = C * σ * (n : ℝ) ^ (θ - σ - 1) := by
            rw [show C * (n : ℝ) ^ θ * (σ * (n : ℝ) ^ (-σ - 1)) =
              C * σ * ((n : ℝ) ^ θ * (n : ℝ) ^ (-σ - 1)) by ring, ← Real.rpow_add hn0]
            congr 2; ring
  have hlim1 : Tendsto (fun n : ℕ => M n * (n : ℝ) ^ (-σ)) atTop (𝓝 0) := by
    have hg : Tendsto (fun n : ℕ => C * (n : ℝ) ^ (-(σ - θ))) atTop (𝓝 0) := by
      have := ((tendsto_rpow_neg_atTop (by linarith : 0 < σ - θ)).comp
        tendsto_natCast_atTop_atTop).const_mul C
      simpa using this
    refine squeeze_zero_norm' ?_ hg
    filter_upwards [hM, eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (-σ))]
    calc |M n| * (n : ℝ) ^ (-σ) ≤ C * (n : ℝ) ^ θ * (n : ℝ) ^ (-σ) :=
          mul_le_mul_of_nonneg_right hn (by positivity)
      _ = C * (n : ℝ) ^ (-(σ - θ)) := by
          rw [mul_assoc, ← Real.rpow_add hn0]; congr 2; ring
  refine ⟨0 + ∑' n, f n, (hlim1.add hsum.hasSum.tendsto_sum_nat).congr fun N => ?_⟩
  exact (S_eq σ N).symm

/-- **Littlewood (1912).** RH holds iff `∑_{n ≥ 1} μ(n)/n^σ` converges for every real `σ > 1/2`. -/
theorem riemannHypothesis_iff_moebius_series_converges :
    RiemannHypothesis ↔ ∀ σ : ℝ, 1 / 2 < σ → ∃ L : ℝ,
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) / (n : ℝ) ^ σ) atTop (𝓝 L) := by
  simp only [S_eq_icc]
  refine ⟨fun hRH σ hσ => converges_of_riemannHypothesis hRH hσ, fun h => ?_⟩
  refine LeanClassics.Mertens.littlewood_criterion fun ε hε => ?_
  obtain ⟨L, hL⟩ := h (1 / 2 + ε) (by linarith)
  obtain ⟨B, hB⟩ := mertens_bound_of_converges (by linarith) hL
  refine IsBigO.of_bound B (Eventually.of_forall fun N => ?_)
  rw [mertens_cast, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact hB N

end LeanClassics.MoebiusSeries
