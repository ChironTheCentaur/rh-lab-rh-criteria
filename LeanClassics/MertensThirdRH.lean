/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/MertensThirdRH.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import LeanClassics.MertensSecondRH
import LeanClassics.MertensThird

/-!
# RH ⇔ ∏_{p ≤ x} (1 − 1/p)⁻¹ = e^γ log x (1 + O(x^{−1/2+ε}))

Mertens' third theorem with a square-root error, as an RH criterion:
* `riemannHypothesis_iff_log_prod`: RH holds iff `log Q(x) − log log x − γ = O(x^{−1/2+ε})` for every
  `ε > 0`, `Q(x) = ∏_{p ≤ x} (1 − 1/p)⁻¹`;
* `riemannHypothesis_iff_prod`: RH holds iff `Q(x)/(e^γ log x) − 1 = O(x^{−1/2+ε})` for every `ε > 0`.

With `δ(p) = −log(1 − 1/p) − 1/p`, `log Q(x) = P(x) + ∑_{p ≤ x} δ(p)`, and Mertens' constant in
`MertensSecondRH`'s integral form is `B = γ − ∑_p δ(p)` (`MertensThird.B_eq`, fed with the
unconditional `|P(x) − log log x − B| ≤ K/log x` from `MertensSecondRH.error_eq`). So
`log Q(x) − log log x − γ = (P(x) − log log x − B) − ∑_{p > x} δ(p)`, and the tail is at most
`∑_{n > x} 2/n² ≤ 2/⌊x⌋ ≤ 4/x` unconditionally; `MertensSecondRH` gives the log form. The product
form follows from `|e^u − 1| ≤ 2|u|` for `|u| ≤ 1` and `|log(1 + v)| ≤ |v|/(1 − |v|) ≤ 2|v|` for
`|v| ≤ 1/2`, both errors tending to 0.
-/

open Real Filter Topology Asymptotics MeasureTheory Set

noncomputable section

namespace LeanClassics.MertensThirdRH

open MertensThird (dd dd_one summable_dd abs_dd_le)
open MertensSecondRH (P B error_eq)

/-- `Q(x) = ∏_{p ≤ x} (1 − 1/p)⁻¹`. -/
def Q (x : ℝ) : ℝ := ∏ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (1 - 1 / (p : ℝ))⁻¹

/-- Unconditionally, `|P(x) − log log x − B| ≤ K/log x` for `x ≥ 2`. -/
lemma B_bound : ∃ K, 0 ≤ K ∧ ∀ x : ℝ, 2 ≤ x →
    |P x - Real.log (Real.log x) - B| ≤ K / Real.log x := by
  obtain ⟨K₀, hK₀0, hK₀⟩ := MertensSecond.S_sub_log_bound
  refine ⟨2 * K₀, by positivity, fun x hx => ?_⟩
  have hx1 : 1 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos hx1
  rw [error_eq hx]
  have h1 : |(Real.log x)⁻¹ * (MertensSecond.S x - Real.log x)| ≤ K₀ / Real.log x := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hlx), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hK₀ x hx) (inv_nonneg.mpr hlx.le)
  have h2 : |∫ t in Ioi x, MertensSecond.h t| ≤ K₀ / Real.log x := by
    have hb : ‖∫ t in Ioi x, MertensSecond.h t‖ ≤
        ∫ t in Ioi x, K₀ * (t⁻¹ / Real.log t ^ 2) := by
      refine norm_integral_le_of_norm_le ((MertensSecond.integrableOn_tail hx1).const_mul K₀) ?_
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
      have ht2 : 2 ≤ t := by linarith [show x < t from ht]
      have hl : 0 < Real.log t := Real.log_pos (by linarith)
      rw [MertensSecond.h, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (inv_pos.mpr (by linarith)),
        abs_of_pos (by positivity : 0 < Real.log t ^ 2), mul_div_assoc]
      calc t⁻¹ * (|MertensSecond.S t - Real.log t| / Real.log t ^ 2)
          ≤ t⁻¹ * (K₀ / Real.log t ^ 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hK₀ t ht2) (by positivity))
              (inv_nonneg.mpr (by linarith))
        _ = K₀ * (t⁻¹ / Real.log t ^ 2) := by ring
    rw [integral_const_mul, MertensSecond.integral_tail hx1, Real.norm_eq_abs] at hb
    rw [div_eq_mul_inv]; exact hb
  have := abs_sub ((Real.log x)⁻¹ * (MertensSecond.S x - Real.log x))
    (∫ t in Ioi x, MertensSecond.h t)
  have e : 2 * K₀ / Real.log x = K₀ / Real.log x + K₀ / Real.log x := by ring
  linarith

/-- `B = γ − ∑_p (−log(1 − 1/p) − 1/p)` (`MertensThird.B_eq`). -/
lemma B_eq : B = Real.eulerMascheroniConstant - ∑' n, dd 1 n := by
  obtain ⟨K, hK0, hK⟩ := B_bound
  exact MertensThird.B_eq hK0 hK

lemma Q_pos (x : ℝ) : 0 < Q x := by
  refine Finset.prod_pos fun p hp => ?_
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
  have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
  have : 0 < 1 - 1 / (p : ℝ) := by linarith
  positivity

/-- `log Q(x) = P(x) + ∑_{n ≤ x} δ(n)` with `δ(p) = −log(1 − 1/p) − 1/p`. -/
lemma log_Q (x : ℝ) : Real.log (Q x) = P x + ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, dd 1 n := by
  have hfac : ∀ p ∈ Finset.filter (fun p => p.Prime) (Finset.Icc 0 ⌊x⌋₊),
      (1 - 1 / (p : ℝ))⁻¹ ≠ 0 := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    have : 0 < 1 - 1 / (p : ℝ) := by linarith
    positivity
  have hdd : ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, dd 1 n
      = ∑ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (-Real.log (1 - 1 / (p : ℝ)) - 1 / p) := by
    simp only [dd_one]; rw [Finset.sum_filter]
  rw [Q, Real.log_prod hfac, hdd, P, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Real.log_inv]; ring

/-- The tail `∑_{n ≥ N} 2/n² ≤ 2/(N − 1)`. -/
lemma tail_le {N : ℕ} (hN : 2 ≤ N) :
    |∑' n, dd 1 n - ∑ n ∈ Finset.range N, dd 1 n| ≤ 2 / ((N : ℝ) - 1) := by
  have hs := summable_dd (σ := 1) le_rfl
  rw [← hs.sum_add_tsum_nat_add N, add_sub_cancel_left]
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set g : ℕ → ℝ := fun k => 2 / (((k + N : ℕ) : ℝ)) ^ 2 with hg
  have hgs : Summable g := (summable_nat_add_iff N).mpr MertensThird.summable_bound
  have hfs : Summable (fun k => dd 1 (k + N)) := (summable_nat_add_iff N).mpr hs
  have hfg : ∀ k, |dd 1 (k + N)| ≤ g k := fun k => by
    have := abs_dd_le (σ := 1) le_rfl (k + N)
    rwa [Real.norm_eq_abs] at this
  have hup : ∑' k, dd 1 (k + N) ≤ ∑' k, g k :=
    hfs.tsum_le_tsum (fun k => (le_abs_self _).trans (hfg k)) hgs
  have hlo : -∑' k, g k ≤ ∑' k, dd 1 (k + N) := by
    rw [← tsum_neg]
    exact hgs.neg.tsum_le_tsum (fun k => by have := neg_abs_le (dd 1 (k + N)); linarith [hfg k])
      hfs
  have hpart : ∀ m : ℕ, ∑ k ∈ Finset.range m, g k ≤ 2 / ((N : ℝ) - 1) - 2 / ((m + N : ℕ) - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have ha : (2 : ℝ) ≤ ((m + N : ℕ) : ℝ) := by push_cast; linarith [show (0:ℝ) ≤ m by positivity]
      set a : ℝ := ((m + N : ℕ) : ℝ) with hadef
      have ha1 : a - 1 ≠ 0 := by linarith
      have ha0 : a ≠ 0 := by linarith
      have hstep : g m ≤ 2 / (a - 1) - 2 / a := by
        simp only [hg]
        rw [show 2 / (a - 1) - 2 / a = 2 / ((a - 1) * a) by field_simp; ring]
        exact div_le_div_of_nonneg_left (by norm_num) (by nlinarith) (by nlinarith)
      have hc : (((m + 1 + N : ℕ) : ℝ) - 1) = a := by rw [hadef]; push_cast; ring
      rw [hc]
      linarith
  have hgt : ∑' k, g k ≤ 2 / ((N : ℝ) - 1) := by
    refine Real.tsum_le_of_sum_range_le (fun k => by simp only [hg]; positivity) fun m => ?_
    refine (hpart m).trans ?_
    have : (0 : ℝ) ≤ 2 / (((m + N : ℕ) : ℝ) - 1) := by
      have : (1 : ℝ) < ((m + N : ℕ) : ℝ) := by push_cast; linarith [show (0:ℝ) ≤ m by positivity]
      exact div_nonneg (by norm_num) (by linarith)
    linarith
  rw [abs_le]; constructor <;> linarith

/-- The tail at `x` is `O(x^{−1/2+ε})`, unconditionally. -/
lemma tail_isBigO {ε : ℝ} (hε : 0 < ε) :
    (fun x : ℝ => ∑' n, dd 1 n - ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, dd 1 n) =O[atTop]
      fun x : ℝ => x ^ (-(1 : ℝ) / 2 + ε) := by
  refine IsBigO.of_bound 4 ?_
  filter_upwards [eventually_ge_atTop 2] with x hx
  have hx0 : 0 < x := by linarith
  have hfl1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hfl := Nat.lt_floor_add_one x
  have hfl' : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hfl1
  have h := tail_le (N := ⌊x⌋₊ + 1) (by omega)
  rw [← Nat.range_succ_eq_Icc_zero] at *
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  refine h.trans ?_
  push_cast
  rw [add_sub_cancel_right]
  have h1 : 2 / (⌊x⌋₊ : ℝ) ≤ 4 * x ^ (-(1 : ℝ)) := by
    rw [Real.rpow_neg_one, div_le_iff₀ (by linarith)]
    have : x⁻¹ * x = 1 := inv_mul_cancel₀ hx0.ne'
    nlinarith [inv_pos.mpr hx0]
  exact h1.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by norm_num))

/-- `log Q(x) − log log x − γ = (P(x) − log log x − B) − tail(x)`. -/
lemma log_Q_eq (x : ℝ) : Real.log (Q x) - Real.log (Real.log x) - Real.eulerMascheroniConstant =
    (P x - Real.log (Real.log x) - B) -
      (∑' n, dd 1 n - ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, dd 1 n) := by
  rw [log_Q, B_eq]; ring

/-- **RH ⇔ `log ∏_{p ≤ x} (1 − 1/p)⁻¹ = log log x + γ + O(x^{−1/2+ε})`** for every `ε > 0`. -/
theorem riemannHypothesis_iff_log_prod :
    RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε →
      (fun x : ℝ => Real.log (Q x) - Real.log (Real.log x) - Real.eulerMascheroniConstant)
        =O[atTop] fun x : ℝ => x ^ (-(1 : ℝ) / 2 + ε) := by
  rw [MertensSecondRH.riemannHypothesis_iff_sum_inv_prime]
  refine forall₂_congr fun ε hε => ⟨fun h => ?_, fun h => ?_⟩
  · exact (h.sub (tail_isBigO hε)).congr (fun x => (log_Q_eq x).symm) fun _ => rfl
  · refine (h.add (tail_isBigO hε)).congr (fun x => ?_) fun _ => rfl
    rw [log_Q_eq]; ring

/-- `Q(x)/(e^γ log x) − 1 = exp(log Q(x) − log log x − γ) − 1` for `x ≥ 2`. -/
lemma ratio_eq {x : ℝ} (hx : 2 ≤ x) :
    Q x / (Real.exp Real.eulerMascheroniConstant * Real.log x) - 1 =
      Real.exp (Real.log (Q x) - Real.log (Real.log x) - Real.eulerMascheroniConstant) - 1 := by
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  rw [Real.exp_sub, Real.exp_sub, Real.exp_log (Q_pos x), Real.exp_log hlx]
  field_simp

/-- **RH ⇔ Mertens' third theorem with a square-root error:**
`∏_{p ≤ x} (1 − 1/p)⁻¹ = e^γ log x · (1 + O(x^{−1/2+ε}))` for every `ε > 0`. -/
theorem riemannHypothesis_iff_prod :
    RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε →
      (fun x : ℝ => Q x / (Real.exp Real.eulerMascheroniConstant * Real.log x) - 1)
        =O[atTop] fun x : ℝ => x ^ (-(1 : ℝ) / 2 + ε) := by
  rw [riemannHypothesis_iff_log_prod]
  have hdecay : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      Tendsto (fun x : ℝ => x ^ (-(1 : ℝ) / 2 + ε)) atTop (𝓝 0) := fun ε _ hε' => by
    have := tendsto_rpow_neg_atTop (show 0 < (1 : ℝ) / 2 - ε by linarith)
    refine this.congr fun x => ?_
    congr 1; ring
  constructor
  · intro h ε hε
    have hu := (h (1 / 4) (by norm_num)).trans_tendsto (hdecay _ (by norm_num) (by norm_num))
    have hsmall : ∀ᶠ x : ℝ in atTop,
        |Real.log (Q x) - Real.log (Real.log x) - Real.eulerMascheroniConstant| ≤ 1 := by
      have := hu.eventually (Metric.closedBall_mem_nhds (0 : ℝ) one_pos)
      filter_upwards [this] with x hx
      simpa [Real.dist_eq] using hx
    refine IsBigO.trans ?_ (h ε hε)
    refine IsBigO.of_bound 2 ?_
    filter_upwards [hsmall, eventually_ge_atTop 2] with x hx hx2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ratio_eq hx2]
    exact Real.abs_exp_sub_one_le hx
  · intro h ε hε
    have hv := (h (1 / 4) (by norm_num)).trans_tendsto (hdecay _ (by norm_num) (by norm_num))
    have hsmall : ∀ᶠ x : ℝ in atTop,
        |Q x / (Real.exp Real.eulerMascheroniConstant * Real.log x) - 1| ≤ 1 / 2 := by
      have := hv.eventually (Metric.closedBall_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
      filter_upwards [this] with x hx
      simpa [Real.dist_eq] using hx
    refine IsBigO.trans ?_ (h ε hε)
    refine IsBigO.of_bound 2 ?_
    filter_upwards [hsmall, eventually_ge_atTop 2] with x hx hx2
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    set v := Q x / (Real.exp Real.eulerMascheroniConstant * Real.log x) - 1 with hv
    set u := Real.log (Q x) - Real.log (Real.log x) - Real.eulerMascheroniConstant with hu
    have hvu : v = Real.exp u - 1 := ratio_eq hx2
    have hu' : u = Real.log (1 + v) := by rw [hvu]; simp
    have hlog := Real.abs_log_sub_add_sum_range_le (x := -v) (by rw [abs_neg]; linarith) 0
    simp only [Finset.sum_range_zero, zero_add, sub_neg_eq_add, abs_neg, pow_one] at hlog
    rw [hu']
    refine hlog.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [abs_nonneg v]

end LeanClassics.MertensThirdRH
