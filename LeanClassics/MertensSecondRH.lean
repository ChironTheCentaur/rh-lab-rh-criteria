/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/MertensSecondRH.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import LeanClassics.MertensFirstRH
import LeanClassics.MertensSecond

/-!
# RH ⇔ ∑_{p ≤ x} 1/p = log log x + B + O(x^{−1/2+ε})

`riemannHypothesis_iff_sum_inv_prime`: RH holds iff `P(x) − log log x − B = O(x^{−1/2+ε})` for every
`ε > 0`, where `P(x) = ∑_{p ≤ x} 1/p` and `B = 1 − log log 2 + ∫₂^∞ (S(t) − log t)/(t log² t) dt`
is Mertens' constant in the form of `MertensSecond` (`S(t) = ∑_{p ≤ t} log p/p`).

* (⇒) Abel summation (`MertensSecond`) gives, for `x ≥ 2`,
  `P(x) − log log x − B = (S(x) − log x)/log x − ∫ₓ^∞ (S(t) − log t)/(t log² t) dt`. Under RH,
  `S(t) − log t − E = O(t^θ)`, `θ = −1/2 + ε` (`MertensFirstRH`, from integers to reals with
  `log t − log ⌊t⌋ ≤ 2/t`), and globally on `[2, ∞)` since `S(t) − log t` is bounded there. The constant
  `E` cancels because `∫ₓ^∞ dt/(t log² t) = 1/log x`, and the rest is at most
  `K x^θ/log 2 + K x^θ/(log² 2 · (−θ))` by `∫ₓ^∞ t^{θ−1} dt = x^θ/(−θ)`.
* (⇐) Abel summation of `1/p` against `t log t` gives `θ(x) = x log x P(x) − ∫₂ˣ (log t + 1)P(t) dt`,
  and `t log t (log log t + B) − t` is a primitive of `(log t + 1)(log log t + B)`, so with
  `R = P − log log − B`, `θ(x) − x = x log x R(x) − ∫₂ˣ (log t + 1)R(t) dt + const`. A bound
  `|R(t)| ≤ K t^{−1/2+ε/2}` on `[2, ∞)` (eventually from the hypothesis, and bounded on `[2, ∞)` by
  `MertensSecond.sum_inv_prime_explicit`) and `log x ≤ x^{ε/2}/(ε/2)` give
  `θ(x) − x = O(x^{1/2+ε})`, which is the θ criterion (`PiCriterion`).
-/

open Real Filter Topology Asymptotics MeasureTheory Set

noncomputable section

namespace LeanClassics.MertensSecondRH

open MertensSecond (S h c integrableOn_tail integral_tail integrableOn_h S_sub_log_bound)

/-- `P(x) = ∑_{p ≤ x} 1/p`. -/
def P (x : ℝ) : ℝ := ∑ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (1 / p : ℝ)

/-- Mertens' constant `B = 1 − log log 2 + ∫₂^∞ (S(t) − log t)/(t log² t) dt`. -/
def B : ℝ := 1 - Real.log (Real.log 2) + ∫ t in Ioi 2, h t

/-- An eventual bound by `t^θ` and a bound by a constant on `[2, ∞)` give a bound by `K t^θ` on
`[2, ∞)`. -/
lemma global_bound {f : ℝ → ℝ} {θ M : ℝ} (hM : ∀ t, 2 ≤ t → |f t| ≤ M)
    (hf : f =O[atTop] fun t => t ^ θ) : ∃ K, 0 ≤ K ∧ ∀ t, 2 ≤ t → |f t| ≤ K * t ^ θ := by
  obtain ⟨C, hC⟩ := hf.bound
  obtain ⟨T, hT⟩ := eventually_atTop.1 hC
  set T' := max T 2 with hT'
  have hT'2 : 2 ≤ T' := le_max_right _ _
  set m := min ((2 : ℝ) ^ θ) (T' ^ θ) with hm
  have hm0 : 0 < m := lt_min (by positivity) (by positivity)
  have hmt : ∀ t, 2 ≤ t → t ≤ T' → m ≤ t ^ θ := by
    intro t ht2 htT
    rcases le_total 0 θ with hθ | hθ
    · exact (min_le_left _ _).trans (Real.rpow_le_rpow (by norm_num) ht2 hθ)
    · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (by linarith) htT hθ)
  refine ⟨max C 0 + max M 0 / m, by positivity, fun t ht => ?_⟩
  have htp : 0 < t ^ θ := by positivity
  have hM0 : 0 ≤ max M 0 / m * t ^ θ := by positivity
  rcases le_or_gt T' t with h1 | h1
  · have h2 := hT t (le_trans (le_max_left _ _) h1)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg htp.le] at h2
    have h3 : C * t ^ θ ≤ max C 0 * t ^ θ := mul_le_mul_of_nonneg_right (le_max_left _ _) htp.le
    nlinarith
  · have h2 := hmt t ht h1.le
    have h3 : max M 0 ≤ max M 0 / m * t ^ θ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hm0]
      exact mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
    have h4 : 0 ≤ max C 0 * t ^ θ := mul_nonneg (le_max_right _ _) htp.le
    have := hM t ht
    have := le_max_left M 0
    nlinarith

lemma S_eq_nat (t : ℝ) : S t = ∑ p ∈ Finset.Icc 1 ⌊t⌋₊ with p.Prime, Real.log p / p := by
  rw [MertensSecond.S, Finset.sum_filter, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le _)]
  have hI : Finset.Ioc 0 ⌊t⌋₊ = Finset.Icc 1 ⌊t⌋₊ := by ext k; simp; omega
  rw [hI]
  simp [c, Nat.not_prime_zero]

/-- The error of Mertens' second theorem through `S`. -/
lemma error_eq {x : ℝ} (hx : 2 ≤ x) :
    P x - Real.log (Real.log x) - B = (Real.log x)⁻¹ * (S x - Real.log x) - ∫ t in Ioi x, h t := by
  obtain ⟨K, hK0, hK⟩ := S_sub_log_bound
  have hx1 : 1 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos hx1
  have habel := sum_mul_eq_sub_integral_mul₁ c (f := fun t : ℝ => (Real.log t)⁻¹)
    (by simp [c]) (by simp [c]) x
    (fun z hz => by
      have hz1 : 1 < z := by linarith [hz.1]
      exact ((Real.hasDerivAt_log (by linarith)).inv (Real.log_pos hz1).ne').differentiableAt)
    (by
      refine ContinuousOn.integrableOn_Icc fun z ⟨hz, _⟩ ↦ ContinuousWithinAt.congr ?_
        (fun _ _ ↦ deriv_inv_log_apply) deriv_inv_log_apply
      have : z ≠ 0 := by linarith
      have : Real.log z ^ 2 ≠ 0 := by
        refine pow_ne_zero 2 <| Real.log_ne_zero_of_pos_of_ne_one ?_ ?_ <;> linarith
      exact ContinuousAt.continuousWithinAt <| by fun_prop)
  have hlhs : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, (Real.log k)⁻¹ * c k = P x := by
    rw [P, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [c]
    split_ifs with hk
    · have : Real.log k ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by exact_mod_cast hk.pos)
        (by exact_mod_cast hk.ne_one)
      field_simp
    · simp
  rw [hlhs] at habel
  simp only [deriv_inv_log_apply,
    show ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k = S t from fun _ => rfl] at habel
  rw [habel]
  have hsplitfun : ∀ t ∈ Ioc (2 : ℝ) x, -t⁻¹ / Real.log t ^ 2 * S t = -(t⁻¹ / Real.log t + h t) := by
    intro t ht
    have hl : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    simp only [h]; field_simp; ring
  have hA : IntegrableOn (fun t : ℝ => t⁻¹ / Real.log t) (Ioc 2 x) := by
    refine (ContinuousOn.integrableOn_Icc fun t ht => ?_).mono_set Ioc_subset_Icc_self
    have : t ≠ 0 := by linarith [ht.1]
    have : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    exact ContinuousAt.continuousWithinAt (by fun_prop)
  have hH2 := integrableOn_h hK (le_refl 2)
  have hHx := integrableOn_h hK hx
  have hJ : ∫ t in Ioc 2 x, -t⁻¹ / Real.log t ^ 2 * S t
      = -((∫ t in Ioc 2 x, t⁻¹ / Real.log t) + ∫ t in Ioc 2 x, h t) := by
    rw [setIntegral_congr_fun measurableSet_Ioc hsplitfun, integral_neg,
      integral_add hA (hH2.mono_set Ioc_subset_Ioi_self)]
  have hLL : ∫ t in Ioc 2 x, t⁻¹ / Real.log t = Real.log (Real.log x) - Real.log (Real.log 2) := by
    rw [← intervalIntegral.integral_of_le hx]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => Real.log (Real.log t))
      (fun t ht => ?_) ?_
    · have ht1 : 1 < t := by
        rw [Set.uIcc_of_le hx] at ht; linarith [ht.1]
      have hl := (Real.log_pos ht1).ne'
      exact ((Real.hasDerivAt_log (by linarith)).log hl).congr_deriv (by field_simp)
    · refine ContinuousOn.intervalIntegrable fun t ht => ?_
      rw [Set.uIcc_of_le hx] at ht
      have : t ≠ 0 := by linarith [ht.1]
      have : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      exact ContinuousAt.continuousWithinAt (by fun_prop)
  have hU : ∫ t in Ioi 2, h t = (∫ t in Ioc 2 x, h t) + ∫ t in Ioi x, h t := by
    rw [← Ioc_union_Ioi_eq_Ioi hx, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hH2.mono_set Ioc_subset_Ioi_self) hHx]
  have hSx : (Real.log x)⁻¹ * S x = 1 + (Real.log x)⁻¹ * (S x - Real.log x) := by
    field_simp; ring
  rw [hJ, hLL, hSx, B, hU]
  ring

/-- Under RH, `|S(t) − log t − E| ≤ K t^{−1/2+ε}` on `[2, ∞)` (`MertensFirstRH`). -/
lemma R_bound (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4) :
    ∃ K, 0 ≤ K ∧ ∀ t, 2 ≤ t →
      |S t - Real.log t - MertensFirstRH.E| ≤ K * t ^ (-(1 : ℝ) / 2 + ε) := by
  set θ : ℝ := -(1 : ℝ) / 2 + ε with hθ
  have hθ0 : θ < 0 := by rw [hθ]; linarith
  have hθ1 : -1 ≤ θ := by rw [hθ]; linarith
  obtain ⟨K₀, hK₀0, hK₀⟩ := S_sub_log_bound
  refine global_bound (M := K₀ + |MertensFirstRH.E|) (fun t ht => ?_) ?_
  · have := hK₀ t ht
    have := abs_sub (S t - Real.log t) MertensFirstRH.E
    linarith
  have hN := (MertensFirstRH.sum_log_prime_div_of_riemannHypothesis hRH hε).comp_tendsto
    (tendsto_nat_floor_atTop (α := ℝ))
  have hfl : ∀ t : ℝ, 2 ≤ t → (1 : ℝ) ≤ (⌊t⌋₊ : ℝ) ∧ t / 2 ≤ (⌊t⌋₊ : ℝ) ∧ (⌊t⌋₊ : ℝ) ≤ t := by
    intro t ht
    have h1 : (1 : ℝ) ≤ (⌊t⌋₊ : ℝ) := by
      have : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by norm_num; linarith)
      exact_mod_cast this
    have h2 := Nat.lt_floor_add_one t
    exact ⟨h1, by linarith, Nat.floor_le (by linarith)⟩
  have h2 : (fun t : ℝ => ((⌊t⌋₊ : ℕ) : ℝ) ^ θ) =O[atTop] fun t : ℝ => t ^ θ := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [eventually_ge_atTop 2] with t ht
    obtain ⟨hf1, hf2, -⟩ := hfl t ht
    have hfl0 : 0 < t / 2 := by linarith
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    calc ((⌊t⌋₊ : ℕ) : ℝ) ^ θ ≤ (t / 2) ^ θ := Real.rpow_le_rpow_of_nonpos hfl0 hf2 hθ0.le
      _ = t ^ θ * (1 / 2) ^ θ := by
          rw [div_eq_mul_one_div, Real.mul_rpow (by linarith) (by norm_num)]
      _ ≤ t ^ θ * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc (1 / 2 : ℝ) ^ θ ≤ (1 / 2 : ℝ) ^ (-1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hθ1
            _ = 2 := by norm_num [Real.rpow_neg_one]
      _ = 2 * t ^ θ := by ring
  have h3 : (fun t : ℝ => Real.log ((⌊t⌋₊ : ℕ) : ℝ) - Real.log t) =O[atTop]
      fun t : ℝ => t ^ θ := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [eventually_ge_atTop 2] with t ht
    obtain ⟨hf1, hf2, hf3⟩ := hfl t ht
    have ht0 : 0 < t := by linarith
    have hf0 : (0 : ℝ) < ⌊t⌋₊ := by linarith
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    have hlo : Real.log ((⌊t⌋₊ : ℕ) : ℝ) ≤ Real.log t := Real.log_le_log hf0 hf3
    have hup : Real.log t - Real.log ((⌊t⌋₊ : ℕ) : ℝ) ≤ 2 * t ^ (-1 : ℝ) := by
      rw [← Real.log_div ht0.ne' hf0.ne']
      have hle := Real.log_le_sub_one_of_pos (div_pos ht0 hf0)
      have hq : t / (⌊t⌋₊ : ℝ) - 1 ≤ 2 * t ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, div_sub_one hf0.ne', div_le_iff₀ hf0]
        have := Nat.lt_floor_add_one t
        have hinv : t⁻¹ * t = 1 := inv_mul_cancel₀ ht0.ne'
        nlinarith [inv_pos.mpr ht0]
      linarith
    have hpow : t ^ (-1 : ℝ) ≤ t ^ θ := Real.rpow_le_rpow_of_exponent_le (by linarith) hθ1
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  refine ((hN.trans h2).add h3).congr' (Eventually.of_forall fun t => ?_) EventuallyEq.rfl
  simp only [Function.comp, S_eq_nat]
  ring

/-- **Under RH, `∑_{p ≤ x} 1/p = log log x + B + O(x^{−1/2+ε})`** for every `ε > 0`. -/
theorem sum_inv_prime_of_riemannHypothesis (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    (fun x : ℝ => P x - Real.log (Real.log x) - B) =O[atTop]
      fun x : ℝ => x ^ (-(1 : ℝ) / 2 + ε) := by
  set e := min ε (1 / 4) with he
  have he0 : 0 < e := lt_min hε (by norm_num)
  have he1 : e ≤ 1 / 4 := min_le_right _ _
  have heε : e ≤ ε := min_le_left _ _
  set θ : ℝ := -(1 : ℝ) / 2 + e with hθ
  have hθ0 : θ < 0 := by rw [hθ]; linarith
  obtain ⟨K, hK0, hK⟩ := R_bound hRH he0 he1
  obtain ⟨K₀, hK₀0, hK₀⟩ := S_sub_log_bound
  set E := MertensFirstRH.E with hE
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C := K / Real.log 2 + K / Real.log 2 ^ 2 / (-θ) with hC
  have hC0 : 0 ≤ C := by
    have : 0 < -θ := by linarith
    positivity
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 2] with x hx
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hlx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hlx0 : 0 < Real.log x := by linarith
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), error_eq hx]
  set g : ℝ → ℝ := fun t => h t - E * (t⁻¹ / Real.log t ^ 2) with hg
  have hsplit : ∫ t in Ioi x, h t = (∫ t in Ioi x, g t) + E * (Real.log x)⁻¹ := by
    rw [hg, integral_sub (integrableOn_h hK₀ hx) ((integrableOn_tail hx1).const_mul E),
      integral_const_mul, integral_tail hx1]
    ring
  have hgb : |∫ t in Ioi x, g t| ≤ K / Real.log 2 ^ 2 / (-θ) * x ^ θ := by
    have hdom : IntegrableOn (fun t : ℝ => K / Real.log 2 ^ 2 * t ^ (θ - 1)) (Ioi x) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) hx0).const_mul _
    have hb : ‖∫ t in Ioi x, g t‖ ≤ ∫ t in Ioi x, K / Real.log 2 ^ 2 * t ^ (θ - 1) := by
      refine norm_integral_le_of_norm_le hdom ?_
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
      have ht2 : 2 ≤ t := by linarith [show x < t from ht]
      have ht0 : 0 < t := by linarith
      have hlt : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht2
      have hlt0 : 0 < Real.log t := by linarith
      have hgt : g t = t⁻¹ * (S t - Real.log t - E) / Real.log t ^ 2 := by
        simp only [hg, h]; field_simp
      rw [hgt, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (inv_pos.mpr ht0),
        abs_of_pos (by positivity : 0 < Real.log t ^ 2)]
      have hpow : t⁻¹ * t ^ θ = t ^ (θ - 1) := by
        rw [Real.rpow_sub ht0, Real.rpow_one]; field_simp
      have hsq : Real.log 2 ^ 2 ≤ Real.log t ^ 2 := by nlinarith
      calc t⁻¹ * |S t - Real.log t - E| / Real.log t ^ 2
          ≤ t⁻¹ * (K * t ^ θ) / Real.log 2 ^ 2 :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (hK t ht2) (by positivity))
              (by positivity) hsq
        _ = K / Real.log 2 ^ 2 * t ^ (θ - 1) := by rw [← hpow]; ring
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hx0, Real.norm_eq_abs] at hb
    have e1 : θ - 1 + 1 = θ := by ring
    rw [e1] at hb
    calc |∫ t in Ioi x, g t| ≤ K / Real.log 2 ^ 2 * (-x ^ θ / θ) := hb
      _ = K / Real.log 2 ^ 2 / (-θ) * x ^ θ := by
          have : θ ≠ 0 := hθ0.ne
          field_simp
  have hR := hK x hx
  rw [hsplit]
  have key : (Real.log x)⁻¹ * (S x - Real.log x) - ((∫ t in Ioi x, g t) + E * (Real.log x)⁻¹) =
      (Real.log x)⁻¹ * (S x - Real.log x - E) - ∫ t in Ioi x, g t := by ring
  rw [key]
  have h1 : |(Real.log x)⁻¹ * (S x - Real.log x - E)| ≤ K / Real.log 2 * x ^ θ := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hlx0)]
    calc (Real.log x)⁻¹ * |S x - Real.log x - E| ≤ (Real.log 2)⁻¹ * (K * x ^ θ) :=
          mul_le_mul (inv_anti₀ hl2 hlx) hR (abs_nonneg _) (by positivity)
      _ = K / Real.log 2 * x ^ θ := by ring
  have h2 := abs_sub ((Real.log x)⁻¹ * (S x - Real.log x - E)) (∫ t in Ioi x, g t)
  have h3 : x ^ θ ≤ x ^ (-(1 : ℝ) / 2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hx1.le (by rw [hθ]; linarith)
  have h4 : C * x ^ θ ≤ C * x ^ (-(1 : ℝ) / 2 + ε) := mul_le_mul_of_nonneg_left h3 hC0
  have h5 : C * x ^ θ = K / Real.log 2 * x ^ θ + K / Real.log 2 ^ 2 / (-θ) * x ^ θ := by
    rw [hC]; ring
  linarith

/-! ### The converse: Abel summation back to `θ` -/

/-- `q(n) = 1/n` on primes, `0` otherwise. -/
def q (n : ℕ) : ℝ := if n.Prime then 1 / n else 0

lemma P_eq (t : ℝ) : P t = ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, q k := by
  rw [P, Finset.sum_filter]; rfl

/-- `F(t) = t log t (log log t + B) − t`, a primitive of `(log t + 1)(log log t + B)`. -/
def F (t : ℝ) : ℝ := t * Real.log t * (Real.log (Real.log t) + B) - t

lemma hasDerivAt_F {t : ℝ} (ht : 1 < t) :
    HasDerivAt F ((Real.log t + 1) * (Real.log (Real.log t) + B)) t := by
  have ht0 : t ≠ 0 := by linarith
  have hl : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have h1 := Real.hasDerivAt_mul_log ht0
  have h2 := (((Real.hasDerivAt_log ht0).log hl).add_const B)
  have h3 := (h1.mul h2).sub (hasDerivAt_id t)
  refine h3.congr_deriv ?_
  field_simp
  ring

/-- `θ(x) = x log x P(x) − ∫₂ˣ (log t + 1) P(t) dt`. -/
lemma theta_eq (x : ℝ) :
    Chebyshev.theta x = x * Real.log x * P x - ∫ t in Ioc 2 x, (Real.log t + 1) * P t := by
  have hderiv : ∀ t : ℝ, 0 < t → deriv (fun t : ℝ => t * Real.log t) t = Real.log t + 1 :=
    fun t ht => (Real.hasDerivAt_mul_log ht.ne').deriv
  have hcont : ContinuousOn (fun t : ℝ => Real.log t + 1) (Icc 2 x) := fun t ht => by
    have : t ≠ 0 := by linarith [ht.1]
    exact ContinuousAt.continuousWithinAt (by fun_prop)
  have habel := sum_mul_eq_sub_integral_mul₁ q (f := fun t : ℝ => t * Real.log t)
    (by simp [q]) (by simp [q, Nat.not_prime_one]) x
    (fun t ht => (Real.hasDerivAt_mul_log (by linarith [ht.1])).differentiableAt)
    (hcont.integrableOn_Icc.congr_fun (fun t ht => (hderiv t (by linarith [ht.1])).symm)
      measurableSet_Icc)
  have hlhs : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, (k : ℝ) * Real.log k * q k = Chebyshev.theta x := by
    rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [q]
    split_ifs with hk
    · have : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne_zero
      field_simp
    · simp
  rw [hlhs, ← P_eq] at habel
  rw [habel]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  rw [hderiv t (by linarith [ht.1]), P_eq]

/-- **`∑_{p ≤ x} 1/p = log log x + B + O(x^{−1/2+ε})` for every `ε > 0` implies RH.** -/
theorem riemannHypothesis_of_sum_inv_prime
    (hyp : ∀ ε : ℝ, 0 < ε → (fun x : ℝ => P x - Real.log (Real.log x) - B) =O[atTop]
      fun x : ℝ => x ^ (-(1 : ℝ) / 2 + ε)) : RiemannHypothesis := by
  obtain ⟨B', K₁, hK₁0, hK₁⟩ := MertensSecond.sum_inv_prime_explicit
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- the θ bound for 0 < ε ≤ 1/2
  have key : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∃ C, ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.theta x - x| ≤ C * x ^ ((1 : ℝ) / 2 + ε) := by
    intro ε hε hε'
    set e := ε / 2 with he
    have he0 : 0 < e := by rw [he]; linarith
    set α : ℝ := -(1 : ℝ) / 2 + e with hα
    have hα1 : -1 < α := by rw [hα]; linarith
    obtain ⟨K, hK0, hK⟩ := global_bound (f := fun x => P x - Real.log (Real.log x) - B)
      (M := K₁ / Real.log 2 + |B' - B|) (fun t ht => by
        have h1 : |P t - Real.log (Real.log t) - B'| ≤ K₁ / Real.log t := hK₁ t ht
        have hlt : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht
        have h2 : K₁ / Real.log t ≤ K₁ / Real.log 2 := div_le_div_of_nonneg_left hK₁0 hl2 hlt
        have h3 := abs_add_le (P t - Real.log (Real.log t) - B') (B' - B)
        have e1 : P t - Real.log (Real.log t) - B' + (B' - B) = P t - Real.log (Real.log t) - B := by
          ring
        rw [e1] at h3
        exact h3.trans (by linarith)) (hyp e he0)
    rw [← hα] at hK
    refine ⟨K / e + 2 * K * (1 / e + 1) + |F 2|, fun x hx => ?_⟩
    have hx0 : 0 < x := by linarith
    have hx1 : (1 : ℝ) ≤ x := by linarith
    have hlx0 : 0 < Real.log x := Real.log_pos (by linarith)
    have hlog : Real.log x ≤ x ^ e / e := Real.log_le_rpow_div hx0.le he0
    have hxe : 1 ≤ x ^ e := Real.one_le_rpow hx1 he0.le
    have hpow : x ^ (1 + α) * x ^ e = x ^ ((1 : ℝ) / 2 + ε) := by
      rw [← Real.rpow_add hx0]; congr 1; rw [hα, he]; ring
    have hxa : 1 ≤ x ^ (1 + α) := Real.one_le_rpow hx1 (by linarith)
    have hxε : 1 ≤ x ^ ((1 : ℝ) / 2 + ε) := Real.one_le_rpow hx1 (by linarith)
    -- integrability
    have hcont : ContinuousOn (fun t : ℝ => Real.log t + 1) (Icc 2 x) := fun t ht => by
      have : t ≠ 0 := by linarith [ht.1]
      exact ContinuousAt.continuousWithinAt (by fun_prop)
    have hIP : IntegrableOn (fun t => (Real.log t + 1) * P t) (Ioc 2 x) := by
      have := integrableOn_mul_sum_Icc q (m := 0) (by norm_num : (0 : ℝ) ≤ 2) hcont.integrableOn_Icc
      refine (this.mono_set Ioc_subset_Icc_self).congr_fun (fun t _ => ?_) measurableSet_Ioc
      simp only [P_eq]
    have hcontQ : ContinuousOn (fun t : ℝ => (Real.log t + 1) * (Real.log (Real.log t) + B))
        (Icc 2 x) := fun t ht => by
      have : t ≠ 0 := by linarith [ht.1]
      have : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      exact ContinuousAt.continuousWithinAt (by fun_prop)
    have hIQ : IntegrableOn (fun t : ℝ => (Real.log t + 1) * (Real.log (Real.log t) + B))
        (Ioc 2 x) := hcontQ.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hQ : ∫ t in Ioc 2 x, (Real.log t + 1) * (Real.log (Real.log t) + B) = F x - F 2 := by
      rw [← intervalIntegral.integral_of_le hx]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => ?_) ?_
      · rw [Set.uIcc_of_le hx] at ht
        exact hasDerivAt_F (by linarith [ht.1])
      · exact (hcontQ.mono (by rw [Set.uIcc_of_le hx])).intervalIntegrable
    set J := ∫ t in Ioc 2 x, (Real.log t + 1) * (P t - Real.log (Real.log t) - B) with hJ
    have hJeq : J = (∫ t in Ioc 2 x, (Real.log t + 1) * P t) - (F x - F 2) := by
      rw [hJ, ← hQ, ← integral_sub hIP hIQ]
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
      ring
    have hθx : Chebyshev.theta x - x =
        x * Real.log x * (P x - Real.log (Real.log x) - B) - J + F 2 := by
      rw [theta_eq x, hJeq, F]; ring
    -- the bound on J
    have hJb : |J| ≤ (Real.log x + 1) * K * (x ^ (α + 1) / (α + 1)) := by
      have hdom : IntegrableOn (fun t : ℝ => (Real.log x + 1) * K * t ^ α) (Ioc 2 x) := by
        refine (ContinuousOn.integrableOn_Icc (fun t ht => ?_)).mono_set Ioc_subset_Icc_self
        have : 0 < t := by linarith [ht.1]
        exact (continuousAt_const.mul
          (Real.continuousAt_rpow_const _ _ (Or.inl this.ne'))).continuousWithinAt
      have hb : ‖J‖ ≤ ∫ t in Ioc 2 x, (Real.log x + 1) * K * t ^ α := by
        refine norm_integral_le_of_norm_le hdom ?_
        refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
        have ht2 : 2 ≤ t := by linarith [ht.1]
        have hlt : Real.log t ≤ Real.log x := Real.log_le_log (by linarith) ht.2
        have hlt0 : 0 < Real.log t := Real.log_pos (by linarith)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith : 0 < Real.log t + 1)]
        calc (Real.log t + 1) * |P t - Real.log (Real.log t) - B| ≤ (Real.log x + 1) * (K * t ^ α) :=
              mul_le_mul (by linarith) (hK t ht2) (abs_nonneg _) (by linarith)
          _ = (Real.log x + 1) * K * t ^ α := by ring
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hx,
        integral_rpow (Or.inl hα1), Real.norm_eq_abs] at hb
      refine hb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have : 0 < α + 1 := by linarith
      have : 0 ≤ (2 : ℝ) ^ (α + 1) := by positivity
      rw [div_le_div_iff_of_pos_right (by linarith)]
      linarith
    have hRx : |x * Real.log x * (P x - Real.log (Real.log x) - B)| ≤
        x * Real.log x * (K * x ^ α) := by
      rw [abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left (hK x hx) (by positivity)
    have hxα : x * x ^ α = x ^ (1 + α) := by
      rw [Real.rpow_add hx0 1 α, Real.rpow_one]
    rw [hθx]
    have t1 : x * Real.log x * (K * x ^ α) ≤ K / e * x ^ ((1 : ℝ) / 2 + ε) := by
      calc x * Real.log x * (K * x ^ α) = K * x ^ (1 + α) * Real.log x := by rw [← hxα]; ring
        _ ≤ K * x ^ (1 + α) * (x ^ e / e) :=
            mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = K / e * (x ^ (1 + α) * x ^ e) := by ring
        _ = K / e * x ^ ((1 : ℝ) / 2 + ε) := by rw [hpow]
    have t2 : (Real.log x + 1) * K * (x ^ (α + 1) / (α + 1)) ≤
        2 * K * (1 / e + 1) * x ^ ((1 : ℝ) / 2 + ε) := by
      have hα2 : 1 / 2 ≤ α + 1 := by rw [hα]; linarith
      have hinv : x ^ (α + 1) / (α + 1) ≤ 2 * x ^ (1 + α) := by
        rw [add_comm α 1, div_le_iff₀ (by linarith)]
        nlinarith
      have hl1 : Real.log x + 1 ≤ (1 / e + 1) * x ^ e := by
        have : x ^ e / e = 1 / e * x ^ e := by ring
        nlinarith
      calc (Real.log x + 1) * K * (x ^ (α + 1) / (α + 1))
          ≤ ((1 / e + 1) * x ^ e) * K * (2 * x ^ (1 + α)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hl1 hK0) hinv (by positivity) (by positivity)
        _ = 2 * K * (1 / e + 1) * (x ^ (1 + α) * x ^ e) := by ring
        _ = 2 * K * (1 / e + 1) * x ^ ((1 : ℝ) / 2 + ε) := by rw [hpow]
    have t3 : |F 2| ≤ |F 2| * x ^ ((1 : ℝ) / 2 + ε) := le_mul_of_one_le_right (abs_nonneg _) hxε
    have i1 := abs_add_le (x * Real.log x * (P x - Real.log (Real.log x) - B) - J) (F 2)
    have i2 := abs_sub (x * Real.log x * (P x - Real.log (Real.log x) - B)) J
    have e2 : (K / e + 2 * K * (1 / e + 1) + |F 2|) * x ^ ((1 : ℝ) / 2 + ε) =
        K / e * x ^ ((1 : ℝ) / 2 + ε) + 2 * K * (1 / e + 1) * x ^ ((1 : ℝ) / 2 + ε) +
          |F 2| * x ^ ((1 : ℝ) / 2 + ε) := by ring
    linarith
  refine PiCriterion.riemannHypothesis_iff_theta_bound.2 fun ε hε => ?_
  set ε' := min ε (1 / 2) with hε'
  obtain ⟨C, hC⟩ := key ε' (lt_min hε (by norm_num)) (min_le_right _ _)
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 2] with x hx
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  refine (hC x hx).trans ?_
  have hC0 : 0 ≤ C := by
    have := (abs_nonneg _).trans (hC x hx)
    exact nonneg_of_mul_nonneg_left this (by positivity)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [min_le_left ε (1 / 2)])) hC0

/-- **RH ⇔ `∑_{p ≤ x} 1/p = log log x + B + O(x^{−1/2+ε})` for every `ε > 0`**, with Mertens'
constant `B = 1 − log log 2 + ∫₂^∞ (S(t) − log t)/(t log² t) dt`, `S(t) = ∑_{p ≤ t} log p/p`. -/
theorem riemannHypothesis_iff_sum_inv_prime :
    RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε →
      (fun x : ℝ => P x - Real.log (Real.log x) - B) =O[atTop]
        fun x : ℝ => x ^ (-(1 : ℝ) / 2 + ε) :=
  ⟨fun hRH _ hε => sum_inv_prime_of_riemannHypothesis hRH hε, riemannHypothesis_of_sum_inv_prime⟩

end LeanClassics.MertensSecondRH
