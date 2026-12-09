/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/PiCriterion.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
The prime-counting forms of the ψ criterion. Under RH, θ(x) = x + O(x^{1/2+ε}) and
π(x) = Li(x) + O(x^{1/2+ε}) for every ε > 0, with Li(x) = ∫₂ˣ dt/log t; conversely either bound for
every ε > 0 implies RH.

Proof. ψ − θ = O(√x) (Mathlib's `Chebyshev.isBigO_psi_sub_theta_sqrt`) moves the bound between ψ and
θ, and `VonKoch.riemannHypothesis_iff_psi_bound` does the rest for θ. For π, Mathlib's Abel summation
formulas
  π(x) = θ(x)/log x + ∫₂ˣ θ(t)/(t log²t) dt,   θ(x) = π(x) log x − ∫₂ˣ π(t)/t dt
have exact analogues for t ↦ t and Li, obtained by the fundamental theorem of calculus:
  Li(x) = x/log x − 2/log 2 + ∫₂ˣ dt/log²t,   Li(x) log x − ∫₂ˣ Li(t)/t dt = x − 2.
Subtracting, π − Li is expressed through θ(t) − t and θ − x through π − Li, and
∫₂ˣ t^{r−1} dt ≤ x^r/r bounds the integrals.
-/
import LeanClassics.VonKoch

open Filter Asymptotics MeasureTheory Set Real

noncomputable section

namespace LeanClassics.PiCriterion

/-! ### θ -/

lemma sqrt_isBigO {ε : ℝ} (hε : 0 ≤ ε) :
    (fun x : ℝ => √x) =O[atTop] fun x : ℝ => x ^ ((1 : ℝ) / 2 + ε) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
    one_mul, Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)

/-- Under RH, `θ(x) = x + O(x^{1/2+ε})` for every `ε > 0`. -/
theorem theta_bound_of_riemannHypothesis (hRH : RiemannHypothesis) :
    ∀ ε > 0, (fun x : ℝ => Chebyshev.theta x - x) =O[atTop] fun x : ℝ => x ^ ((1 : ℝ) / 2 + ε) := by
  intro ε hε
  have h := (VonKoch.psi_bound_of_riemannHypothesis hRH ε hε).sub
    (Chebyshev.isBigO_psi_sub_theta_sqrt.trans (sqrt_isBigO hε.le))
  refine h.congr_left fun x => ?_
  simp only [Pi.sub_apply]; ring

/-- `θ(x) = x + O(x^{1/2+ε})` for every `ε > 0` implies RH. -/
theorem riemannHypothesis_of_theta_bound (h : ∀ ε > 0, (fun x : ℝ => Chebyshev.theta x - x) =O[atTop]
    fun x : ℝ => x ^ ((1 : ℝ) / 2 + ε)) : RiemannHypothesis := by
  refine Psi.riemannHypothesis_of_psi_bound fun ε hε => ?_
  have := (h ε hε).add (Chebyshev.isBigO_psi_sub_theta_sqrt.trans (sqrt_isBigO hε.le))
  refine this.congr_left fun x => ?_
  simp only [Pi.sub_apply]; ring

/-- **RH ⇔ `θ(x) = x + O(x^{1/2+ε})` for every `ε > 0`.** -/
theorem riemannHypothesis_iff_theta_bound :
    RiemannHypothesis ↔ ∀ ε > 0, (fun x : ℝ => Chebyshev.theta x - x) =O[atTop]
      fun x : ℝ => x ^ ((1 : ℝ) / 2 + ε) :=
  ⟨theta_bound_of_riemannHypothesis, riemannHypothesis_of_theta_bound⟩

/-! ### Generic bounds -/

lemma global_bound {f : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r) (hf : f =O[atTop] fun x : ℝ => x ^ r)
    (hb : ∀ T, ∃ B, ∀ t ∈ Icc (2 : ℝ) T, |f t| ≤ B) :
    ∃ C, 0 ≤ C ∧ ∀ t, 2 ≤ t → |f t| ≤ C * t ^ r := by
  obtain ⟨C, hC⟩ := hf.bound
  obtain ⟨T, hT⟩ := eventually_atTop.mp hC
  obtain ⟨B, hB⟩ := hb T
  have hM0 : 0 ≤ max (max C B) 0 := le_max_right _ _
  refine ⟨max (max C B) 0, hM0, fun t ht => ?_⟩
  have h1 : 1 ≤ t ^ r := Real.one_le_rpow (by linarith) hr
  rcases le_or_gt T t with h | h
  · have := hT t h
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at this
    exact this.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
      (by linarith))
  · calc |f t| ≤ B := hB t ⟨ht, h.le⟩
      _ ≤ max (max C B) 0 := (le_max_right C B).trans (le_max_left _ _)
      _ ≤ max (max C B) 0 * t ^ r := le_mul_of_one_le_right hM0 h1

lemma integral_bound {g : ℝ → ℝ} {C r x : ℝ} (hr : -1 < r) (hC : 0 ≤ C) (hx : 2 ≤ x)
    (hg : IntervalIntegrable g volume 2 x) (hb : ∀ t ∈ Icc (2 : ℝ) x, |g t| ≤ C * t ^ r) :
    |∫ t in (2 : ℝ)..x, g t| ≤ C / (r + 1) * x ^ (r + 1) := by
  have hint : IntervalIntegrable (fun t : ℝ => C * t ^ r) volume 2 x :=
    (intervalIntegral.intervalIntegrable_rpow' hr).const_mul C
  have hr1 : 0 < r + 1 := by linarith
  have h2 : 0 ≤ (2 : ℝ) ^ (r + 1) := by positivity
  calc |∫ t in (2 : ℝ)..x, g t| ≤ ∫ t in (2 : ℝ)..x, |g t| :=
        intervalIntegral.abs_integral_le_integral_abs (by linarith)
    _ ≤ ∫ t in (2 : ℝ)..x, C * t ^ r :=
        intervalIntegral.integral_mono_on (by linarith) hg.abs hint hb
    _ = C * ((x ^ (r + 1) - 2 ^ (r + 1)) / (r + 1)) := by
        rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hr)]
    _ ≤ C / (r + 1) * x ^ (r + 1) := by
        rw [mul_div_assoc', div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (by nlinarith) hr1.le

/-! ### Li -/

lemma one_lt_of_mem_uIcc {a b t : ℝ} (ha : 1 < a) (hb : 1 < b) (ht : t ∈ uIcc a b) : 1 < t :=
  lt_of_lt_of_le (lt_min ha hb) ht.1

lemma continuousAt_inv_log {t : ℝ} (ht : 1 < t) : ContinuousAt (fun t : ℝ => 1 / Real.log t) t :=
  continuousAt_const.div (Real.continuousAt_log (by linarith)) (Real.log_pos ht).ne'

lemma continuousOn_inv_log {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    ContinuousOn (fun t : ℝ => 1 / Real.log t) (uIcc a b) := fun _ ht =>
  (continuousAt_inv_log (one_lt_of_mem_uIcc ha hb ht)).continuousWithinAt

lemma intervalIntegrable_inv_log {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    IntervalIntegrable (fun t : ℝ => 1 / Real.log t) volume a b :=
  (continuousOn_inv_log ha hb).intervalIntegrable

lemma Li_eq {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in (2 : ℝ)..x, 1 / Real.log t
      = x / Real.log x - 2 / Real.log 2 + ∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2 := by
  have hd : ∀ t ∈ uIcc (2 : ℝ) x, HasDerivAt (fun t => t / Real.log t)
      (1 / Real.log t - 1 / Real.log t ^ 2) t := by
    intro t ht
    have ht1 := one_lt_of_mem_uIcc (by norm_num) (by linarith) ht
    have hl := (Real.log_pos ht1).ne'
    have := (hasDerivAt_id t).div (Real.hasDerivAt_log (by linarith)) hl
    refine this.congr_deriv ?_
    field_simp
    rw [id_eq]
    ring
  have hi1 := intervalIntegrable_inv_log (a := 2) (b := x) (by norm_num) (by linarith)
  have hi2 := Chebyshev.intervalIntegrable_one_div_log_sq (a := 2) (b := x) (by norm_num) (by linarith)
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi1.sub hi2)
  rw [intervalIntegral.integral_sub hi1 hi2] at this
  linarith

lemma hasDerivAt_Li {b : ℝ} (hb : 1 < b) :
    HasDerivAt (fun x => ∫ t in (2 : ℝ)..x, 1 / Real.log t) (1 / Real.log b) b :=
  intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_inv_log (by norm_num) hb)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi
      (fun _ ht => (continuousAt_inv_log ht).continuousWithinAt) b hb)
    (continuousAt_inv_log hb)

lemma Li_log_eq {x : ℝ} (hx : 2 ≤ x) :
    (∫ t in (2 : ℝ)..x, 1 / Real.log t) * Real.log x
      - ∫ t in (2 : ℝ)..x, (∫ u in (2 : ℝ)..t, 1 / Real.log u) / t = x - 2 := by
  set L := fun x => ∫ t in (2 : ℝ)..x, 1 / Real.log t with hL
  have hd : ∀ t ∈ uIcc (2 : ℝ) x, HasDerivAt (fun t => L t * Real.log t) (1 + L t / t) t := by
    intro t ht
    have ht1 := one_lt_of_mem_uIcc (by norm_num) (by linarith) ht
    have hl := (Real.log_pos ht1).ne'
    have := (hasDerivAt_Li ht1).mul (Real.hasDerivAt_log (by linarith))
    exact this.congr_deriv (by rw [one_div_mul_cancel hl, div_eq_mul_inv])
  have hc : ContinuousOn (fun t => L t / t) (uIcc (2 : ℝ) x) := fun t ht => by
    have ht1 := one_lt_of_mem_uIcc (by norm_num) (by linarith) ht
    exact ((hasDerivAt_Li ht1).continuousAt.div continuousAt_id (ne_of_gt (by linarith : (0 : ℝ) < t))).continuousWithinAt
  have hi := hc.intervalIntegrable (μ := volume)
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (intervalIntegrable_const.add hi)
  rw [intervalIntegral.integral_add intervalIntegrable_const hi, intervalIntegral.integral_const,
    smul_eq_mul, mul_one] at this
  have h2 : L 2 = 0 := intervalIntegral.integral_same
  rw [h2, zero_mul, sub_zero] at this
  simp only [hL] at this ⊢
  linarith

/-! ### π -/

lemma norm_rpow (x r : ℝ) (hx : 0 ≤ x) : ‖x ^ r‖ = x ^ r :=
  Real.norm_of_nonneg (Real.rpow_nonneg hx _)

lemma abs_add3_le (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| :=
  (abs_add_le _ _).trans (by linarith [abs_add_le a b])

lemma abs_sub3_le (a b c : ℝ) : |a - b - c| ≤ |a| + |b| + |c| := by
  have := abs_add3_le a (-b) (-c); rwa [abs_neg, abs_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at this

/-- Under RH, `π(x) = Li(x) + O(x^{1/2+ε})` for every `ε > 0`, `Li(x) = ∫₂ˣ dt/log t`. -/
theorem primeCounting_bound_of_riemannHypothesis (hRH : RiemannHypothesis) :
    ∀ ε > 0, (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t)
      =O[atTop] fun x : ℝ => x ^ ((1 : ℝ) / 2 + ε) := by
  intro ε hε
  set r := (1 : ℝ) / 2 + ε with hr
  have hr0 : 0 < r := by positivity
  obtain ⟨C, hC0, hC⟩ := global_bound (f := fun x => Chebyshev.theta x - x) hr0.le
    (theta_bound_of_riemannHypothesis hRH ε hε) (fun T => ⟨Chebyshev.theta T + T, fun t ht => by
      have h1 := Chebyshev.theta_mono ht.2
      have h2 := Chebyshev.theta_nonneg t
      have h3 := Chebyshev.theta_nonneg T
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]⟩)
  set l2 := Real.log 2 with hl2
  have hl20 : 0 < l2 := Real.log_pos (by norm_num)
  refine IsBigO.of_bound (C / l2 + C / l2 ^ 2 / r + 2 / l2) ?_
  filter_upwards [eventually_ge_atTop 2] with x hx
  rw [Real.norm_eq_abs, norm_rpow x r (by linarith)]
  have hx0 : 0 < x := by linarith
  have hxr : 1 ≤ x ^ r := Real.one_le_rpow (by linarith) hr0.le
  have hlx : l2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hθi : IntervalIntegrable (fun t => Chebyshev.theta t / (t * Real.log t ^ 2)) volume 2 x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr
      (Chebyshev.integrableOn_theta_div_id_mul_log_sq x)
  have hi2 := Chebyshev.intervalIntegrable_one_div_log_sq (a := 2) (b := x) (by norm_num) (by linarith)
  have hid : (Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t
      = (Chebyshev.theta x - x) / Real.log x
        + (∫ t in (2 : ℝ)..x, (Chebyshev.theta t / (t * Real.log t ^ 2) - 1 / Real.log t ^ 2))
        + 2 / l2 := by
    rw [Chebyshev.primeCounting_eq_theta_div_log_add_integral hx, Li_eq hx,
      intervalIntegral.integral_sub hθi hi2, sub_div]
    ring
  rw [hid]
  refine (abs_add3_le _ _ _).trans ?_
  have hA : |(Chebyshev.theta x - x) / Real.log x| ≤ C / l2 * x ^ r := by
    rw [abs_div, abs_of_pos (hl20.trans_le hlx)]
    calc |Chebyshev.theta x - x| / Real.log x ≤ C * x ^ r / l2 :=
          div_le_div₀ (by positivity) (hC x hx) hl20 hlx
      _ = C / l2 * x ^ r := by ring
  have hB : |∫ t in (2 : ℝ)..x, (Chebyshev.theta t / (t * Real.log t ^ 2) - 1 / Real.log t ^ 2)|
      ≤ C / l2 ^ 2 / r * x ^ r := by
    have := integral_bound (C := C / l2 ^ 2) (r := r - 1) (by linarith) (by positivity) hx
      (hθi.sub hi2) (fun t ht => by
        have ht0 : 0 < t := by linarith [ht.1]
        have hlt : l2 ≤ Real.log t := Real.log_le_log (by norm_num) ht.1
        have hlt0 : 0 < Real.log t := hl20.trans_le hlt
        have e : Chebyshev.theta t / (t * Real.log t ^ 2) - 1 / Real.log t ^ 2
            = (Chebyshev.theta t - t) / (t * Real.log t ^ 2) := by field_simp
        rw [e, abs_div, abs_of_pos (show 0 < t * Real.log t ^ 2 by positivity),
          Real.rpow_sub_one ht0.ne']
        calc |Chebyshev.theta t - t| / (t * Real.log t ^ 2) ≤ C * t ^ r / (t * l2 ^ 2) :=
              div_le_div₀ (by positivity) (hC t ht.1) (by positivity)
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl20.le hlt 2) ht0.le)
          _ = C / l2 ^ 2 * (t ^ r / t) := by field_simp)
    rwa [sub_add_cancel] at this
  have hC2 : |2 / l2| ≤ 2 / l2 * x ^ r := by
    rw [abs_of_pos (by positivity)]; exact le_mul_of_one_le_right (by positivity) hxr
  have e : (C / l2 + C / l2 ^ 2 / r + 2 / l2) * x ^ r
      = C / l2 * x ^ r + C / l2 ^ 2 / r * x ^ r + 2 / l2 * x ^ r := by ring
  rw [e]; linarith

lemma monotone_primeCounting_floor : Monotone fun t : ℝ => (Nat.primeCounting ⌊t⌋₊ : ℝ) :=
  fun _ _ hab => Nat.cast_le.mpr (Nat.monotone_primeCounting (Nat.floor_mono hab))

lemma Li_nonneg {t : ℝ} (ht : 2 ≤ t) : 0 ≤ ∫ u in (2 : ℝ)..t, 1 / Real.log u :=
  intervalIntegral.integral_nonneg ht fun u hu =>
    one_div_nonneg.mpr (Real.log_nonneg (by linarith [hu.1]))

lemma Li_mono {t T : ℝ} (ht : 2 ≤ t) (htT : t ≤ T) :
    ∫ u in (2 : ℝ)..t, 1 / Real.log u ≤ ∫ u in (2 : ℝ)..T, 1 / Real.log u := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_inv_log (a := 2) (b := t) (by norm_num) (by linarith))
    (intervalIntegrable_inv_log (a := t) (b := T) (by linarith) (by linarith))]
  have : 0 ≤ ∫ u in t..T, 1 / Real.log u := intervalIntegral.integral_nonneg htT fun u hu =>
    one_div_nonneg.mpr (Real.log_nonneg (by linarith [hu.1]))
  linarith

/-- `π(x) = Li(x) + O(x^{1/2+ε})` for every `ε > 0` implies RH. -/
theorem riemannHypothesis_of_primeCounting_bound
    (h : ∀ ε > 0, (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t)
      =O[atTop] fun x : ℝ => x ^ ((1 : ℝ) / 2 + ε)) : RiemannHypothesis := by
  refine riemannHypothesis_of_theta_bound fun ε hε => ?_
  set δ := ε / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  set r := (1 : ℝ) / 2 + δ with hr
  have hr0 : 0 < r := by positivity
  set Li := fun x : ℝ => ∫ t in (2 : ℝ)..x, 1 / Real.log t with hLi
  obtain ⟨C, hC0, hC⟩ := global_bound (f := fun x => (Nat.primeCounting ⌊x⌋₊ : ℝ) - Li x) hr0.le
    (h δ hδ0) (fun T => ⟨(Nat.primeCounting ⌊T⌋₊ : ℝ) + Li T, fun t ht => by
      have h1 := monotone_primeCounting_floor ht.2
      have h2 : (0 : ℝ) ≤ Nat.primeCounting ⌊t⌋₊ := Nat.cast_nonneg _
      have h3 := Li_nonneg ht.1
      have h4 := Li_mono ht.1 ht.2
      simp only [hLi] at h1 h2 h3 h4 ⊢
      rw [abs_le]; constructor <;> linarith⟩)
  refine IsBigO.of_bound (C / δ + C / r + 2) ?_
  filter_upwards [eventually_ge_atTop 2] with x hx
  rw [Real.norm_eq_abs, norm_rpow x _ (by linarith)]
  have hx0 : 0 < x := by linarith
  have hxe : 1 ≤ x ^ ((1 : ℝ) / 2 + ε) := Real.one_le_rpow (by linarith) (by positivity)
  have hsplit : x ^ ((1 : ℝ) / 2 + ε) = x ^ r * x ^ δ := by
    rw [← Real.rpow_add hx0]; congr 1; rw [hr, hδ]; ring
  have hπi : IntervalIntegrable (fun t : ℝ => (Nat.primeCounting ⌊t⌋₊ : ℝ) / t) volume 2 x := by
    have := monotone_primeCounting_floor.intervalIntegrable (a := 2) (b := x) (μ := volume)
      |>.mul_continuousOn (g := fun t : ℝ => t⁻¹) (continuousOn_inv₀.mono fun t ht =>
        ne_of_gt (lt_of_lt_of_le (by norm_num) ((le_min (le_refl 2) hx).trans ht.1)))
    simpa only [div_eq_mul_inv] using this
  have hLii : IntervalIntegrable (fun t : ℝ => Li t / t) volume 2 x := by
    refine ContinuousOn.intervalIntegrable fun t ht => ?_
    have ht1 := one_lt_of_mem_uIcc (by norm_num) (by linarith) ht
    exact ((hasDerivAt_Li ht1).continuousAt.div continuousAt_id
      (ne_of_gt (by linarith : (0 : ℝ) < t))).continuousWithinAt
  have hid : Chebyshev.theta x - x
      = ((Nat.primeCounting ⌊x⌋₊ : ℝ) - Li x) * Real.log x
        - (∫ t in (2 : ℝ)..x, ((Nat.primeCounting ⌊t⌋₊ : ℝ) / t - Li t / t)) - 2 := by
    have hL := Li_log_eq hx
    rw [Chebyshev.theta_eq_primeCounting_mul_log_sub_integral hx,
      intervalIntegral.integral_sub hπi hLii]
    simp only [hLi] at hL ⊢
    linarith
  rw [hid]
  refine (abs_sub3_le _ _ _).trans ?_
  have hA : |((Nat.primeCounting ⌊x⌋₊ : ℝ) - Li x) * Real.log x|
      ≤ C / δ * x ^ ((1 : ℝ) / 2 + ε) := by
    have hlog := Real.log_le_rpow_div hx0.le hδ0
    have hl0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    rw [abs_mul, abs_of_nonneg hl0, hsplit]
    calc |(Nat.primeCounting ⌊x⌋₊ : ℝ) - Li x| * Real.log x ≤ C * x ^ r * (x ^ δ / δ) :=
          mul_le_mul (hC x hx) hlog hl0 (by positivity)
      _ = C / δ * (x ^ r * x ^ δ) := by ring
  have hB : |∫ t in (2 : ℝ)..x, ((Nat.primeCounting ⌊t⌋₊ : ℝ) / t - Li t / t)|
      ≤ C / r * x ^ ((1 : ℝ) / 2 + ε) := by
    have := integral_bound (C := C) (r := r - 1) (by linarith) hC0 hx (hπi.sub hLii) (fun t ht => by
        have ht0 : 0 < t := by linarith [ht.1]
        rw [← sub_div, abs_div, abs_of_pos ht0, Real.rpow_sub_one ht0.ne', mul_div_assoc']
        exact div_le_div_of_nonneg_right (hC t ht.1) ht0.le)
    rw [sub_add_cancel] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by rw [hr, hδ]; linarith)
  have h2 : |(2 : ℝ)| ≤ 2 * x ^ ((1 : ℝ) / 2 + ε) := by
    rw [abs_of_pos (by norm_num)]; linarith
  have e : (C / δ + C / r + 2) * x ^ ((1 : ℝ) / 2 + ε)
      = C / δ * x ^ ((1 : ℝ) / 2 + ε) + C / r * x ^ ((1 : ℝ) / 2 + ε)
        + 2 * x ^ ((1 : ℝ) / 2 + ε) := by ring
  rw [e]; linarith

/-- **RH ⇔ `π(x) = Li(x) + O(x^{1/2+ε})` for every `ε > 0`**, with `Li(x) = ∫₂ˣ dt/log t`. -/
theorem riemannHypothesis_iff_primeCounting_bound :
    RiemannHypothesis ↔ ∀ ε > 0,
      (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t)
        =O[atTop] fun x : ℝ => x ^ ((1 : ℝ) / 2 + ε) :=
  ⟨primeCounting_bound_of_riemannHypothesis, riemannHypothesis_of_primeCounting_bound⟩

end LeanClassics.PiCriterion
