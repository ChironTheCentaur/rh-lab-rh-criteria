/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/PNT.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
The prime number theorem with de la Vallée Poussin-type error, in the forms the RH map cites.

zeta23 vendors PNT+'s `MediumPNT` (ψ(x) − x = O(x·exp(−c (log x)^{1/10})), sorry-free; it shows only
the three standard axioms). From it:
* θ(x) − x = O(x·exp(−c (log x)^{1/10})), since ψ − θ = O(√x) (Mathlib);
* π(x) − Li(x) = O(x·exp(−c (log x)^{1/10})) with Li(x) = ∫₂ˣ dt/log t, by Abel summation
  (Mathlib's `primeCounting_eq_theta_div_log_add_integral`) and splitting ∫₂ˣ at √x;
* ψ(x) ~ x, θ(x) ~ x, π(x) ~ x/log x, and p_n ~ n log n.
-/
import LeanClassics.PiCriterion
import Zeta23.FromPNTPlus.MediumPNT

open Real Filter Asymptotics MeasureTheory Set Topology

noncomputable section

namespace LeanClassics.PNT

/-- `exp(−c (log t)^{1/10})`. -/
def f (c t : ℝ) : ℝ := Real.exp (-c * Real.log t ^ ((1 : ℝ) / 10))

lemma f_pos (c t : ℝ) : 0 < f c t := Real.exp_pos _

lemma f_le_one {c t : ℝ} (hc : 0 ≤ c) (ht : 1 ≤ t) : f c t ≤ 1 := by
  rw [f, Real.exp_le_one_iff]
  have := Real.rpow_nonneg (Real.log_nonneg ht) ((1 : ℝ) / 10)
  nlinarith

lemma f_anti {c s t : ℝ} (hc : 0 ≤ c) (hs : 1 ≤ s) (hst : s ≤ t) : f c t ≤ f c s := by
  rw [f, f, Real.exp_le_exp]
  have := Real.rpow_le_rpow (Real.log_nonneg hs) (Real.log_le_log (by linarith) hst)
    (by norm_num : (0 : ℝ) ≤ 1 / 10)
  nlinarith

lemma f_mono_c {c c' t : ℝ} (hcc : c' ≤ c) (ht : 1 ≤ t) : f c t ≤ f c' t := by
  rw [f, f, Real.exp_le_exp]
  have := Real.rpow_nonneg (Real.log_nonneg ht) ((1 : ℝ) / 10)
  nlinarith

lemma f_sqrt {c x : ℝ} (hc : 0 ≤ c) (hx : 1 ≤ x) : f c (√x) ≤ f (c / 2) x := by
  rw [f, f, Real.exp_le_exp, Real.log_sqrt (by linarith)]
  have hL := Real.log_nonneg hx
  rw [Real.div_rpow hL (by norm_num)]
  have h2 : (2 : ℝ) ^ ((1 : ℝ) / 10) ≤ 2 := by
    calc (2 : ℝ) ^ ((1 : ℝ) / 10) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have h0 : 0 < (2 : ℝ) ^ ((1 : ℝ) / 10) := by positivity
  have hr := Real.rpow_nonneg hL ((1 : ℝ) / 10)
  have : Real.log x ^ ((1 : ℝ) / 10) / 2 ≤ Real.log x ^ ((1 : ℝ) / 10) / (2 : ℝ) ^ ((1 : ℝ) / 10) :=
    div_le_div_of_nonneg_left hr h0 h2
  have e : -(c / 2) * Real.log x ^ ((1 : ℝ) / 10) = -c * (Real.log x ^ ((1 : ℝ) / 10) / 2) := by ring
  rw [e]
  nlinarith

/-- `√x ≤ x·exp(−c (log x)^{1/10})` for large `x`. -/
lemma eventually_sqrt_le (c : ℝ) : ∀ᶠ x in atTop, √x ≤ x * f c x := by
  have h9 : Tendsto (fun x => Real.log x ^ ((9 : ℝ) / 10)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp Real.tendsto_log_atTop
  filter_upwards [h9.eventually_ge_atTop (2 * |c|), eventually_ge_atTop 1] with x h hx
  have hx0 : 0 < x := by linarith
  set L := Real.log x with hLd
  have hL : 0 ≤ L := Real.log_nonneg hx
  have hsplit : L = L ^ ((1 : ℝ) / 10) * L ^ ((9 : ℝ) / 10) := by
    rw [← Real.rpow_add' hL (by norm_num)]; norm_num
  have hr := Real.rpow_nonneg hL ((1 : ℝ) / 10)
  have hcL : c * L ^ ((1 : ℝ) / 10) ≤ L / 2 := by
    have h1 : c * L ^ ((1 : ℝ) / 10) ≤ |c| * L ^ ((1 : ℝ) / 10) :=
      mul_le_mul_of_nonneg_right (le_abs_self c) hr
    have h2 : 2 * |c| * L ^ ((1 : ℝ) / 10) ≤ L ^ ((9 : ℝ) / 10) * L ^ ((1 : ℝ) / 10) :=
      mul_le_mul_of_nonneg_right h hr
    nlinarith
  have hs : √x = Real.exp (L / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx0, hLd]; ring_nf
  have hxf : x * f c x = Real.exp (L - c * L ^ ((1 : ℝ) / 10)) := by
    rw [f, Real.exp_sub, hLd, Real.exp_log hx0, neg_mul, Real.exp_neg, ← div_eq_mul_inv]
  rw [hs, hxf, Real.exp_le_exp]
  linarith

lemma sqrt_isBigO (c : ℝ) : (fun x : ℝ => √x) =O[atTop] fun x => x * f c x := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_sqrt_le c, eventually_ge_atTop 0] with x h hx
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (mul_nonneg hx (f_pos c x).le)]
  linarith

/-- **θ(x) − x = O(x·exp(−c (log x)^{1/10}))** for some `c > 0`. -/
theorem theta_sub_isBigO : ∃ c > 0,
    (fun x : ℝ => Chebyshev.theta x - x) =O[atTop] fun x => x * f c x := by
  obtain ⟨c, hc, h⟩ := MediumPNT
  refine ⟨c, hc, ?_⟩
  have := h.sub (Chebyshev.isBigO_psi_sub_theta_sqrt.trans (sqrt_isBigO c))
  refine this.congr_left fun x => ?_
  simp only [Pi.sub_apply, id]; ring

/-- Splitting `∫₂ˣ` at `√x`. -/
lemma integral_split {g : ℝ → ℝ} {x M m : ℝ} (hx : 4 ≤ x) (hM : 0 ≤ M) (hm : 0 ≤ m)
    (hg : IntervalIntegrable g volume 2 x) (h1 : ∀ t ∈ Icc (2 : ℝ) x, g t ≤ M)
    (h2 : ∀ t ∈ Icc (√x) x, g t ≤ m) :
    ∫ t in (2 : ℝ)..x, g t ≤ M * √x + m * x := by
  have hs2 : 2 ≤ √x := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hx
  have hsx : √x ≤ x := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hga : IntervalIntegrable g volume 2 (√x) :=
    hg.mono_set (by rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]; exact Icc_subset_Icc le_rfl hsx)
  have hgb : IntervalIntegrable g volume (√x) x :=
    hg.mono_set (by rw [uIcc_of_le hsx, uIcc_of_le (by linarith)]; exact Icc_subset_Icc hs2 le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals hga hgb]
  have ha : ∫ t in (2 : ℝ)..√x, g t ≤ ∫ t in (2 : ℝ)..√x, M :=
    intervalIntegral.integral_mono_on hs2 hga intervalIntegrable_const
      fun t ht => h1 t ⟨ht.1, ht.2.trans hsx⟩
  have hb : ∫ t in √x..x, g t ≤ ∫ t in √x..x, m :=
    intervalIntegral.integral_mono_on hsx hgb intervalIntegrable_const h2
  rw [intervalIntegral.integral_const, smul_eq_mul] at ha hb
  have : 0 ≤ √x := Real.sqrt_nonneg x
  nlinarith

lemma theta_global {c : ℝ} (hc : 0 ≤ c)
    (h : (fun x : ℝ => Chebyshev.theta x - x) =O[atTop] fun x => x * f c x) :
    ∃ C, 0 ≤ C ∧ ∀ t, 2 ≤ t → |Chebyshev.theta t - t| ≤ C * (t * f c t) := by
  obtain ⟨C, hC⟩ := h.bound
  obtain ⟨T, hT⟩ := eventually_atTop.mp hC
  set T' := max T 2 with hT'
  set B := Chebyshev.theta T' + T' with hB
  have hB0 : 0 ≤ B := by have := Chebyshev.theta_nonneg T'; have : 2 ≤ T' := le_max_right _ _; linarith
  have hm : 0 < 2 * f c T' := by have := f_pos c T'; positivity
  set D := max (max C (B / (2 * f c T'))) 0 with hD
  have hD0 : 0 ≤ D := le_max_right _ _
  refine ⟨D, hD0, fun t ht => ?_⟩
  have ht0 : 0 < t := by linarith
  have hft := f_pos c t
  rcases le_or_gt T t with h | h
  · have := hT t h
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at this
    exact this.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
      (by positivity))
  · have htT : t ≤ T' := (le_of_lt h).trans (le_max_left _ _)
    have h1 : |Chebyshev.theta t - t| ≤ B := by
      have := Chebyshev.theta_mono htT
      have := Chebyshev.theta_nonneg t
      rw [abs_le]; constructor <;> linarith
    have h2 : 2 * f c T' ≤ t * f c t := by
      have := f_anti hc (by linarith) htT
      nlinarith
    calc |Chebyshev.theta t - t| ≤ B := h1
      _ = B / (2 * f c T') * (2 * f c T') := (div_mul_cancel₀ B hm.ne').symm
      _ ≤ D * (t * f c t) := by
          refine mul_le_mul ((le_max_right C _).trans (le_max_left _ _)) h2 hm.le hD0

lemma intervalIntegrable_f {c x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t => f c t) volume 2 x := by
  refine ContinuousOn.intervalIntegrable fun t ht => ContinuousAt.continuousWithinAt ?_
  rw [uIcc_of_le hx] at ht
  have hl : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
  exact Real.continuous_exp.continuousAt.comp (continuousAt_const.mul
    ((Real.continuousAt_log (by linarith [ht.1])).rpow_const (Or.inl hl.ne')))

/-- **π(x) − Li(x) = O(x·exp(−c (log x)^{1/10}))** for some `c > 0`, `Li(x) = ∫₂ˣ dt/log t`. -/
theorem primeCounting_sub_Li_isBigO : ∃ c > 0,
    (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t)
      =O[atTop] fun x => x * f c x := by
  obtain ⟨c, hc, h⟩ := theta_sub_isBigO
  obtain ⟨C, hC0, hC⟩ := theta_global hc.le h
  refine ⟨c / 2, by positivity, ?_⟩
  set l2 := Real.log 2 with hl2
  have hl20 : 0 < l2 := Real.log_pos (by norm_num)
  refine IsBigO.of_bound (C / l2 + 2 * (C / l2 ^ 2) + 2 / l2) ?_
  filter_upwards [eventually_ge_atTop 4, eventually_sqrt_le (c / 2)] with x hx hsq
  have hx2 : (2 : ℝ) ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hE := f_pos (c / 2) x
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  have hlx : l2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
  have hs1 : 1 ≤ √x := by rw [Real.one_le_sqrt]; linarith
  have hθi : IntervalIntegrable (fun t => Chebyshev.theta t / (t * Real.log t ^ 2)) volume 2 x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx2).mpr
      (Chebyshev.integrableOn_theta_div_id_mul_log_sq x)
  have hi2 := Chebyshev.intervalIntegrable_one_div_log_sq (a := 2) (b := x) (by norm_num) (by linarith)
  have hid : (Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t
      = (Chebyshev.theta x - x) / Real.log x
        + (∫ t in (2 : ℝ)..x, (Chebyshev.theta t / (t * Real.log t ^ 2) - 1 / Real.log t ^ 2))
        + 2 / l2 := by
    rw [Chebyshev.primeCounting_eq_theta_div_log_add_integral hx2, PiCriterion.Li_eq hx2,
      intervalIntegral.integral_sub hθi hi2, sub_div]
    ring
  rw [hid]
  refine (PiCriterion.abs_add3_le _ _ _).trans ?_
  have hA : |(Chebyshev.theta x - x) / Real.log x| ≤ C / l2 * (x * f (c / 2) x) := by
    rw [abs_div, abs_of_pos (hl20.trans_le hlx)]
    have hf := f_mono_c (c := c) (c' := c / 2) (by linarith) (by linarith : (1 : ℝ) ≤ x)
    calc |Chebyshev.theta x - x| / Real.log x ≤ C * (x * f c x) / l2 :=
          div_le_div₀ (mul_nonneg hC0 (mul_nonneg hx0.le (f_pos c x).le)) (hC x hx2) hl20 hlx
      _ ≤ C * (x * f (c / 2) x) / l2 := by gcongr
      _ = C / l2 * (x * f (c / 2) x) := by ring
  have hB : |∫ t in (2 : ℝ)..x, (Chebyshev.theta t / (t * Real.log t ^ 2) - 1 / Real.log t ^ 2)|
      ≤ 2 * (C / l2 ^ 2) * (x * f (c / 2) x) := by
    have hg := (hθi.sub hi2).abs
    have hpt : ∀ t ∈ Icc (2 : ℝ) x,
        |Chebyshev.theta t / (t * Real.log t ^ 2) - 1 / Real.log t ^ 2| ≤ C / l2 ^ 2 * f c t := by
      intro t ht
      have ht0 : 0 < t := by linarith [ht.1]
      have hlt : l2 ≤ Real.log t := Real.log_le_log (by norm_num) ht.1
      have hlt0 : 0 < Real.log t := hl20.trans_le hlt
      have e : Chebyshev.theta t / (t * Real.log t ^ 2) - 1 / Real.log t ^ 2
          = (Chebyshev.theta t - t) / (t * Real.log t ^ 2) := by field_simp
      rw [e, abs_div, abs_of_pos (show 0 < t * Real.log t ^ 2 by positivity)]
      have hft := f_pos c t
      calc |Chebyshev.theta t - t| / (t * Real.log t ^ 2) ≤ C * (t * f c t) / (t * l2 ^ 2) :=
            div_le_div₀ (by positivity) (hC t ht.1) (by positivity)
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl20.le hlt 2) ht0.le)
        _ = C / l2 ^ 2 * f c t := by field_simp
    have hsplit := integral_split (M := C / l2 ^ 2) (m := C / l2 ^ 2 * f (c / 2) x) hx
      (by positivity) (by positivity) hg
      (fun t ht => (hpt t ht).trans (mul_le_of_le_one_right (by positivity)
        (f_le_one hc.le (by linarith [ht.1]))))
      (fun t ht => by
        have ht2 : 2 ≤ t := by
          have : (2 : ℝ) ≤ √x := by
            rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
          linarith [ht.1]
        refine (hpt t ⟨ht2, ht.2⟩).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        exact (f_anti hc.le hs1 ht.1).trans (f_sqrt hc.le (by linarith)))
    calc _ ≤ ∫ t in (2 : ℝ)..x,
          |Chebyshev.theta t / (t * Real.log t ^ 2) - 1 / Real.log t ^ 2| :=
          intervalIntegral.abs_integral_le_integral_abs hx2
      _ ≤ C / l2 ^ 2 * √x + C / l2 ^ 2 * f (c / 2) x * x := hsplit
      _ ≤ 2 * (C / l2 ^ 2) * (x * f (c / 2) x) := by
          have : C / l2 ^ 2 * √x ≤ C / l2 ^ 2 * (x * f (c / 2) x) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
          nlinarith
  have hK : |2 / l2| ≤ 2 / l2 * (x * f (c / 2) x) := by
    rw [abs_of_pos (by positivity)]
    exact le_mul_of_one_le_right (by positivity) (hs1.trans hsq)
  have e : (C / l2 + 2 * (C / l2 ^ 2) + 2 / l2) * (x * f (c / 2) x)
      = C / l2 * (x * f (c / 2) x) + 2 * (C / l2 ^ 2) * (x * f (c / 2) x)
        + 2 / l2 * (x * f (c / 2) x) := by ring
  rw [e]; linarith

/-! ### Asymptotic forms -/

lemma tendsto_f {c : ℝ} (hc : 0 < c) : Tendsto (f c) atTop (𝓝 0) := by
  have h : Tendsto (fun x => c * Real.log x ^ ((1 : ℝ) / 10)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num)).comp Real.tendsto_log_atTop).const_mul_atTop hc
  refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp h).congr fun x => ?_
  simp only [Function.comp, f, neg_mul]

lemma tendsto_log_mul_f {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x => Real.log x * f c x) atTop (𝓝 0) := by
  have hw : Tendsto (fun x => Real.log x ^ ((1 : ℝ) / 10)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp Real.tendsto_log_atTop
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 10).comp (tendsto_id.const_mul_atTop hc)
  have h2 := (h.const_mul (c ^ 10)⁻¹).comp hw
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  have hL := Real.log_nonneg hx
  have hc10 : c ^ 10 ≠ 0 := pow_ne_zero _ hc.ne'
  simp only [Function.comp, id, f]
  have e : (Real.log x ^ ((1 : ℝ) / 10)) ^ 10 = Real.log x := by
    rw [show ((1 : ℝ) / 10) = ((10 : ℕ) : ℝ)⁻¹ by norm_num, Real.rpow_inv_natCast_pow hL (by norm_num)]
  rw [mul_pow, e, neg_mul]
  field_simp

lemma isLittleO_of_tendsto {α : Type*} {l : Filter α} {g u w : α → ℝ} (hg : Tendsto g l (𝓝 0))
    (hu : ∀ᶠ x in l, u x = g x * w x) : u =o[l] w :=
  (((isLittleO_one_iff ℝ).mpr hg).mul_isBigO (isBigO_refl w l)).congr'
    (hu.mono fun _ h => h.symm) (Eventually.of_forall fun _ => one_mul _)

/-- **ψ(x) ~ x.** -/
theorem psi_isEquivalent : Chebyshev.psi ~[atTop] id := by
  obtain ⟨c, hc, h⟩ := MediumPNT
  exact h.trans_isLittleO (isLittleO_of_tendsto (tendsto_f hc)
    (Eventually.of_forall fun x => by simp only [f, id]; ring))

/-- **θ(x) ~ x.** -/
theorem theta_isEquivalent : Chebyshev.theta ~[atTop] id := by
  obtain ⟨c, hc, h⟩ := theta_sub_isBigO
  exact h.trans_isLittleO (isLittleO_of_tendsto (tendsto_f hc)
    (Eventually.of_forall fun x => by simp only [id]; ring))

lemma Li_sub_isLittleO :
    (fun x : ℝ => (∫ t in (2 : ℝ)..x, 1 / Real.log t) - x / Real.log x)
      =o[atTop] fun x => x / Real.log x := by
  set l2 := Real.log 2 with hl2
  have hl20 : 0 < l2 := Real.log_pos (by norm_num)
  have hsq : (fun x : ℝ => √x) =o[atTop] fun x => x / Real.log x := by
    have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    refine isLittleO_of_tendsto h ?_
    filter_upwards [eventually_gt_atTop 1] with x hx
    have hl : 0 < Real.log x := Real.log_pos hx
    have hs : 0 < x ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos (by linarith) _
    have hss : x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2) = x := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    rw [Real.sqrt_eq_rpow]
    field_simp
    linarith [hss]
  have hl2x : (fun x : ℝ => x / Real.log x ^ 2) =o[atTop] fun x => x / Real.log x := by
    refine isLittleO_of_tendsto (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop) ?_
    filter_upwards [eventually_gt_atTop 1] with x hx
    have hl : 0 < Real.log x := Real.log_pos hx
    simp only [Function.comp]
    field_simp
  refine IsBigO.trans_isLittleO (g := fun x => √x + x / Real.log x ^ 2) ?_ (hsq.add hl2x)
  refine IsBigO.of_bound (2 / l2 + 1 / l2 ^ 2 + 4) ?_
  filter_upwards [eventually_ge_atTop 4] with x hx
  have hx2 : (2 : ℝ) ≤ x := by linarith
  have hlx : l2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
  have hl0 : 0 < Real.log x := hl20.trans_le hlx
  have hs1 : 1 ≤ √x := by rw [Real.one_le_sqrt]; linarith
  have hs2 : (2 : ℝ) ≤ √x := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hi2 := Chebyshev.intervalIntegrable_one_div_log_sq (a := 2) (b := x) (by norm_num) (by linarith)
  have hI0 : 0 ≤ ∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2 :=
    intervalIntegral.integral_nonneg hx2 fun t _ => by positivity
  have hI := integral_split (M := 1 / l2 ^ 2) (m := 4 / Real.log x ^ 2) hx (by positivity)
    (by positivity) hi2
    (fun t ht => by
      have hlt : l2 ≤ Real.log t := Real.log_le_log (by norm_num) ht.1
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hl20.le hlt 2))
    (fun t ht => by
      have hlt : Real.log x / 2 ≤ Real.log t := by
        rw [← Real.log_sqrt (by linarith)]; exact Real.log_le_log (by linarith) ht.1
      calc 1 / Real.log t ^ 2 ≤ 1 / (Real.log x / 2) ^ 2 :=
            one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hlt 2)
        _ = 4 / Real.log x ^ 2 := by field_simp; ring)
  rw [PiCriterion.Li_eq hx2, show x / Real.log x - 2 / l2 + (∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2)
    - x / Real.log x = (∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2) - 2 / l2 by ring]
  have hx0 : 0 ≤ x / Real.log x ^ 2 := by positivity
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  have hab : |(∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2) - 2 / l2|
      ≤ (∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2) + 2 / l2 := by
    rw [abs_le]; constructor <;> nlinarith [show 0 < 2 / l2 by positivity]
  have e : 4 / Real.log x ^ 2 * x = 4 * (x / Real.log x ^ 2) := by ring
  rw [e] at hI
  have h2l : 2 / l2 ≤ 2 / l2 * √x := le_mul_of_one_le_right (by positivity) hs1
  have hsx := Real.sqrt_nonneg x
  have k1 : 0 ≤ 2 / l2 * (x / Real.log x ^ 2) := by positivity
  have k2 : 0 ≤ 1 / l2 ^ 2 * (x / Real.log x ^ 2) := by positivity
  have e2 : (2 / l2 + 1 / l2 ^ 2 + 4) * (√x + x / Real.log x ^ 2)
      = 2 / l2 * √x + 1 / l2 ^ 2 * √x + 4 * (x / Real.log x ^ 2)
        + (2 / l2 * (x / Real.log x ^ 2) + 1 / l2 ^ 2 * (x / Real.log x ^ 2) + 4 * √x) := by ring
  rw [e2]
  linarith

/-- **The prime number theorem**: `π(x) ~ x / log x`. -/
theorem primeCounting_isEquivalent :
    (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ)) ~[atTop] fun x => x / Real.log x := by
  obtain ⟨c, hc, h⟩ := primeCounting_sub_Li_isBigO
  have hE : (fun x : ℝ => x * f c x) =o[atTop] fun x => x / Real.log x := by
    refine isLittleO_of_tendsto (tendsto_log_mul_f hc) ?_
    filter_upwards [eventually_gt_atTop 1] with x hx
    have hl : 0 < Real.log x := Real.log_pos hx
    field_simp
  have := (h.trans_isLittleO hE).add Li_sub_isLittleO
  refine this.congr_left fun x => ?_
  simp only [Pi.sub_apply]; ring

/-! ### The n-th prime -/

lemma log_isEquivalent {α : Type*} {l : Filter α} {u v : α → ℝ} (h : u ~[l] v)
    (hv : Tendsto v l atTop) : (fun a => Real.log (u a)) ~[l] fun a => Real.log (v a) := by
  have hu : Tendsto u l atTop := h.symm.tendsto_atTop hv
  have hr : Tendsto (u / v) l (𝓝 1) :=
    (isEquivalent_iff_tendsto_one ((hv.eventually_gt_atTop 0).mono fun _ h => h.ne')).mp h
  have hlog : Tendsto (fun a => Real.log (u a / v a)) l (𝓝 0) := by
    have := hr.log one_ne_zero
    rw [Real.log_one] at this
    exact this
  have h1 : (fun _ => (1 : ℝ)) =O[l] fun a => Real.log (v a) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [(Real.tendsto_log_atTop.comp hv).eventually_ge_atTop 1] with a ha
    simp only [Function.comp] at ha
    rw [norm_one, Real.norm_eq_abs, one_mul]
    exact ha.trans (le_abs_self _)
  refine (((isLittleO_one_iff ℝ).mpr hlog).trans_isBigO h1).congr' ?_ EventuallyEq.rfl
  filter_upwards [hu.eventually_gt_atTop 0, hv.eventually_gt_atTop 0] with a hua hva
  simp only [Pi.sub_apply]
  exact Real.log_div hua.ne' hva.ne'

lemma primeCounting_nth (n : ℕ) : Nat.primeCounting (Nat.nth Nat.Prime n) = n + 1 := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, ← Nat.primeCounting',
    Nat.primeCounting'_nth_eq, if_pos (Nat.prime_nth_prime n)]

/-- **The n-th prime**: `p_n ~ n log n` (Mathlib's `Nat.nth Nat.Prime n`, indexed from `p_0 = 2`). -/
theorem nth_prime_isEquivalent :
    (fun n : ℕ => (Nat.nth Nat.Prime n : ℝ)) ~[atTop] fun n => n * Real.log n := by
  set q : ℕ → ℝ := fun n => (Nat.nth Nat.Prime n : ℝ) with hqd
  have hq : Tendsto q atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => Nat.add_two_le_nth_prime n)
      (tendsto_add_atTop_nat 2))
  have hlq : ∀ᶠ n in atTop, 0 < Real.log (q n) :=
    (Real.tendsto_log_atTop.comp hq).eventually_gt_atTop 0
  have hn1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  -- n + 1 ~ q / log q
  have hA : (fun n : ℕ => (n : ℝ) + 1) ~[atTop] fun n => q n / Real.log (q n) := by
    have := primeCounting_isEquivalent.comp_tendsto hq
    refine this.congr_left (Eventually.of_forall fun n => ?_)
    simp only [Function.comp, hqd, Nat.floor_natCast, primeCounting_nth, Nat.cast_add, Nat.cast_one]
  -- (n + 1) log q ~ q
  have hB : (fun n : ℕ => ((n : ℝ) + 1) * Real.log (q n)) ~[atTop] q := by
    have := hA.mul (IsEquivalent.refl (u := fun n => Real.log (q n)))
    refine this.congr_right ?_
    filter_upwards [hlq] with n hn
    simp only [Pi.mul_apply]
    field_simp
  -- log (n + 1) ~ log q
  have hC : (fun n : ℕ => Real.log ((n : ℝ) + 1)) ~[atTop] fun n => Real.log (q n) := by
    have h1 := log_isEquivalent hA (hA.tendsto_atTop hn1)
    have h2 : (fun n => Real.log (q n / Real.log (q n))) ~[atTop] fun n => Real.log (q n) := by
      have hll : (fun n => Real.log (Real.log (q n))) =o[atTop] fun n => Real.log (q n) :=
        Real.isLittleO_log_id_atTop.comp_tendsto (Real.tendsto_log_atTop.comp hq)
      refine hll.neg_left.congr' ?_ EventuallyEq.rfl
      filter_upwards [hlq, hq.eventually_gt_atTop 0] with n hn hqn
      simp only [Pi.sub_apply]
      rw [Real.log_div hqn.ne' hn.ne']; ring
    exact h1.trans h2
  -- n + 1 ~ n and log (n + 1) ~ log n
  have hE1 : (fun n : ℕ => (n : ℝ) + 1) ~[atTop] fun n => (n : ℝ) := by
    have : (fun _ : ℕ => (1 : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ) :=
      (isLittleO_one_left_iff ℝ).mpr (by
        refine tendsto_natCast_atTop_atTop.congr' ?_
        filter_upwards with n
        rw [Real.norm_of_nonneg (Nat.cast_nonneg n)])
    refine this.congr' (Eventually.of_forall fun n => ?_) EventuallyEq.rfl
    simp only [Pi.sub_apply]; ring
  have hE2 := log_isEquivalent hE1 tendsto_natCast_atTop_atTop
  have hE : (fun n : ℕ => ((n : ℝ) + 1) * Real.log ((n : ℝ) + 1))
      ~[atTop] fun n => (n : ℝ) * Real.log n := hE1.mul hE2
  have hD : (fun n : ℕ => ((n : ℝ) + 1) * Real.log ((n : ℝ) + 1))
      ~[atTop] fun n => ((n : ℝ) + 1) * Real.log (q n) :=
    (IsEquivalent.refl (u := fun n : ℕ => (n : ℝ) + 1)).mul hC
  exact hB.symm.trans (hD.symm.trans hE)

end LeanClassics.PNT
