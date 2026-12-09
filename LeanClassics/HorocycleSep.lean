/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/HorocycleSep.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import Mathlib

/-!
# Horocycle tangent: the Mellin transform of the unfolded weight (separation lemma for H4)

For `κ` smooth with support in `[α, β] ⊂ (0, ∞)` let `G_κ(w) = ∫_ℝ κ(s² + w) ds` (`G`), the Abel transform behind
the horocycle weight `g_ψ(u) = G_κ(u²)`, `κ(w) = ψ(1/w)`.

* `mellin_G_sub`: for `−1 < Re p`, `p ≠ 0`,
  `𝓜(G_κ − G_κ(·/4))(p) = ((4^p − 1)/p) B(p + 1, 1/2) (−(p + 1/2)) 𝓜κ(p + 1/2)`.

Steps: `G_κ − G_κ(·/4) = ∫_{w/4}^{w} G_{κ'}` (`hasDerivAt_G`, `G_sub_eq`); the wedge swap `mellin_wedge`;
`G = Gr`, the form `∫_{m>v} (m − v)^{−1/2} κ(m) dm` (`G_eq_Gr`); the Beta factorisation `mellin_Gr`
(Fubini on `0 < v < m` and Mathlib's `Complex.betaIntegral_scaled`); integration by parts `mellin_deriv`.
`beta_half_ne_zero` (from `Complex.Gamma_mul_Gamma_eq_betaIntegral`) gives `B(q, 1/2) ≠ 0` for `Re q > 0`.
Classical analysis; nothing here is claimed new.
-/

open Complex Real Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace LeanClassics.HorocycleSep

/-- The Abel transform in the form `∫_{m > v} (m − v)^{−1/2} κ(m) dm`. -/
def Gr (κ : ℝ → ℝ) (v : ℝ) : ℝ := ∫ m in Ioi v, (m - v) ^ (-(1 / 2) : ℝ) * κ m

/-- The kernel on `0 < v < m`. -/
def Fk (κ : ℝ → ℝ) (q : ℂ) (v m : ℝ) : ℂ :=
  if 0 < v ∧ v < m then (v : ℂ) ^ (q - 1) * ((m : ℂ) - v) ^ ((1 / 2 : ℂ) - 1) * κ m else 0

lemma intervalIntegrable_beta_scaled {q : ℂ} (hq : 0 < q.re) {m : ℝ} (hm : 0 < m) :
    IntervalIntegrable (fun v : ℝ => (v : ℂ) ^ (q - 1) * ((m : ℂ) - v) ^ ((1 / 2 : ℂ) - 1))
      volume 0 m := by
  have h := (Complex.betaIntegral_convergent hq (show 0 < (1 / 2 : ℂ).re by norm_num))
  have h2 := (h.comp_mul_left (c := m⁻¹)).const_mul ((m : ℂ) ^ (q - 1) * (m : ℂ) ^ ((1 / 2 : ℂ) - 1))
  rw [zero_div, show (1:ℝ) / m⁻¹ = m by field_simp] at h2
  refine h2.congr (fun v hv => ?_)
  rw [uIoc_of_le hm.le] at hv
  have hv0 : 0 ≤ m⁻¹ * v := by have := hv.1; positivity
  have hv1 : 0 ≤ 1 - m⁻¹ * v := by
    rw [sub_nonneg, inv_mul_le_iff₀ hm]; linarith [hv.2]
  have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm.ne'
  have e1 : (m : ℂ) * ((m⁻¹ * v : ℝ) : ℂ) = v := by push_cast; field_simp
  have e2 : (m : ℂ) * ((1 - m⁻¹ * v : ℝ) : ℂ) = (m : ℂ) - v := by push_cast; field_simp
  have c1 := mul_cpow_ofReal_nonneg hm.le hv0 (q - 1)
  have c2 := mul_cpow_ofReal_nonneg hm.le hv1 ((1 / 2 : ℂ) - 1)
  rw [e1] at c1
  rw [e2] at c2
  rw [c1, c2]
  push_cast
  ring

/-- The scaled Beta integral as a set integral over `(0, m)`. -/
lemma integral_Ioo_beta {q : ℂ} {m : ℝ} (hm : 0 < m) :
    ∫ v in Ioo 0 m, (v : ℂ) ^ (q - 1) * ((m : ℂ) - v) ^ ((1 / 2 : ℂ) - 1) =
      (m : ℂ) ^ (q - 1 / 2) * betaIntegral q (1 / 2) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hm.le,
    Complex.betaIntegral_scaled q (1 / 2) hm]
  ring_nf

/-- The real-variable form of the same integrand (`q` real). -/
lemma integral_Ioo_beta_real {σ : ℝ} {m : ℝ} (hm : 0 < m) :
    ∫ v in Ioo 0 m, v ^ (σ - 1) * (m - v) ^ (-(1 / 2) : ℝ) =
      m ^ (σ - 1 / 2) * (betaIntegral σ (1 / 2)).re := by
  have h := integral_Ioo_beta (q := (σ : ℂ)) hm
  have hpt : ∀ v ∈ Ioo 0 m, (v : ℂ) ^ ((σ : ℂ) - 1) * ((m : ℂ) - v) ^ ((1 / 2 : ℂ) - 1) =
      ((v ^ (σ - 1) * (m - v) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) := by
    intro v hv
    rw [ofReal_mul, ofReal_cpow hv.1.le, ofReal_cpow (by linarith [hv.2]), ofReal_sub]
    congr 2 <;> push_cast <;> ring
  rw [setIntegral_congr_fun measurableSet_Ioo hpt, integral_complex_ofReal] at h
  have h2 := congrArg Complex.re h
  rw [ofReal_re] at h2
  rw [h2, show (m : ℂ) ^ ((σ : ℂ) - 1 / 2) = ((m ^ (σ - 1 / 2) : ℝ) : ℂ) by
    rw [ofReal_cpow hm.le]; push_cast; ring_nf, re_ofReal_mul]

section factor

variable {κ : ℝ → ℝ} {α β : ℝ}

lemma Fk_of_not {q : ℂ} {v m : ℝ} (h : ¬(0 < v ∧ v < m)) : Fk κ q v m = 0 := by simp [Fk, h]

lemma Fk_of {q : ℂ} {v m : ℝ} (h : 0 < v ∧ v < m) :
    Fk κ q v m = (v : ℂ) ^ (q - 1) * ((m : ℂ) - v) ^ ((1 / 2 : ℂ) - 1) * κ m := by simp [Fk, h]

lemma norm_Fk (q : ℂ) (v m : ℝ) :
    ‖Fk κ q v m‖ = (Ioo 0 m).indicator (fun v => v ^ (q.re - 1) * (m - v) ^ (-(1 / 2) : ℝ) * |κ m|) v := by
  by_cases h : 0 < v ∧ v < m
  · rw [Fk_of h, indicator_of_mem (show v ∈ Ioo 0 m from h), norm_mul, norm_mul,
      norm_cpow_eq_rpow_re_of_pos h.1, Complex.norm_real, Real.norm_eq_abs,
      show (m : ℂ) - v = ((m - v : ℝ) : ℂ) by push_cast; ring,
      norm_cpow_eq_rpow_re_of_pos (by linarith [h.2])]
    congr 2; norm_num
  · rw [Fk_of_not h, indicator_of_notMem (show v ∉ Ioo 0 m from h), norm_zero]

lemma Fk_section {q : ℂ} (m : ℝ) :
    (fun v => Fk κ q v m) =
      (Ioo 0 m).indicator (fun v => (v : ℂ) ^ (q - 1) * ((m : ℂ) - v) ^ ((1 / 2 : ℂ) - 1) * κ m) := by
  funext v
  by_cases h : 0 < v ∧ v < m
  · rw [Fk_of h, indicator_of_mem (show v ∈ Ioo 0 m from h)]
  · rw [Fk_of_not h, indicator_of_notMem (show v ∉ Ioo 0 m from h)]

lemma integral_Fk_section {q : ℂ} {m : ℝ} (hm : 0 < m) :
    ∫ v, Fk κ q v m = (m : ℂ) ^ (q - 1 / 2) * betaIntegral q (1 / 2) * κ m := by
  rw [Fk_section, integral_indicator measurableSet_Ioo, integral_mul_const, integral_Ioo_beta hm]

lemma integral_Fk_section_nonpos {q : ℂ} {m : ℝ} (hm : m ≤ 0) : ∫ v, Fk κ q v m = 0 := by
  have : (fun v => Fk κ q v m) = fun _ => 0 := by
    funext v; exact Fk_of_not (fun h => by linarith [h.1, h.2])
  rw [this, integral_zero]

lemma integral_norm_Fk_section {q : ℂ} {m : ℝ} (hm : 0 < m) :
    ∫ v, ‖Fk κ q v m‖ = m ^ (q.re - 1 / 2) * (betaIntegral q.re (1 / 2)).re * |κ m| := by
  simp_rw [norm_Fk]
  rw [integral_indicator measurableSet_Ioo, integral_mul_const, integral_Ioo_beta_real hm]

lemma measurable_Fk (hκ : Continuous κ) (q : ℂ) : Measurable (Function.uncurry (Fk κ q)) := by
  have hs : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} :=
    (measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_fst measurable_snd)
  have h : Function.uncurry (Fk κ q) = fun p : ℝ × ℝ => if 0 < p.1 ∧ p.1 < p.2 then
      (p.1 : ℂ) ^ (q - 1) * ((p.2 : ℂ) - p.1) ^ ((1 / 2 : ℂ) - 1) * κ p.2 else 0 := by
    funext p; rfl
  rw [h]
  refine Measurable.ite hs ?_ measurable_const
  have h1 : Measurable fun p : ℝ × ℝ => (p.1 : ℂ) := measurable_ofReal.comp measurable_fst
  have h2 : Measurable fun p : ℝ × ℝ => (p.2 : ℂ) := measurable_ofReal.comp measurable_snd
  exact ((h1.pow_const _).mul ((h2.sub h1).pow_const _)).mul
    (measurable_ofReal.comp (hκ.measurable.comp measurable_snd))

lemma integrable_Fk (hκ : Continuous κ) (hα : 0 < α) (hb : ∀ x, κ x ≠ 0 → α ≤ x ∧ x ≤ β) {q : ℂ}
    (hq : 0 < q.re) : Integrable (Function.uncurry (Fk κ q)) (volume.prod volume) := by
  rw [integrable_prod_iff' (measurable_Fk hκ q).aestronglyMeasurable]
  refine ⟨Eventually.of_forall (fun m => ?_), ?_⟩
  · rcases le_or_gt m 0 with hm | hm
    · have : (fun v => Fk κ q v m) = fun _ => 0 := by
        funext v; exact Fk_of_not (fun h => by linarith [h.1, h.2])
      simp only [Function.uncurry_apply_pair] at *
      rw [this]; exact integrable_zero _ _ _
    · simp only [Function.uncurry_apply_pair]
      rw [Fk_section, integrable_indicator_iff measurableSet_Ioo]
      have := (intervalIntegrable_iff_integrableOn_Ioo_of_le hm.le).mp
        (intervalIntegrable_beta_scaled hq hm)
      exact this.mul_const _
  · simp only [Function.uncurry_apply_pair]
    set B : ℝ := (betaIntegral q.re (1 / 2)).re
    have heq : EqOn (fun m => ∫ v, ‖Fk κ q v m‖) (fun m => m ^ (q.re - 1 / 2) * B * |κ m|) (Icc α β) :=
      fun m hm => integral_norm_Fk_section (lt_of_lt_of_le hα hm.1)
    have hon : IntegrableOn (fun m => ∫ v, ‖Fk κ q v m‖) (Icc α β) := by
      refine (ContinuousOn.integrableOn_compact isCompact_Icc ?_).congr_fun heq.symm measurableSet_Icc
      refine ((ContinuousOn.rpow_const continuousOn_id (fun m hm => Or.inl ?_)).mul
        continuousOn_const).mul hκ.abs.continuousOn
      exact (lt_of_lt_of_le hα hm.1).ne'
    refine hon.integrable_of_forall_notMem_eq_zero (fun m hm => ?_)
    rcases le_or_gt m 0 with hm0 | hm0
    · rw [show (fun v => ‖Fk κ q v m‖) = fun _ => 0 by
        funext v; rw [Fk_of_not (fun h => by linarith [h.1, h.2]), norm_zero], integral_zero]
    · rw [integral_norm_Fk_section hm0]
      have : κ m = 0 := by
        by_contra h; exact hm ⟨(hb m h).1, (hb m h).2⟩
      simp [this]

lemma Fk_row (q : ℂ) {v : ℝ} (hv : 0 < v) :
    ∫ m, Fk κ q v m = (v : ℂ) ^ (q - 1) * (Gr κ v : ℂ) := by
  have h1 : (fun m => Fk κ q v m) = (Ioi v).indicator
      (fun m => (v : ℂ) ^ (q - 1) * ((((m - v) ^ (-(1 / 2) : ℝ) * κ m : ℝ)) : ℂ)) := by
    funext m
    by_cases hm : v < m
    · rw [Fk_of ⟨hv, hm⟩, indicator_of_mem (show m ∈ Ioi v from hm), ofReal_mul,
        ofReal_cpow (by linarith), mul_assoc]
      congr 2
      · push_cast; ring_nf
    · rw [Fk_of_not (fun h => hm h.2), indicator_of_notMem (show m ∉ Ioi v from hm)]
  rw [h1, integral_indicator measurableSet_Ioi, integral_const_mul, Gr, integral_complex_ofReal]

/-- **Mellin transform of the Abel transform.** For `κ` continuous with support in `[α, β] ⊂ (0, ∞)` and
`Re q > 0`: `𝓜(Gr κ)(q) = B(q, 1/2) 𝓜κ(q + 1/2)`. -/
theorem mellin_Gr (hκ : Continuous κ) (hα : 0 < α) (hb : ∀ x, κ x ≠ 0 → α ≤ x ∧ x ≤ β) {q : ℂ}
    (hq : 0 < q.re) :
    mellin (fun v => (Gr κ v : ℂ)) q = betaIntegral q (1 / 2) * mellin (fun m => (κ m : ℂ)) (q + 1 / 2) := by
  have hL : mellin (fun v => (Gr κ v : ℂ)) q = ∫ v, ∫ m, Fk κ q v m := by
    have h0 : ∀ v ∉ Ioi (0:ℝ), ∫ m, Fk κ q v m = 0 := by
      intro v hv
      have : (fun m => Fk κ q v m) = fun _ => 0 := by
        funext m; exact Fk_of_not (fun h => hv h.1)
      rw [this, integral_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0, mellin]
    refine setIntegral_congr_fun measurableSet_Ioi (fun v hv => ?_)
    rw [Fk_row q hv, smul_eq_mul]
  have h0 : ∀ m ∉ Ioi (0:ℝ), ∫ v, Fk κ q v m = 0 :=
    fun m hm => integral_Fk_section_nonpos (not_lt.mp hm)
  rw [hL, integral_integral_swap (integrable_Fk hκ hα hb hq),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero h0, mellin, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun m hm => ?_)
  rw [integral_Fk_section hm, smul_eq_mul]
  ring_nf

end factor

section ibp

lemma beta_half_ne_zero {q : ℂ} (hq : 0 < q.re) : betaIntegral q (1 / 2) ≠ 0 := by
  intro h
  have := Complex.Gamma_mul_Gamma_eq_betaIntegral hq (show 0 < (1 / 2 : ℂ).re by norm_num)
  rw [h, mul_zero] at this
  rcases mul_eq_zero.mp this with h1 | h1
  · exact Complex.Gamma_ne_zero_of_re_pos hq h1
  · exact Complex.Gamma_ne_zero_of_re_pos (by norm_num) h1

lemma ev_zero_atTop {f : ℝ → ℂ} {β : ℝ} (hb : ∀ x, f x ≠ 0 → x ≤ β) : f =ᶠ[atTop] fun _ => 0 := by
  filter_upwards [eventually_gt_atTop β] with x hx
  by_contra h; linarith [hb x h]

lemma ev_zero_nhdsGT {f : ℝ → ℂ} {α : ℝ} (hα : 0 < α) (hb : ∀ x, f x ≠ 0 → α ≤ x) :
    f =ᶠ[𝓝[>] 0] fun _ => 0 := by
  filter_upwards [Ioo_mem_nhdsGT hα] with x hx
  by_contra h; linarith [hb x h, hx.2]

lemma mellinConv {f : ℝ → ℂ} (hc : ContinuousOn f (Ioi 0)) {α β : ℝ} (hα : 0 < α)
    (hb : ∀ x, f x ≠ 0 → α ≤ x ∧ x ≤ β) (s : ℂ) : MellinConvergent f s :=
  mellinConvergent_of_isBigO_rpow (a := s.re + 1) (b := s.re - 1)
    (hc.locallyIntegrableOn measurableSet_Ioi)
    ((ev_zero_atTop fun x h => (hb x h).2).trans_isBigO (Asymptotics.isBigO_zero _ _)) (by linarith)
    ((ev_zero_nhdsGT hα fun x h => (hb x h).1).trans_isBigO (Asymptotics.isBigO_zero _ _))
    (by linarith)

lemma deriv_zero_of_bounds {κ : ℝ → ℝ} {α β : ℝ} (hb : ∀ x, κ x ≠ 0 → α ≤ x ∧ x ≤ β) :
    ∀ x, deriv κ x ≠ 0 → α ≤ x ∧ x ≤ β := by
  intro x hx
  by_contra h
  apply hx
  have hev : κ =ᶠ[𝓝 x] fun _ => 0 := by
    rcases not_and_or.mp h with h | h
    · push Not at h
      filter_upwards [Iio_mem_nhds h] with y hy
      by_contra hne; linarith [(hb y hne).1, show y < α from hy]
    · push Not at h
      filter_upwards [Ioi_mem_nhds h] with y hy
      by_contra hne; linarith [(hb y hne).2, show β < y from hy]
  rw [hev.deriv_eq]; simp

/-- IBP for the Mellin transform of a derivative of a weight supported in `[α, β] ⊂ (0, ∞)`. -/
lemma mellin_deriv {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) {α β : ℝ} (hα : 0 < α)
    (hb : ∀ x, κ x ≠ 0 → α ≤ x ∧ x ≤ β) (s : ℂ) :
    mellin (fun t => ((deriv κ t : ℝ) : ℂ)) s = -(s - 1) * mellin (fun t => (κ t : ℂ)) (s - 1) := by
  have hd : Differentiable ℝ κ := hκ.differentiable (by simp)
  have hdc : Continuous (deriv κ) := hκ.continuous_deriv (by simp)
  have hb' := deriv_zero_of_bounds hb
  have hbc : ∀ x, (κ x : ℂ) ≠ 0 → α ≤ x ∧ x ≤ β := fun x h => hb x (by exact_mod_cast h)
  have hbc' : ∀ x, ((deriv κ x : ℝ) : ℂ) ≠ 0 → α ≤ x ∧ x ≤ β := fun x h => hb' x (by exact_mod_cast h)
  have hu : ∀ x ∈ Ioi (0:ℝ), HasDerivAt (fun t : ℝ => (t : ℂ) ^ (s - 1))
      ((s - 1) * (x : ℂ) ^ (s - 1 - 1)) x := by
    intro x hx
    rcases eq_or_ne s 1 with rfl | hs1
    · simpa using hasDerivAt_const x (1 : ℂ)
    · exact hasDerivAt_ofReal_cpow_const (ne_of_gt hx) (sub_ne_zero.mpr hs1)
  have hv : ∀ x ∈ Ioi (0:ℝ), HasDerivAt (fun t : ℝ => (κ t : ℂ)) ((deriv κ x : ℝ) : ℂ) x :=
    fun x _ => (hd x).hasDerivAt.ofReal_comp
  have h1 := mellinConv (f := fun t => ((deriv κ t : ℝ) : ℂ))
    (continuous_ofReal.comp hdc).continuousOn hα hbc' s
  have h2 := mellinConv (f := fun t => (κ t : ℂ))
    (continuous_ofReal.comp hκ.continuous).continuousOn hα hbc (s - 1)
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul (a := 0) (a' := (0:ℂ)) (b' := 0) hu hv
    (by simpa [MellinConvergent, Pi.mul_def, smul_eq_mul] using h1)
    (by
      refine IntegrableOn.congr_fun (h2.const_mul (s - 1)) (fun x _ => ?_) measurableSet_Ioi
      simp only [Pi.mul_def, smul_eq_mul]; ring)
    (by
      refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [ev_zero_nhdsGT hα fun x h => (hbc x h).1] with x hx
      simp [hx])
    (by
      refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [ev_zero_atTop fun x h => (hbc x h).2] with x hx
      simp [hx])
  simp only [mellin, smul_eq_mul]
  rw [hibp, ← integral_const_mul]
  simp only [zero_sub, sub_zero, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
  ring

end ibp

section abel

/-- `G_κ(w) = ∫_ℝ κ(s² + w) ds`. -/
def G (κ : ℝ → ℝ) (w : ℝ) : ℝ := ∫ s, κ (s ^ 2 + w)

/-- The `s`-form of the Abel transform equals its `m`-form. -/
lemma G_eq_Gr (κ : ℝ → ℝ) (w : ℝ) : G κ w = Gr κ w := by
  have h1 : G κ w = 2 * ∫ x in Ioi (0:ℝ), κ (x ^ 2 + w) := by
    rw [G, ← integral_comp_abs (f := fun x => κ (x ^ 2 + w))]
    simp only [sq_abs]
  have h2 := integral_comp_rpow_Ioi_of_pos (g := fun y => y ^ (-(1 / 2) : ℝ) * κ (y + w))
    (p := 2) two_pos
  have h3 : ∫ x in Ioi (0:ℝ), ((2:ℝ) * x ^ ((2:ℝ) - 1)) • (fun y => y ^ (-(1 / 2) : ℝ) * κ (y + w)) (x ^ (2:ℝ))
      = 2 * ∫ x in Ioi (0:ℝ), κ (x ^ 2 + w) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hx : 0 < x := hx
    simp only [smul_eq_mul]
    rw [← Real.rpow_mul hx.le, show (2:ℝ) * -(1 / 2) = -1 by norm_num, show (2:ℝ) - 1 = 1 by norm_num,
      Real.rpow_one, Real.rpow_neg_one, Real.rpow_two]
    field_simp
  have h4 : ∫ y in Ioi (0:ℝ), y ^ (-(1 / 2) : ℝ) * κ (y + w) = Gr κ w := by
    rw [Gr, ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    conv_rhs => rw [← integral_add_right_eq_self _ w]
    congr 1; funext y
    by_cases hy : 0 < y
    · rw [indicator_of_mem (show y ∈ Ioi (0:ℝ) from hy),
        indicator_of_mem (show y + w ∈ Ioi w by simp [hy])]
      simp
    · rw [indicator_of_notMem (show y ∉ Ioi (0:ℝ) from hy),
        indicator_of_notMem (show y + w ∉ Ioi w by simpa using hy)]
  rw [h1, ← h3, h2, h4]


lemma cont_sq_add (x : ℝ) : Continuous fun s : ℝ => s ^ 2 + x := (continuous_pow 2).add continuous_const

lemma sq_add_out {β w x s : ℝ} (hx : x ∈ Metric.ball w 1) (hs : |β - w| + 2 < |s|) : β < s ^ 2 + x := by
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
  have h1 : (1:ℝ) ≤ |s| := by linarith [abs_nonneg (β - w)]
  have h2 : |s| ≤ s ^ 2 := by rw [← sq_abs]; nlinarith
  have h3 := le_abs_self (β - w)
  linarith

lemma exists_bound_cont {f : ℝ → ℝ} (hf : Continuous f) {α β : ℝ} (hb : ∀ x, f x ≠ 0 → α ≤ x ∧ x ≤ β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.continuousOn (s := Icc α β))
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases h : f x = 0
  · rw [h, abs_zero]; exact le_max_right _ _
  · exact (show |f x| ≤ C by simpa using hC x (hb x h)).trans (le_max_left _ _)

lemma integrable_sq_add {f : ℝ → ℝ} (hf : Continuous f) {β : ℝ} (hb : ∀ x, f x ≠ 0 → x ≤ β) (w : ℝ) :
    Integrable (fun s => f (s ^ 2 + w)) := by
  refine (hf.comp (cont_sq_add w)).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_Icc (a := -(|β - w| + 2)) (b := |β - w| + 2)) (fun s hs => ?_)
  have hs' : |β - w| + 2 < |s| := by
    simp only [mem_Icc, not_and_or, not_le] at hs
    rcases hs with h | h
    · rw [abs_of_neg (show s < 0 by linarith [abs_nonneg (β - w)])]; linarith
    · rw [abs_of_pos (show 0 < s by linarith [abs_nonneg (β - w)])]; exact h
  by_contra hne
  have := hb (s ^ 2 + w) hne
  linarith [sq_add_out (x := w) (Metric.mem_ball_self one_pos) hs']

/-- Differentiation under the integral: `G_κ' = G_{κ'}`. -/
lemma hasDerivAt_G {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) {α β : ℝ} (hb : ∀ x, κ x ≠ 0 → α ≤ x ∧ x ≤ β)
    (w : ℝ) : HasDerivAt (G κ) (G (deriv κ) w) w := by
  have hd : Differentiable ℝ κ := hκ.differentiable (by simp)
  have hdc : Continuous (deriv κ) := hκ.continuous_deriv (by simp)
  have hb' := deriv_zero_of_bounds hb
  obtain ⟨C, hC0, hC⟩ := exists_bound_cont hdc hb'
  set R := |β - w| + 2
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := w)
    (F := fun x s => κ (s ^ 2 + x)) (F' := fun x s => deriv κ (s ^ 2 + x))
    (bound := (Icc (-R) R).indicator (fun _ => C)) (Metric.ball_mem_nhds w one_pos)
    (Eventually.of_forall fun x => (hκ.continuous.comp (cont_sq_add x)).aestronglyMeasurable)
    (integrable_sq_add hκ.continuous (fun x h => (hb x h).2) w)
    ((hdc.comp (cont_sq_add w)).aestronglyMeasurable)
    (Eventually.of_forall fun s x hx => ?_)
    ((integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne))
    (Eventually.of_forall fun s x _ => ?_)
  · exact key.2
  · by_cases hs : s ∈ Icc (-R) R
    · rw [indicator_of_mem hs, Real.norm_eq_abs]; exact hC _
    · rw [indicator_of_notMem hs]
      have hs' : R < |s| := by
        simp only [mem_Icc, not_and_or, not_le] at hs
        rcases hs with h | h
        · rw [abs_of_neg (show s < 0 by linarith [abs_nonneg (β - w)])]; linarith
        · rw [abs_of_pos (show 0 < s by linarith [abs_nonneg (β - w)])]; exact h
      have hout := sq_add_out hx hs'
      have : deriv κ (s ^ 2 + x) = 0 := by
        by_contra hne; linarith [(hb' _ hne).2]
      simp [this]
  · exact HasDerivAt.comp_const_add (s ^ 2) x (hd (s ^ 2 + x)).hasDerivAt

end abel

section wedge

variable {H : ℝ → ℝ} {β : ℝ}

/-- The wedge kernel `1_{0 < w, w/4 < v ≤ w} w^{p−1} H(v)`. -/
def Kw (H : ℝ → ℝ) (p : ℂ) (w v : ℝ) : ℂ :=
  if 0 < w ∧ w / 4 < v ∧ v ≤ w then (w : ℂ) ^ (p - 1) * H v else 0

lemma measurable_Kw (hH : Continuous H) (p : ℂ) : Measurable (Function.uncurry (Kw H p)) := by
  have hs : MeasurableSet {q : ℝ × ℝ | 0 < q.1 ∧ q.1 / 4 < q.2 ∧ q.2 ≤ q.1} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt (measurable_fst.div_const 4) measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst))
  have h : Function.uncurry (Kw H p) = fun q : ℝ × ℝ => if 0 < q.1 ∧ q.1 / 4 < q.2 ∧ q.2 ≤ q.1 then
      (q.1 : ℂ) ^ (p - 1) * H q.2 else 0 := by funext q; rfl
  rw [h]
  exact Measurable.ite hs (((measurable_ofReal.comp measurable_fst).pow_const _).mul
    (measurable_ofReal.comp (hH.measurable.comp measurable_snd))) measurable_const

lemma Kw_row (p : ℂ) {w : ℝ} (hw : 0 < w) :
    ∫ v, Kw H p w v = (w : ℂ) ^ (p - 1) * ((∫ v in w / 4..w, H v : ℝ) : ℂ) := by
  have h1 : (fun v => Kw H p w v) = (Ioc (w / 4) w).indicator (fun v => (w : ℂ) ^ (p - 1) * H v) := by
    funext v
    by_cases hv : w / 4 < v ∧ v ≤ w
    · rw [indicator_of_mem (show v ∈ Ioc (w / 4) w from hv)]; simp [Kw, hw, hv]
    · rw [indicator_of_notMem (show v ∉ Ioc (w / 4) w from hv)]; simp [Kw, hv]
  rw [h1, integral_indicator measurableSet_Ioc, integral_const_mul,
    intervalIntegral.integral_of_le (by linarith), integral_complex_ofReal]

lemma Kw_col {p : ℂ} (hp : p ≠ 0) {v : ℝ} (hv : 0 < v) :
    ∫ w, Kw H p w v = (((4:ℂ) ^ p - 1) / p) * ((v : ℂ) ^ p * H v) := by
  have h1 : (fun w => Kw H p w v) = (Ico v (4 * v)).indicator (fun w => (w : ℂ) ^ (p - 1) * H v) := by
    funext w
    by_cases hw : v ≤ w ∧ w < 4 * v
    · rw [indicator_of_mem (show w ∈ Ico v (4 * v) from hw)]
      have : 0 < w ∧ w / 4 < v ∧ v ≤ w := ⟨by linarith [hw.1], by linarith [hw.2], hw.1⟩
      simp [Kw, this]
    · rw [indicator_of_notMem (show w ∉ Ico v (4 * v) from hw)]
      have : ¬(0 < w ∧ w / 4 < v ∧ v ≤ w) := fun h => hw ⟨h.2.2, by linarith [h.2.1]⟩
      simp [Kw, this]
  rw [h1, integral_indicator measurableSet_Ico, integral_mul_const, integral_Ico_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
    integral_cpow (Or.inr ⟨by intro h; apply hp; linear_combination h, by
      rw [uIcc_of_le (by linarith)]; intro h; linarith [h.1]⟩)]
  have hv' : (v : ℂ) ≠ 0 := ofReal_ne_zero.mpr hv.ne'
  rw [sub_add_cancel, show ((4 * v : ℝ) : ℂ) = (4 : ℝ) * (v : ℂ) by push_cast; ring,
    mul_cpow_ofReal_nonneg (by norm_num) hv.le]
  push_cast
  field_simp

lemma Kw_row_eq (p : ℂ) {w : ℝ} (hw : 0 < w) :
    (fun v => Kw H p w v) = (Ioc (w / 4) w).indicator (fun v => (w : ℂ) ^ (p - 1) * H v) := by
  funext v
  by_cases hv : w / 4 < v ∧ v ≤ w
  · rw [indicator_of_mem (show v ∈ Ioc (w / 4) w from hv)]; simp [Kw, hw, hv]
  · rw [indicator_of_notMem (show v ∉ Ioc (w / 4) w from hv)]; simp [Kw, hv]

lemma Kw_row_nonpos (p : ℂ) {w : ℝ} (hw : w ≤ 0) : (fun v => Kw H p w v) = fun _ => 0 := by
  funext v; simp [Kw, not_lt.mpr hw]

lemma Kw_col_nonpos (p : ℂ) {v : ℝ} (hv : v ≤ 0) : (fun w => Kw H p w v) = fun _ => 0 := by
  funext w
  have : ¬(0 < w ∧ w / 4 < v ∧ v ≤ w) := fun h => by linarith [h.1, h.2.1]
  simp [Kw, this]

lemma integrable_Kw (hH : Continuous H) (hβ : 0 < β) (hHb : ∀ v, β < v → H v = 0) {p : ℂ}
    (hp : -1 < p.re) : Integrable (Function.uncurry (Kw H p)) (volume.prod volume) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hH.continuousOn (s := Icc 0 β))
  have hM' : ∀ v, 0 < v → |H v| ≤ max M 0 := by
    intro v hv
    by_cases h : v ≤ β
    · exact (show |H v| ≤ M by simpa using hM v ⟨hv.le, h⟩).trans (le_max_left _ _)
    · rw [hHb v (not_le.mp h), abs_zero]; exact le_max_right _ _
  set M' := max M 0
  rw [integrable_prod_iff (measurable_Kw hH p).aestronglyMeasurable]
  refine ⟨Eventually.of_forall (fun w => ?_), ?_⟩
  · simp only [Function.uncurry_apply_pair]
    rcases le_or_gt w 0 with hw | hw
    · rw [Kw_row_nonpos p hw]; exact integrable_zero _ _ _
    · rw [Kw_row_eq p hw, integrable_indicator_iff measurableSet_Ioc]
      exact ((continuous_ofReal.comp hH).continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self).const_mul _
  · simp only [Function.uncurry_apply_pair]
    set g : ℝ → ℝ := (Ioc 0 (4 * β)).indicator (fun w => M' * w ^ p.re)
    have hg : Integrable g := by
      rw [integrable_indicator_iff measurableSet_Ioc]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
        (intervalIntegral.intervalIntegrable_rpow' hp)).const_mul _
    have hmeas : AEStronglyMeasurable (fun w => ∫ v, ‖Kw H p w v‖) volume :=
      (StronglyMeasurable.integral_prod_right (f := fun w v => ‖Kw H p w v‖)
        (measurable_Kw hH p).norm.stronglyMeasurable).aestronglyMeasurable
    refine hg.mono' hmeas (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    rcases le_or_gt w 0 with hw | hw
    · rw [show (fun v => ‖Kw H p w v‖) = fun _ => 0 by
        funext v; rw [show Kw H p w v = 0 from congrFun (Kw_row_nonpos p hw) v, norm_zero],
        integral_zero]
      exact le_of_eq (indicator_of_notMem (show w ∉ Ioc 0 (4 * β) from fun h => by linarith [h.1]) _).symm
    have hrow : (fun v => ‖Kw H p w v‖) =
        (Ioc (w / 4) w).indicator (fun v => w ^ (p.re - 1) * |H v|) := by
      funext v
      rw [show Kw H p w v = _ from congrFun (Kw_row_eq p hw) v]
      by_cases hv : v ∈ Ioc (w / 4) w
      · rw [indicator_of_mem hv, indicator_of_mem hv, norm_mul, norm_cpow_eq_rpow_re_of_pos hw,
          Complex.norm_real, Real.norm_eq_abs]
        simp
      · rw [indicator_of_notMem hv, indicator_of_notMem hv, norm_zero]
    rw [hrow, integral_indicator measurableSet_Ioc]
    have hint : IntegrableOn (fun v => w ^ (p.re - 1) * |H v|) (Ioc (w / 4) w) :=
      ((hH.abs.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self).const_mul _
    rcases le_or_gt w (4 * β) with hw4 | hw4
    · rw [show g w = M' * w ^ p.re from indicator_of_mem (show w ∈ Ioc 0 (4 * β) from ⟨hw, hw4⟩) _]
      calc ∫ v in Ioc (w / 4) w, w ^ (p.re - 1) * |H v|
          ≤ ∫ v in Ioc (w / 4) w, w ^ (p.re - 1) * M' := by
            refine setIntegral_mono_on hint (integrableOn_const measure_Ioc_lt_top.ne)
              measurableSet_Ioc (fun v hv => ?_)
            exact mul_le_mul_of_nonneg_left (hM' v (by linarith [hv.1])) (by positivity)
        _ = w ^ (p.re - 1) * M' * (w - w / 4) := by
            rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]; ring
        _ ≤ M' * w ^ p.re := by
            have h1 : w ^ p.re = w ^ (p.re - 1) * w := by
              rw [← Real.rpow_add_one hw.ne']; ring_nf
            rw [h1]
            have : 0 ≤ w ^ (p.re - 1) * M' := mul_nonneg (by positivity) (le_max_right _ _)
            nlinarith
    · have h0 : ∀ v ∈ Ioc (w / 4) w, w ^ (p.re - 1) * |H v| = 0 := by
        intro v hv; rw [hHb v (by linarith [hv.1]), abs_zero, mul_zero]
      rw [setIntegral_congr_fun measurableSet_Ioc h0, integral_zero]
      exact indicator_nonneg (fun w hw => mul_nonneg (le_max_right _ _)
        (Real.rpow_nonneg hw.1.le _)) w

/-- **The wedge swap.** `𝓜(w ↦ ∫_{w/4}^w H)(p) = ((4^p − 1)/p) 𝓜H(p + 1)` for `Re p > −1`, `p ≠ 0`. -/
theorem mellin_wedge (hH : Continuous H) (hβ : 0 < β) (hHb : ∀ v, β < v → H v = 0) {p : ℂ}
    (hp : -1 < p.re) (hp0 : p ≠ 0) :
    mellin (fun w => ((∫ v in w / 4..w, H v : ℝ) : ℂ)) p =
      (((4:ℂ) ^ p - 1) / p) * mellin (fun v => (H v : ℂ)) (p + 1) := by
  have hL : mellin (fun w => ((∫ v in w / 4..w, H v : ℝ) : ℂ)) p = ∫ w, ∫ v, Kw H p w v := by
    have h0 : ∀ w ∉ Ioi (0:ℝ), ∫ v, Kw H p w v = 0 := by
      intro w hw; rw [Kw_row_nonpos p (not_lt.mp hw), integral_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0, mellin]
    refine setIntegral_congr_fun measurableSet_Ioi (fun w hw => ?_)
    rw [Kw_row p hw, smul_eq_mul]
  have h0 : ∀ v ∉ Ioi (0:ℝ), ∫ w, Kw H p w v = 0 := by
    intro v hv; rw [Kw_col_nonpos p (not_lt.mp hv), integral_zero]
  rw [hL, integral_integral_swap (integrable_Kw hH hβ hHb hp),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero h0, mellin, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun v hv => ?_)
  rw [Kw_col hp0 hv, smul_eq_mul, add_sub_cancel_right]

end wedge

section core

variable {κ : ℝ → ℝ} {α β : ℝ}

lemma G_sub_eq (hκ : ContDiff ℝ ∞ κ) (hb : ∀ x, κ x ≠ 0 → α ≤ x ∧ x ≤ β) (w : ℝ) :
    G κ w - G κ (w / 4) = ∫ v in w / 4..w, G (deriv κ) v := by
  have hκ' : ContDiff ℝ ∞ (deriv κ) := (contDiff_infty_iff_deriv.mp hκ).2
  have hb' := deriv_zero_of_bounds hb
  have hc : Continuous (G (deriv κ)) :=
    continuous_iff_continuousAt.mpr fun v => (hasDerivAt_G hκ' hb' v).continuousAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hasDerivAt_G hκ hb v)
    (hc.intervalIntegrable _ _)]

lemma G_eq_zero_of_gt {f : ℝ → ℝ} {β : ℝ} (hb : ∀ x, f x ≠ 0 → x ≤ β) {v : ℝ} (hv : β < v) :
    G f v = 0 := by
  have : (fun s => f (s ^ 2 + v)) = fun _ => 0 := by
    funext s; by_contra h; linarith [hb _ h, sq_nonneg s]
  rw [G, this, integral_zero]

/-- **Core identity.** For `κ` smooth with support in `[α, β] ⊂ (0, ∞)`, `−1 < Re p`, `p ≠ 0`:
`𝓜(G_κ − G_κ(·/4))(p) = ((4^p − 1)/p) B(p + 1, 1/2) (−(p + 1/2)) 𝓜κ(p + 1/2)`. -/
theorem mellin_G_sub (hκ : ContDiff ℝ ∞ κ) (hα : 0 < α) (hb : ∀ x, κ x ≠ 0 → α ≤ x ∧ x ≤ β)
    {p : ℂ} (hp : -1 < p.re) (hp0 : p ≠ 0) :
    mellin (fun w => ((G κ w - G κ (w / 4) : ℝ) : ℂ)) p =
      (((4:ℂ) ^ p - 1) / p) * betaIntegral (p + 1) (1 / 2) * (-(p + 1 / 2)) *
        mellin (fun m => (κ m : ℂ)) (p + 1 / 2) := by
  have hκ' : ContDiff ℝ ∞ (deriv κ) := (contDiff_infty_iff_deriv.mp hκ).2
  have hb' := deriv_zero_of_bounds hb
  have hc : Continuous (G (deriv κ)) :=
    continuous_iff_continuousAt.mpr fun v => (hasDerivAt_G hκ' hb' v).continuousAt
  set β' := max β 1
  have hβ' : 0 < β' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hHb : ∀ v, β' < v → G (deriv κ) v = 0 := fun v hv =>
    G_eq_zero_of_gt (fun x h => ((hb' x h).2).trans (le_max_left _ _)) hv
  simp_rw [G_sub_eq hκ hb]
  rw [mellin_wedge hc hβ' hHb hp hp0]
  have hGr : (fun v => (G (deriv κ) v : ℂ)) = fun v => (Gr (deriv κ) v : ℂ) := by
    funext v; rw [G_eq_Gr]
  rw [hGr, mellin_Gr hκ'.continuous hα hb' (by simp; linarith), mellin_deriv hκ hα hb]
  ring_nf

end core

end LeanClassics.HorocycleSep
