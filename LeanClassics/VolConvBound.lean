/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/VolConvBound.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import LeanClassics.VolchkovRH
import LeanClassics.VolStrip
import LeanClassics.VolLowZero
import LeanClassics.VolWeight

/-
Volchkov's criterion, converse, step 4: **the bound on each half-plane σ > c**.

With u = log‖R(s)‖ − log‖s − 1‖ (R = `riemannZeta₁`, so u = log|ζ| off the zeros and s = 1):
* `integrable_MV`: u/(1/4 + t²) is integrable on (1/2, ∞) × ℝ, unconditionally (strip piece from
  `VolStrip`, Re s ≥ 3 from the Euler product), hence so is k u (`integrable_gV'`).
* `bound_n`: on a rectangle [c, n + 2] × [−T, T] with good line σ = c and good heights ±T, apply
  `green_weight` to R and to s − 1 and subtract; each zero contributes 2π ord · φ_c χη ≤ 0 (zeros of R
  in σ > 1/2 have 3t² ≥ 1/4 by `VolLowZero`), and a chosen zero ρ₀ contributes 2π φ_c(ρ₀).
* `bound_c`: dominated convergence n → ∞ gives, for a good line 1/2 < c < 1 and any zero ρ₀ of R with
  Re ρ₀ > c,  ∫∫_{σ > c} k u ≤ 2π φ_c(ρ₀) + C(c).
-/

open Complex Real Set Filter MeasureTheory Topology

noncomputable section

namespace LeanClassics.Volchkov.Converse

open LeanClassics.BSY LeanClassics.Volchkov LeanClassics.Volchkov.Strip

/-- `u = log‖R(s)‖ − log‖s − 1‖` (= log‖ζ(s)‖ off the zeros and s = 1). -/
def uV (σ t : ℝ) : ℝ := Real.log ‖riemannZeta₁ ((σ : ℂ) + t * I)‖ - Real.log ‖(σ : ℂ) + t * I - 1‖

/-- `u/(1/4 + t²)`. -/
def MV (σ t : ℝ) : ℝ := uV σ t / (1 / 4 + t ^ 2)

lemma measurable_uV : Measurable (Function.uncurry uV) := by
  have hR : Measurable fun p : ℝ × ℝ => riemannZeta₁ ((p.1 : ℂ) + p.2 * I) :=
    differentiable_riemannZeta₁.continuous.measurable.comp (by fun_prop)
  exact (Real.measurable_log.comp (measurable_norm.comp hR)).sub
    (Real.measurable_log.comp (measurable_norm.comp (by fun_prop)))

lemma measurable_MV : Measurable (Function.uncurry MV) :=
  measurable_uV.div (by fun_prop)

lemma uV_eq_zeta {σ t : ℝ} (h1 : (σ : ℂ) + t * I ≠ 1) (hz : riemannZeta ((σ : ℂ) + t * I) ≠ 0) :
    uV σ t = Real.log ‖riemannZeta ((σ : ℂ) + t * I)‖ := by
  have hsub : (σ : ℂ) + t * I - 1 ≠ 0 := sub_ne_zero.mpr h1
  rw [uV, R_eq h1, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hsub) (norm_ne_zero_iff.mpr hz)]
  ring

/-- **Unconditionally, `u/(1/4 + t²)` is integrable on (1/2, ∞) × ℝ.** -/
theorem integrable_MV :
    Integrable (Function.uncurry MV) ((volume.restrict (Ioi (1 / 2 : ℝ))).prod volume) := by
  set μ : Measure ℝ := volume.restrict (Ioi (1 / 2 : ℝ)) with hμ
  set inv : ℝ → ℝ := fun t => 1 / (1 / 4 + t ^ 2) with hinv
  set L : ℝ → ℝ := fun t => Real.log (2 + |t|) / (1 / 4 + t ^ 2) with hL
  have hinvi : Integrable inv := integrable_inv_quarter
  have hLi : Integrable L := integrable_log_two_add
  -- σ-factors
  set g₁ : ℝ → ℝ := (Ioc (1 / 2 : ℝ) 3).indicator fun _ => 1 with hg₁
  set g₂ : ℝ → ℝ := (Ioc (1 / 2 : ℝ) 3).indicator fun σ => |Real.log (σ - 1)| with hg₂
  set g₃ : ℝ → ℝ := (Ioi (3 : ℝ)).indicator fun σ => 8 * Real.exp (-Real.log 2 * σ) with hg₃
  have hμle : μ ≤ volume := Measure.restrict_le_self
  have hg₁i : Integrable g₁ μ := by
    refine Integrable.mono_measure ?_ hμle
    rw [hg₁, integrable_indicator_iff measurableSet_Ioc]
    exact integrableOn_const (measure_Ioc_lt_top).ne
  have hg₂i : Integrable g₂ μ := by
    refine Integrable.mono_measure ?_ hμle
    rw [hg₂, integrable_indicator_iff measurableSet_Ioc]
    have h := (intervalIntegral.intervalIntegrable_log' (a := 1 / 2 - 1) (b := 3 - 1)).comp_sub_right 1
    simp only [sub_add_cancel] at h
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp h).abs
  have hg₃i : Integrable g₃ μ := by
    refine Integrable.mono_measure ?_ hμle
    rw [hg₃, integrable_indicator_iff measurableSet_Ioi]
    exact (exp_neg_integrableOn_Ioi 3 (Real.log_pos (by norm_num : (1 : ℝ) < 2))).const_mul 8
  -- the strip piece
  have hS : Integrable ((Ioc (1 / 2 : ℝ) 3 ×ˢ (univ : Set ℝ)).indicator
      (fun p => |Function.uncurry stripF p|)) (μ.prod volume) := by
    rw [integrable_indicator_iff (measurableSet_Ioc.prod MeasurableSet.univ), IntegrableOn,
      ← Measure.prod_restrict, Measure.restrict_univ, hμ,
      Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (fun x hx => (mem_Ioi.mpr hx.1))]
    exact integrable_strip.abs
  have hM : Integrable (fun p : ℝ × ℝ => (Ioc (1 / 2 : ℝ) 3 ×ˢ (univ : Set ℝ)).indicator
      (fun p => |Function.uncurry stripF p|) p + g₂ p.1 * inv p.2 + g₁ p.1 * L p.2 + g₃ p.1 * inv p.2)
      (μ.prod volume) :=
    ((hS.add (hg₂i.mul_prod hinvi)).add (hg₁i.mul_prod hLi)).add (hg₃i.mul_prod hinvi)
  have hae1 : ∀ᵐ p ∂(μ.prod (volume : Measure ℝ)), 1 / 2 < p.1 ∧ p.1 ≠ 1 := by
    have h1 : ∀ᵐ σ ∂μ, 1 / 2 < σ := ae_restrict_mem measurableSet_Ioi
    have h2 : ∀ᵐ σ ∂μ, σ ≠ 1 := ae_restrict_of_ae (by rw [ae_iff]; simp)
    exact Measure.quasiMeasurePreserving_fst.ae (h1.and h2)
  refine hM.mono' measurable_MV.aestronglyMeasurable ?_
  filter_upwards [hae1] with p hp1
  obtain ⟨σ, t⟩ := p
  simp only at hp1 ⊢
  obtain ⟨hσ, hσ1⟩ := hp1
  have hq : 0 < 1 / 4 + t ^ 2 := by positivity
  have hiq : 0 ≤ inv t := by simp only [hinv]; positivity
  rcases le_or_gt σ 3 with h3 | h3
  · have hmem : σ ∈ Ioc (1 / 2 : ℝ) 3 := ⟨hσ, h3⟩
    have hn3 : σ ∉ Ioi (3 : ℝ) := by simp [h3]
    have hmem2 : (σ, t) ∈ Ioc (1 / 2 : ℝ) 3 ×ˢ (univ : Set ℝ) := ⟨hmem, mem_univ _⟩
    simp only [hg₁, hg₂, hg₃, indicator_of_mem hmem, indicator_of_mem hmem2, indicator_of_notMem hn3,
      one_mul, zero_mul, add_zero, Function.uncurry_apply_pair]
    have he : (σ : ℂ) + t * I - 1 = ((σ - 1 : ℝ) : ℂ) + t * I := by push_cast; ring
    have hlb := abs_log_norm_add_le (x := σ - 1) (sub_ne_zero.mpr hσ1)
      (by rw [abs_le]; constructor <;> linarith) t
    rw [← he] at hlb
    have hlog : Real.log (σ - 1) = Real.log |σ - 1| := (Real.log_abs _).symm
    rw [Real.norm_eq_abs, MV, uV, hlog, abs_div, abs_of_pos hq]
    have hsf : |stripF σ t| = |Real.log ‖riemannZeta₁ ((σ : ℂ) + t * I)‖| * inv t := by
      rw [stripF, abs_div, abs_of_pos hq]; simp only [hinv]; ring
    rw [hsf]
    simp only [hL]
    have htri := abs_sub (Real.log ‖riemannZeta₁ ((σ : ℂ) + t * I)‖) (Real.log ‖(σ : ℂ) + t * I - 1‖)
    rw [div_eq_mul_one_div _ (1 / 4 + t ^ 2)]
    calc |Real.log ‖riemannZeta₁ ((σ : ℂ) + t * I)‖ - Real.log ‖(σ : ℂ) + t * I - 1‖| * (1 / (1 / 4 + t ^ 2))
        ≤ (|Real.log ‖riemannZeta₁ ((σ : ℂ) + t * I)‖| + (|Real.log (|σ - 1|)| + Real.log (2 + |t|)))
          * (1 / (1 / 4 + t ^ 2)) := by gcongr; linarith
      _ = _ := by simp only [hinv]; ring
  · have hmem : σ ∈ Ioi (3 : ℝ) := h3
    have hn : σ ∉ Ioc (1 / 2 : ℝ) 3 := by simp [h3.not_ge]
    have hn2 : (σ, t) ∉ Ioc (1 / 2 : ℝ) 3 ×ˢ (univ : Set ℝ) := fun h => hn h.1
    simp only [hg₁, hg₂, hg₃, indicator_of_mem hmem, indicator_of_notMem hn, indicator_of_notMem hn2,
      zero_mul, zero_add, Function.uncurry_apply_pair]
    have hs1 : (σ : ℂ) + t * I ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hz : riemannZeta ((σ : ℂ) + t * I) ≠ 0 :=
      riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
    rw [Real.norm_eq_abs, MV, uV_eq_zeta hs1 hz, abs_div, abs_of_pos hq]
    have hzb := abs_log_norm_zeta_le_exp (s := (σ : ℂ) + t * I) (by simp; linarith)
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self,
      add_zero] at hzb
    simp only [hinv]
    rw [div_eq_mul_one_div]
    gcongr

/-- `|k(t) u| ≤ (3/4)|u/(1/4 + t²)|`, so `k u` is integrable too. -/
theorem integrable_gV' :
    Integrable (Function.uncurry gV) ((volume.restrict (Ioi (1 / 2 : ℝ))).prod volume) := by
  refine (integrable_MV.norm.const_mul (3 / 4)).mono' measurable_gV.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => ?_)
  obtain ⟨σ, t⟩ := p
  have hq : 0 < 1 / 4 + t ^ 2 := by positivity
  simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, gV, MV, uV, abs_mul, abs_div,
    abs_of_pos hq]
  have := abs_volK_le t
  calc |volK t| * |Real.log ‖riemannZeta₁ ((σ : ℂ) + t * I)‖ - Real.log ‖(σ : ℂ) + t * I - 1‖|
      ≤ (3 / 4 * (1 / (1 / 4 + t ^ 2)))
        * |Real.log ‖riemannZeta₁ ((σ : ℂ) + t * I)‖ - Real.log ‖(σ : ℂ) + t * I - 1‖| := by gcongr
    _ = _ := by ring

/-! ### Zeros of `R` -/

lemma R_analytic : AnalyticOnNhd ℂ riemannZeta₁ univ :=
  differentiable_riemannZeta₁.differentiableOn.analyticOnNhd isOpen_univ

lemma R_order_ne_top (s : ℂ) : analyticOrderAt riemannZeta₁ s ≠ ⊤ := by
  refine R_analytic.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ 1)
    (mem_univ s) ?_
  rw [analyticOrderAt_eq_zero.mpr (Or.inr (by rw [riemannZeta₁_one]; exact one_ne_zero))]
  exact ENat.zero_ne_top

lemma zeros_isDiscrete : IsDiscrete (riemannZeta₁ ⁻¹' {0}) := by
  have hcod := R_analytic.preimage_zero_mem_codiscrete (x := 1) (by simp)
  have h0 := isDiscrete_of_codiscreteWithin (U := univ) (s := riemannZeta₁ ⁻¹' {0}) hcod
  rwa [Set.inter_univ] at h0

lemma zeros_countable : (riemannZeta₁ ⁻¹' {0}).Countable :=
  (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete zeros_isDiscrete

lemma zeros_finite {K : Set ℂ} (hK : IsCompact K) : (K ∩ riemannZeta₁ ⁻¹' {0}).Finite :=
  (hK.inter_right (isClosed_singleton.preimage differentiable_riemannZeta₁.continuous)).finite
    (zeros_isDiscrete.mono inter_subset_right)

lemma order_pos {ρ : ℂ} (h : riemannZeta₁ ρ = 0) : 1 ≤ analyticOrderNatAt riemannZeta₁ ρ := by
  rw [Nat.one_le_iff_ne_zero, analyticOrderNatAt, Ne, ENat.toNat_eq_zero, not_or]
  exact ⟨analyticOrderAt_ne_zero.mpr ⟨R_analytic ρ (mem_univ _), h⟩, R_order_ne_top ρ⟩

lemma orderAt_sub_one : analyticOrderAt (fun s : ℂ => s - 1) 1 = 1 := by
  have := analyticOrderAt_centeredMonomial (z₀ := (1 : ℂ)) (n := 1)
  simpa using this

lemma order_sub_one : analyticOrderNatAt (fun s : ℂ => s - 1) 1 = 1 := by
  simp [analyticOrderNatAt, orderAt_sub_one]

/-- A zero of `R` with `σ > 1/2` has `t² > 1/12` (so `3t² ≥ 1/4`). -/
lemma zero_height {ρ : ℂ} (h : riemannZeta₁ ρ = 0) (hρ : 1 / 2 < ρ.re) : 1 / 4 ≤ 3 * ρ.im ^ 2 := by
  by_contra hlt
  push Not at hlt
  have h1 : ρ.re < 1 := by
    by_contra h1; push Not at h1; exact R_ne_zero h1 h
  have hne : ρ ≠ 1 := by intro e; rw [e] at h1; simp at h1
  have hz := LeanClassics.Volchkov.LowZero.riemannZeta_ne_zero_low hρ.le h1 (by linarith)
  rw [R_eq hne] at h
  exact (mul_ne_zero (sub_ne_zero.mpr hne) hz) h

/-! ### Rectangles -/

lemma iter_eq_setIntegral {F : ℂ → ℝ} {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁)
    (hF : IntegrableOn F (Rectangle (x₀ + y₀ * I) (x₁ + y₁ * I))) :
    (∫ x in x₀..x₁, ∫ y in y₀..y₁, F (x + y * I)) = ∫ s in Rectangle (x₀ + y₀ * I) (x₁ + y₁ * I), F s := by
  have hmp := volume_preserving_equiv_real_prod.symm
  have hpre : measurableEquivRealProd.symm ⁻¹' Rectangle (x₀ + y₀ * I) (x₁ + y₁ * I)
      = Icc x₀ x₁ ×ˢ Icc y₀ y₁ := by
    rw [LeanClassics.Volchkov.Green.rect_eq, uIcc_of_le hx, uIcc_of_le hy]
    ext p; simp [reProdIm, measurableEquivRealProd_symm_apply, Prod.le_def]; tauto
  have he : ∀ p : ℝ × ℝ, measurableEquivRealProd.symm p = (p.1 : ℂ) + p.2 * I := fun p => by
    rw [measurableEquivRealProd_symm_apply]; exact mk_eq_add_mul_I _ _
  have key := hmp.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _) F
    (Rectangle (x₀ + y₀ * I) (x₁ + y₁ * I))
  rw [hpre] at key
  have hFi : IntegrableOn (fun p : ℝ × ℝ => F ((p.1 : ℂ) + p.2 * I)) (Icc x₀ x₁ ×ˢ Icc y₀ y₁)
      (volume.prod volume) := by
    have := (hmp.integrableOn_comp_preimage (MeasurableEquiv.measurableEmbedding _)).mpr hF
    rw [hpre] at this
    simpa only [Function.comp_def, he, Measure.volume_eq_prod] using this
  simp only [he] at key
  rw [← key, Measure.volume_eq_prod, setIntegral_prod _ hFi, intervalIntegral.integral_of_le hx,
    integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioc (fun x _ => ?_)
  simp only
  rw [intervalIntegral.integral_of_le hy, integral_Icc_eq_integral_Ioc]

lemma border_cases {b : ℂ} {x₀ x₁ y₀ y₁ : ℝ}
    (hb : b ∈ RectangleBorder ((x₀ : ℂ) + y₀ * I) ((x₁ : ℂ) + y₁ * I)) :
    b.re = x₀ ∨ b.re = x₁ ∨ b.im = y₀ ∨ b.im = y₁ := by
  simp only [RectangleBorder, mem_union, mem_reProdIm, mem_singleton_iff, add_re, ofReal_re,
    mul_re, I_re, I_im, ofReal_im, add_im, mul_im] at hb
  rcases hb with ((⟨-, h⟩ | ⟨h, -⟩) | ⟨-, h⟩) | ⟨h, -⟩ <;> simp at h <;> tauto

lemma mem_rect {s : ℂ} {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) :
    s ∈ Rectangle ((x₀ : ℂ) + y₀ * I) ((x₁ : ℂ) + y₁ * I)
      ↔ (x₀ ≤ s.re ∧ s.re ≤ x₁) ∧ (y₀ ≤ s.im ∧ s.im ≤ y₁) := by
  rw [LeanClassics.Volchkov.Green.rect_eq, mem_reProdIm, uIcc_of_le hx, uIcc_of_le hy]
  simp

/-! ### The weight, packaged -/

open LeanClassics.Volchkov.Weight

def W (c n : ℝ) (s : ℂ) : ℝ := volK s.im * χ n s.im * η n s.re + Elap c n s

lemma W_apply (c n x y : ℝ) :
    W c n ((x : ℂ) + y * I) = volK y * χ n y * η n x + Elap c n ((x : ℂ) + y * I) := by
  simp [W]

lemma cont_om : Continuous om := (contDiff_om (k := 0)).continuous
lemma cont_w1 : Continuous w1 := contDiff_w1.continuous
lemma cont_w2 : Continuous w2 := contDiff_w2.continuous

lemma measurable_W (c n : ℝ) : Measurable (W c n) := by
  have h0 := cont_om; have h1 := cont_w1; have h2 := cont_w2
  have hK : Continuous Kf := contDiff_Kf.continuous
  have hK1 : Continuous K1 := by unfold K1; fun_prop (disch := intro t; have := one_add_pos t; positivity)
  have hF : Measurable (Ff c) := by unfold Ff; fun_prop
  have hF1 : Measurable (F1 c) := by unfold F1; fun_prop
  have hχ : Continuous (χ n) := by unfold χ; fun_prop
  have hχ1 : Continuous (χ1 n) := by unfold χ1; fun_prop
  have hχ2 : Continuous (χ2 n) := by unfold χ2; fun_prop
  have hη : Continuous (η n) := by unfold η; fun_prop
  have hη1 : Continuous (η1 n) := by unfold η1; fun_prop
  have hη2 : Continuous (η2 n) := by unfold η2; fun_prop
  unfold W Elap
  have hv := measurable_volK
  fun_prop

lemma abs_W_le {c n : ℝ} (hc : c ≤ 1) (hn : 2 ≤ n) {s : ℂ} (hs : c ≤ s.re) :
    |W c n s| ≤ (3 / 4 + cB) * (1 / (1 / 4 + s.im ^ 2)) := by
  have hE := abs_Elap_le hc hn hs
  have hk := abs_volK_le s.im
  obtain ⟨x0, x1, -, -⟩ := χ_bounds (n := n) s.im
  obtain ⟨y0, y1, -, -⟩ := η_bounds (n := n) s.re
  have hq : 0 ≤ 1 / (1 / 4 + s.im ^ 2) := by positivity
  have hχη : |χ n s.im * η n s.re| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg x0 y0)]; nlinarith
  unfold W
  calc |volK s.im * χ n s.im * η n s.re + Elap c n s|
      ≤ |volK s.im| * |χ n s.im * η n s.re| + |Elap c n s| := by
        rw [mul_assoc, ← abs_mul]; exact abs_add_le _ _
    _ ≤ (3 / 4 * (1 / (1 / 4 + s.im ^ 2))) * 1 + cB * (1 / (1 / 4 + s.im ^ 2)) := by
        gcongr
    _ = _ := by ring

/-! ### One rectangle -/

/-- The constant: `−2π φ_c(1) − (π/16) Re R′/R(c + 1/2) + (π/16)/(c − 1/2)`. -/
def Cc (c : ℝ) : ℝ :=
  -(2 * Real.pi * (Kf 0 + (Ff c 1).re)) - Real.pi / 16 * (logDeriv riemannZeta₁ (s0 c)).re
    + Real.pi / 16 / (c - 1 / 2)

lemma intOn_log_mul_W {f : ℂ → ℂ} {c n X T : ℝ} (hc : c ≤ 1) (hn : 2 ≤ n) (hcX : c ≤ X) (hT : 0 ≤ T)
    (hf : AnalyticOnNhd ℂ f (Rectangle ((c : ℂ) + ((-T : ℝ) : ℂ) * I) ((X : ℂ) + (T : ℂ) * I)))
    (htop : ∀ ρ ∈ Rectangle ((c : ℂ) + ((-T : ℝ) : ℂ) * I) ((X : ℂ) + (T : ℂ) * I),
      f ρ = 0 → analyticOrderAt f ρ ≠ ⊤) :
    IntegrableOn (fun s => Real.log ‖f s‖ * W c n s)
      (Rectangle ((c : ℂ) + ((-T : ℝ) : ℂ) * I) ((X : ℂ) + (T : ℂ) * I)) := by
  have hTT : -T ≤ T := by linarith
  have hcpt : IsCompact (Rectangle ((c : ℂ) + ((-T : ℝ) : ℂ) * I) ((X : ℂ) + (T : ℂ) * I)) := by
    rw [LeanClassics.Volchkov.Green.rect_eq]; exact isCompact_uIcc.reProdIm isCompact_uIcc
  have hmeas : MeasurableSet (Rectangle ((c : ℂ) + ((-T : ℝ) : ℂ) * I) ((X : ℂ) + (T : ℂ) * I)) :=
    hcpt.isClosed.measurableSet
  refine (LeanClassics.Volchkov.Green.integrableOn_log_norm hcpt hf htop).mul_bdd
    (measurable_W c n).aestronglyMeasurable (c := (3 / 4 + cB) * 4) ?_
  refine (ae_restrict_iff' hmeas).mpr (Filter.Eventually.of_forall fun s hs => ?_)
  rw [mem_rect hcX hTT] at hs
  rw [Real.norm_eq_abs]
  refine (abs_W_le hc hn hs.1.1).trans ?_
  have : 1 / (1 / 4 + s.im ^ 2) ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg s.im]
  have := one_le_cB
  gcongr

/-- **The bound on one rectangle** `[c, n + 2] × [−T, T]`, for a good line `σ = c` and good heights `±T`. -/
theorem bound_n {c n T : ℝ} (hc : 1 / 2 < c) (hc1 : c < 1) (hn : 2 ≤ n) (hT : n + 1 < T)
    (hgood : ∀ y : ℝ, riemannZeta₁ ((c : ℂ) + y * I) ≠ 0)
    (hTgood : ∀ x : ℝ, riemannZeta₁ ((x : ℂ) + T * I) ≠ 0 ∧ riemannZeta₁ ((x : ℂ) + ((-T : ℝ) : ℂ) * I) ≠ 0)
    {ρ₀ : ℂ} (hρ₀ : riemannZeta₁ ρ₀ = 0) (hρc : c < ρ₀.re) (hρn : |ρ₀.im| < n ∧ ρ₀.re < n) :
    (∫ x in c..(n + 2), ∫ y in (-T)..T, uV x y * W c n (x + y * I))
      ≤ 2 * Real.pi * (Kf ρ₀.im + (Ff c ρ₀).re) + Cc c := by
  set X : ℝ := n + 2 with hXdef
  have hX : n + 1 < X := by linarith
  have hcX : c ≤ X := by linarith
  have hT0 : 0 ≤ T := by linarith
  have hTT : -T ≤ T := by linarith
  set Q := Rectangle ((c : ℂ) + ((-T : ℝ) : ℂ) * I) ((X : ℂ) + (T : ℂ) * I) with hQ
  have hcpt : IsCompact Q := by
    rw [hQ, LeanClassics.Volchkov.Green.rect_eq]; exact isCompact_uIcc.reProdIm isCompact_uIcc
  -- R
  have hRa : AnalyticOnNhd ℂ riemannZeta₁ Q := fun s _ => R_analytic s (mem_univ _)
  have hRb : ∀ b ∈ RectangleBorder ((c : ℂ) + ((-T : ℝ) : ℂ) * I) ((X : ℂ) + (T : ℂ) * I),
      riemannZeta₁ b ≠ 0 := by
    intro b hb
    have hb' : b = (b.re : ℂ) + (b.im : ℂ) * I := (re_add_im b).symm
    rcases border_cases hb with h | h | h | h <;> rw [hb', h]
    · exact hgood _
    · exact R_ne_zero (by simp; linarith)
    · exact (hTgood _).2
    · exact (hTgood _).1
  have hfin := zeros_finite hcpt
  set Z := hfin.toFinset
  have hZ : ∀ s ∈ Q, riemannZeta₁ s = 0 ↔ s ∈ Z := fun s hs => by simp [Z, hs]
  have hZsub : (Z : Set ℂ) ⊆ Q := fun s hs => by simp [Z] at hs; exact hs.1
  have hR0 : riemannZeta₁ (s0 c) ≠ 0 := R_ne_zero (by simp [s0]; linarith)
  have GR := green_weight hc1.le hn hX hT hRa hRb Z hZ hZsub hR0
  -- s − 1
  set f₁ : ℂ → ℂ := fun s => s - 1 with hf₁
  have h1a : AnalyticOnNhd ℂ f₁ Q := fun s _ => analyticAt_id.sub analyticAt_const
  have h1b : ∀ b ∈ RectangleBorder ((c : ℂ) + ((-T : ℝ) : ℂ) * I) ((X : ℂ) + (T : ℂ) * I),
      f₁ b ≠ 0 := by
    intro b hb e
    have e' : b = 1 := sub_eq_zero.mp e
    rcases border_cases hb with h | h | h | h <;> rw [e'] at h <;> simp at h <;> linarith
  have h1Q : (1 : ℂ) ∈ Q := by
    rw [hQ, mem_rect hcX hTT]; simp only [one_re, one_im]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hZ1 : ∀ s ∈ Q, f₁ s = 0 ↔ s ∈ ({1} : Finset ℂ) := fun s _ => by simp [f₁, sub_eq_zero]
  have hZ1sub : (({1} : Finset ℂ) : Set ℂ) ⊆ Q := by simpa using h1Q
  have h10 : f₁ (s0 c) ≠ 0 := by
    simp only [f₁, s0]; intro e
    have := congrArg Complex.re e; simp at this; linarith
  have G1 := green_weight hc1.le hn hX hT h1a h1b {1} hZ1 hZ1sub h10
  -- subtract
  have hiR := intOn_log_mul_W (n := n) hc1.le hn hcX hT0 hRa (fun ρ _ _ => R_order_ne_top ρ)
  have hi1 := intOn_log_mul_W (n := n) hc1.le hn hcX hT0 h1a (fun ρ _ hρ => by
    have e : ρ = 1 := sub_eq_zero.mp hρ
    rw [e, orderAt_sub_one]; exact ENat.natCast_ne_top 1)
  have hdiff : (∫ x in c..X, ∫ y in (-T)..T, uV x y * W c n (x + y * I))
      = (∫ x in c..X, ∫ y in (-T)..T, Real.log ‖riemannZeta₁ (x + y * I)‖ * W c n (x + y * I))
        - ∫ x in c..X, ∫ y in (-T)..T, Real.log ‖f₁ (x + y * I)‖ * W c n (x + y * I) := by
    have e : (∫ x in c..X, ∫ y in (-T)..T, uV x y * W c n (x + y * I))
        = ∫ x in c..X, ∫ y in (-T)..T, (Real.log ‖riemannZeta₁ (x + y * I)‖ * W c n (x + y * I)
            - Real.log ‖f₁ (x + y * I)‖ * W c n (x + y * I)) := by
      refine intervalIntegral.integral_congr fun x _ => intervalIntegral.integral_congr fun y _ => ?_
      simp only [uV, f₁]; ring
    have eD : (∫ x in c..X, ∫ y in (-T)..T, (Real.log ‖riemannZeta₁ (x + y * I)‖ * W c n (x + y * I)
            - Real.log ‖f₁ (x + y * I)‖ * W c n (x + y * I)))
        = ∫ s in Q, (Real.log ‖riemannZeta₁ s‖ * W c n s - Real.log ‖f₁ s‖ * W c n s) :=
      iter_eq_setIntegral hcX hTT (hiR.sub hi1)
    have eR : (∫ x in c..X, ∫ y in (-T)..T, Real.log ‖riemannZeta₁ (x + y * I)‖ * W c n (x + y * I))
        = ∫ s in Q, Real.log ‖riemannZeta₁ s‖ * W c n s := iter_eq_setIntegral hcX hTT hiR
    have e1 : (∫ x in c..X, ∫ y in (-T)..T, Real.log ‖f₁ (x + y * I)‖ * W c n (x + y * I))
        = ∫ s in Q, Real.log ‖f₁ s‖ * W c n s := iter_eq_setIntegral hcX hTT hi1
    rw [e, eD, integral_sub hiR hi1, eR, e1]
  rw [hdiff]
  simp only [W_apply]
  rw [GR, G1]
  -- the zero sum
  have hρQ : ρ₀ ∈ Q := by
    rw [hQ, mem_rect hcX hTT]
    have := abs_lt.mp hρn.1
    exact ⟨⟨hρc.le, by linarith⟩, by linarith, by linarith⟩
  have hρZ : ρ₀ ∈ Z := (hZ ρ₀ hρQ).mp hρ₀
  have hterm : ∀ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℝ)
      * ((Kf ρ.im + (Ff c ρ).re) * χ n ρ.im * η n ρ.re) ≤ 0 := by
    intro ρ hρ
    have hρQ' := hZsub hρ
    have hz : riemannZeta₁ ρ = 0 := (hZ ρ hρQ').mpr hρ
    rw [hQ, mem_rect hcX hTT] at hρQ'
    have hφ := phi_nonpos (c := c) (zero_height hz (by linarith [hρQ'.1.1]))
    obtain ⟨x0, -, -, -⟩ := χ_bounds (n := n) ρ.im
    obtain ⟨y0, -, -, -⟩ := η_bounds (n := n) ρ.re
    have : (Kf ρ.im + (Ff c ρ).re) * χ n ρ.im * η n ρ.re ≤ 0 := by
      rw [mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg hφ (mul_nonneg x0 y0)
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) this
  have hsum : ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℝ)
      * ((Kf ρ.im + (Ff c ρ).re) * χ n ρ.im * η n ρ.re) ≤ Kf ρ₀.im + (Ff c ρ₀).re := by
    rw [← Finset.add_sum_erase Z _ hρZ]
    have hrest : ∑ ρ ∈ Z.erase ρ₀, (analyticOrderNatAt riemannZeta₁ ρ : ℝ)
        * ((Kf ρ.im + (Ff c ρ).re) * χ n ρ.im * η n ρ.re) ≤ 0 :=
      Finset.sum_nonpos (fun ρ hρ => hterm ρ (Finset.mem_of_mem_erase hρ))
    obtain ⟨e1, -, -⟩ := χ_of_lt hρn.1
    obtain ⟨e2, -, -⟩ := η_of_lt hρn.2
    rw [e1, e2, mul_one, mul_one]
    have hneg := phi_neg (c := c) (zero_height hρ₀ (by linarith)) hρc
    have hord : (1 : ℝ) ≤ analyticOrderNatAt riemannZeta₁ ρ₀ := by exact_mod_cast order_pos hρ₀
    nlinarith
  -- the s − 1 side
  have hone : ∑ ρ ∈ ({1} : Finset ℂ), (analyticOrderNatAt f₁ ρ : ℝ)
      * ((Kf ρ.im + (Ff c ρ).re) * χ n ρ.im * η n ρ.re) = Kf 0 + (Ff c 1).re := by
    rw [Finset.sum_singleton, order_sub_one]
    obtain ⟨e1, -, -⟩ := χ_of_lt (n := n) (t := (1 : ℂ).im) (by simp; linarith)
    obtain ⟨e2, -, -⟩ := η_of_lt (n := n) (x := (1 : ℂ).re) (by simp; linarith)
    rw [e1, e2]; simp
  have hL1 : (logDeriv f₁ (s0 c)).re = 1 / (c - 1 / 2) := by
    have hd : deriv f₁ (s0 c) = 1 := by simp [f₁]
    rw [logDeriv_apply, hd]
    have : f₁ (s0 c) = ((c - 1 / 2 : ℝ) : ℂ) := by simp [f₁, s0]; ring
    rw [this, ← ofReal_one, ← ofReal_div, ofReal_re]
  rw [hone, hL1]
  unfold Cc
  have hπ : 0 < Real.pi := Real.pi_pos
  have e : Real.pi / 16 / (c - 1 / 2) = Real.pi / 16 * (1 / (c - 1 / 2)) := by ring
  nlinarith [mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]

/-! ### Letting the rectangle grow -/

lemma W_eq_zero_of {c n : ℝ} {s : ℂ} (h : n + 1 < |s.im| ∨ n + 1 < s.re) : W c n s = 0 := by
  rcases h with h | h
  · obtain ⟨e0, e1, e2⟩ := χ_of_gt h
    simp [W, Elap, e0, e1, e2]
  · obtain ⟨e0, e1, e2⟩ := η_of_gt h
    simp [W, Elap, e0, e1, e2]

lemma W_eq_volK {c n : ℝ} {s : ℂ} (h : |s.im| < n ∧ s.re < n) : W c n s = volK s.im := by
  obtain ⟨e0, -, -⟩ := χ_of_lt h.1
  obtain ⟨f0, -, -⟩ := η_of_lt h.2
  simp [W, Elap_eq_zero h, e0, f0]

/-- Good heights: `R ≠ 0` on the two horizontal lines `t = ±T`. -/
lemma exists_good_T {a b : ℝ} (hab : a < b) :
    ∃ T ∈ Ioo a b, ∀ x : ℝ, riemannZeta₁ ((x : ℂ) + T * I) ≠ 0
      ∧ riemannZeta₁ ((x : ℂ) + ((-T : ℝ) : ℂ) * I) ≠ 0 := by
  set B : Set ℝ := Complex.im '' (riemannZeta₁ ⁻¹' {0}) ∪ (fun s => -s.im) '' (riemannZeta₁ ⁻¹' {0})
  have hB : B.Countable := (zeros_countable.image _).union (zeros_countable.image _)
  have hne : (Ioo a b \ B).Nonempty := by
    apply nonempty_of_measure_ne_zero (μ := volume)
    rw [measure_sdiff_null (hB.measure_zero volume), Real.volume_Ioo]
    simp [hab]
  obtain ⟨T, hT, hTB⟩ := hne
  refine ⟨T, hT, fun x => ⟨fun h => hTB (Or.inl ⟨_, h, by simp⟩), fun h => hTB (Or.inr ⟨_, h, by simp⟩)⟩⟩

/-- The integrand on the growing rectangles. -/
def Fn (c n : ℝ) (p : ℝ × ℝ) : ℝ := uV p.1 p.2 * W c n ((p.1 : ℂ) + p.2 * I)

lemma integrable_MV_on {c : ℝ} (hc : 1 / 2 ≤ c) :
    Integrable (Function.uncurry MV) ((volume.restrict (Ioi c)).prod volume) := by
  have h := integrable_MV
  rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict] at h ⊢
  exact IntegrableOn.mono_set h (prod_mono (Ioi_subset_Ioi hc) subset_rfl)

lemma abs_Fn_le {c n : ℝ} (hc : c ≤ 1) (hn : 2 ≤ n) {p : ℝ × ℝ} (hp : c ≤ p.1) :
    ‖Fn c n p‖ ≤ (3 / 4 + cB) * ‖Function.uncurry MV p‖ := by
  have hq : 0 < 1 / 4 + p.2 ^ 2 := by positivity
  have hW := abs_W_le (n := n) hc hn (s := (p.1 : ℂ) + p.2 * I) (by simpa using hp)
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one, zero_add] at hW
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Fn, Function.uncurry_apply_pair, MV, abs_mul, abs_div,
    abs_of_pos hq]
  calc |uV p.1 p.2| * |W c n ((p.1 : ℂ) + p.2 * I)|
      ≤ |uV p.1 p.2| * ((3 / 4 + cB) * (1 / (1 / 4 + p.2 ^ 2))) := by
        gcongr; simpa using hW
    _ = _ := by ring

lemma measurable_Fn (c n : ℝ) : Measurable (Fn c n) :=
  measurable_uV.mul ((measurable_W c n).comp (by fun_prop))

/-- The iterated integral over the rectangle is the integral over `σ > c`. -/
lemma iter_eq_half {c n T : ℝ} (hc0 : 1 / 2 ≤ c) (hc : c ≤ 1) (hn : 2 ≤ n) (hT : n + 1 < T) :
    (∫ x in c..(n + 2), ∫ y in (-T)..T, uV x y * W c n (x + y * I))
      = ∫ p, Fn c n p ∂((volume.restrict (Ioi c)).prod volume) := by
  have hi : Integrable (Fn c n) ((volume.restrict (Ioi c)).prod volume) := by
    refine ((integrable_MV_on hc0 |>.norm).const_mul (3 / 4 + cB)).mono'
      (measurable_Fn c n).aestronglyMeasurable ?_
    have : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioi c)).prod volume), p.1 ∈ Ioi c :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [this] with p hp using abs_Fn_le hc hn (le_of_lt hp)
  rw [integral_prod _ hi, intervalIntegral.integral_of_le (by linarith)]
  have hin : ∀ x : ℝ, (∫ y in (-T)..T, uV x y * W c n (x + y * I)) = ∫ y, Fn c n (x, y) := by
    intro x
    rw [intervalIntegral.integral_of_le (by linarith)]
    have : ∫ y in Ioc (-T) T, Fn c n (x, y) = ∫ y, Fn c n (x, y) := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
      simp only [Fn]
      rw [W_eq_zero_of (Or.inl ?_), mul_zero]
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one, zero_add]
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at hy
      rcases hy with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    exact this
  simp only [hin]
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (s := Ioc c (n + 2))
    (μ := volume.restrict (Ioi c)), Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr Ioc_subset_Ioi_self]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hxc hx
  have h : n + 1 < x := by
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx
    rcases hx with h | h
    · exact absurd hxc (by simpa using h)
    · linarith
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [Fn, Pi.zero_apply]
  rw [W_eq_zero_of (Or.inr (by simpa using h)), mul_zero]

/-- **For a good line `σ = c`: `∫∫_{σ>c} k u ≤ 2π φ_c(ρ₀) + C(c)`** for any zero `ρ₀` of `R` with `Re ρ₀ > c`. -/
theorem bound_c {c : ℝ} (hc : 1 / 2 < c) (hc1 : c < 1)
    (hgood : ∀ y : ℝ, riemannZeta₁ ((c : ℂ) + y * I) ≠ 0)
    {ρ₀ : ℂ} (hρ₀ : riemannZeta₁ ρ₀ = 0) (hρc : c < ρ₀.re) :
    ∫ p, Function.uncurry gV p ∂((volume.restrict (Ioi c)).prod volume)
      ≤ 2 * Real.pi * (Kf ρ₀.im + (Ff c ρ₀).re) + Cc c := by
  set N : ℝ := 2 + |ρ₀.im| + |ρ₀.re| with hN
  set ns : ℕ → ℝ := fun m => (m : ℝ) + N with hns
  have hns2 : ∀ m, 2 ≤ ns m := fun m => by
    simp only [hns, hN]; have := abs_nonneg ρ₀.im; have := abs_nonneg ρ₀.re
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hnsρ : ∀ m, |ρ₀.im| < ns m ∧ ρ₀.re < ns m := fun m => by
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have := le_abs_self ρ₀.re; have := abs_nonneg ρ₀.im; have := abs_nonneg ρ₀.re
    simp only [hns, hN]; constructor <;> linarith
  have hT := fun m => exists_good_T (a := ns m + 1) (b := ns m + 2) (by linarith)
  choose T hTmem hTgood using hT
  have hle : ∀ m, ∫ p, Fn c (ns m) p ∂((volume.restrict (Ioi c)).prod volume)
      ≤ 2 * Real.pi * (Kf ρ₀.im + (Ff c ρ₀).re) + Cc c := fun m => by
    rw [← iter_eq_half hc.le hc1.le (hns2 m) (hTmem m).1]
    exact bound_n hc hc1 (hns2 m) (hTmem m).1 hgood (hTgood m) hρ₀ hρc (hnsρ m)
  have hlim : Tendsto (fun m => ∫ p, Fn c (ns m) p ∂((volume.restrict (Ioi c)).prod volume)) atTop
      (𝓝 (∫ p, Function.uncurry gV p ∂((volume.restrict (Ioi c)).prod volume))) := by
    refine tendsto_integral_of_dominated_convergence (fun p => (3 / 4 + cB) * ‖Function.uncurry MV p‖)
      (fun m => (measurable_Fn c (ns m)).aestronglyMeasurable)
      ((integrable_MV_on hc.le).norm.const_mul _) (fun m => ?_) (Filter.Eventually.of_forall fun p => ?_)
    · have : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioi c)).prod volume), p.1 ∈ Ioi c :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
      filter_upwards [this] with p hp using abs_Fn_le hc1.le (hns2 m) (le_of_lt hp)
    · have hto : Tendsto ns atTop atTop :=
        tendsto_atTop_add_const_right _ N tendsto_natCast_atTop_atTop
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hto.eventually_gt_atTop (max |p.2| p.1)] with m hm
      have h1 : |((p.1 : ℂ) + p.2 * I).im| < ns m ∧ ((p.1 : ℂ) + p.2 * I).re < ns m := by
        simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one, zero_add,
          add_re, mul_re, sub_zero, add_zero]
        exact ⟨lt_of_le_of_lt (le_max_left _ _) hm, lt_of_le_of_lt (le_max_right _ _) hm⟩
      simp only [Fn, W_eq_volK h1, Function.uncurry, gV, uV]
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one, zero_add]
      ring_nf
  exact le_of_tendsto' hlim hle

end LeanClassics.Volchkov.Converse
