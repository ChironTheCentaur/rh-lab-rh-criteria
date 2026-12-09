/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/CauchyTransform.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import LeanClassics.RectCauchy

/-!
# Cauchy transforms of functionals on `C(R, ℂ)`

For a compact set `R ⊆ ℂ` and `u ∉ R`, `kern u : C(R, ℂ)` is the Cauchy kernel `s ↦ (u − s)⁻¹`.

* `hasDerivAt_kern`: `u ↦ kern u` is complex differentiable off `R`, as a map into the Banach space
  `C(R, ℂ)`; so for every `L ∈ C(R, ℂ)*` the Cauchy transform `u ↦ L(kern u)` is holomorphic off `R`.
* `annihilate`: if `L(kern u) = 0` for every `u ∉ R` and `R` lies inside the open rectangle with corners
  `z`, `w`, then `L(g|_R) = 0` for every `g` holomorphic on a neighbourhood of the closed rectangle
  (Cauchy's formula `RectCauchy.rectInt_div_sub`, written as an identity of `C(R, ℂ)`-valued integrals).
* `eq_zero_of_extends`: a function holomorphic off a compact `R`, tending to 0 at infinity, which agrees on a
  nonempty open set with a function holomorphic on an open `V ⊇ R` (with `V ∖ R` preconnected), vanishes
  off `R` (identity theorem + Liouville).
* `isPreconnected_halfPlane_diff_rect`: `{Re u < c} ∖ ([a, b] × [−T, T])` is preconnected for `b < c`.
-/

open Complex Set Filter Topology intervalIntegral Metric
open scoped Interval

noncomputable section

namespace LeanClassics.CauchyTransform

open LeanClassics.RectCauchy

variable {R : Set ℂ} [CompactSpace R]

lemma isCompact_R : IsCompact R := isCompact_iff_compactSpace.mpr inferInstance

/-- The restriction to `R` of a function continuous on `R`. -/
def toC (f : ℂ → ℂ) (hf : ContinuousOn f R) : C(R, ℂ) :=
  ⟨fun s => f s, continuousOn_iff_continuous_domRestrict.mp hf⟩

@[simp] lemma toC_apply (f : ℂ → ℂ) (hf : ContinuousOn f R) (s : R) : toC f hf s = f s := rfl

lemma continuousOn_inv_sub {u : ℂ} (hu : u ∉ R) : ContinuousOn (fun s : ℂ => (u - s)⁻¹) R :=
  ContinuousOn.inv₀ (f := fun s : ℂ => u - s) (by fun_prop) fun s hs h => hu ((sub_eq_zero.mp h) ▸ hs)

open scoped Classical in
/-- The Cauchy kernel `s ↦ (u − s)⁻¹` on `R` (and `0` if `u ∈ R`). -/
def kern (R : Set ℂ) [CompactSpace R] (u : ℂ) : C(R, ℂ) :=
  if hu : u ∈ R then 0 else toC (fun s => (u - s)⁻¹) (continuousOn_inv_sub hu)

lemma kern_apply {u : ℂ} (hu : u ∉ R) (s : R) : kern R u s = (u - s)⁻¹ := by
  simp [kern, hu]

open scoped Classical in
/-- The derivative of the kernel, `s ↦ −(u − s)⁻²`. -/
def kern2 (R : Set ℂ) [CompactSpace R] (u : ℂ) : C(R, ℂ) :=
  if hu : u ∈ R then 0 else
    toC (fun s => -((u - s)⁻¹) ^ 2) ((continuousOn_inv_sub hu).pow 2).neg

lemma kern2_apply {u : ℂ} (hu : u ∉ R) (s : R) : kern2 R u s = -((u - s)⁻¹) ^ 2 := by
  simp [kern2, hu]

lemma le_dist_of_mem {u s : ℂ} (hs : s ∈ R) : infDist u R ≤ ‖u - s‖ := by
  rw [← dist_eq_norm]; exact infDist_le_dist_of_mem hs

/-- **The kernel is complex differentiable off `R`** as a `C(R, ℂ)`-valued map. -/
theorem hasDerivAt_kern {u₀ : ℂ} (hu₀ : u₀ ∉ R) : HasDerivAt (kern R) (kern2 R u₀) u₀ := by
  rcases R.eq_empty_or_nonempty with hR | hR
  · subst hR
    have : kern (∅ : Set ℂ) = fun _ => 0 := funext fun u => by ext s; exact absurd s.2 (notMem_empty _)
    have h2 : kern2 (∅ : Set ℂ) u₀ = 0 := by ext s; exact absurd s.2 (notMem_empty _)
    rw [this, h2]; exact hasDerivAt_const u₀ (0 : C((∅ : Set ℂ), ℂ))
  set d := infDist u₀ R
  have hd : 0 < d := (isCompact_R.isClosed.notMem_iff_infDist_pos hR).mp hu₀
  rw [hasDerivAt_iff_isLittleO]
  refine (Asymptotics.IsBigO.of_bound (2 / d ^ 3) ?_).trans_isLittleO
    (Asymptotics.isLittleO_pow_sub_sub u₀ (m := 2) (by norm_num))
  filter_upwards [ball_mem_nhds u₀ (half_pos hd)] with u hu
  rw [mem_ball, dist_eq_norm] at hu
  have huR : u ∉ R := fun h => by
    have := le_dist_of_mem (u := u₀) h
    rw [norm_sub_rev] at hu; linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun s => ?_
  have h1 : d ≤ ‖u₀ - s‖ := le_dist_of_mem s.2
  have h2 : d / 2 ≤ ‖u - s‖ := by
    have := norm_sub_norm_le (u₀ - s) (u₀ - u)
    rw [sub_sub_sub_cancel_left, norm_sub_rev u₀ u] at this
    linarith
  have hne1 : u₀ - (s : ℂ) ≠ 0 := norm_pos_iff.mp (by linarith)
  have hne2 : u - (s : ℂ) ≠ 0 := norm_pos_iff.mp (by linarith)
  simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, kern_apply huR, kern_apply hu₀,
    kern2_apply hu₀, smul_eq_mul]
  have key : (u - s)⁻¹ - (u₀ - s)⁻¹ - (u - u₀) * -((u₀ - s)⁻¹) ^ 2 =
      (u - u₀) ^ 2 * ((u - s)⁻¹ * ((u₀ - s)⁻¹) ^ 2) := by
    field_simp; ring
  rw [key, norm_mul, norm_mul, norm_pow, norm_pow, norm_inv, norm_inv]
  have : ‖u - (s : ℂ)‖⁻¹ * (‖u₀ - (s : ℂ)‖⁻¹) ^ 2 ≤ 2 / d ^ 3 := by
    have a1 : ‖u - (s : ℂ)‖⁻¹ ≤ 2 / d := by
      rw [show 2 / d = (d / 2)⁻¹ by field_simp]; exact inv_anti₀ (by positivity) h2
    have a2 : ‖u₀ - (s : ℂ)‖⁻¹ ≤ d⁻¹ := inv_anti₀ hd h1
    calc ‖u - (s : ℂ)‖⁻¹ * (‖u₀ - (s : ℂ)‖⁻¹) ^ 2 ≤ 2 / d * (d⁻¹) ^ 2 := by gcongr
      _ = 2 / d ^ 3 := by field_simp
  calc ‖u - u₀‖ ^ 2 * (‖u - (s : ℂ)‖⁻¹ * ‖u₀ - (s : ℂ)‖⁻¹ ^ 2) ≤ ‖u - u₀‖ ^ 2 * (2 / d ^ 3) := by
        gcongr
    _ = 2 / d ^ 3 * ‖u - u₀‖ ^ 2 := by ring

lemma continuousOn_kern : ContinuousOn (kern R) Rᶜ := fun _ hu =>
  (hasDerivAt_kern hu).continuousAt.continuousWithinAt

/-- The Cauchy transform of a functional is holomorphic off `R`. -/
theorem differentiableOn_transform (L : C(R, ℂ) →L[ℂ] ℂ) :
    DifferentiableOn ℂ (fun u => L (kern R u)) Rᶜ := fun _ hu =>
  (L.hasFDerivAt.comp_hasDerivAt _ (hasDerivAt_kern hu)).differentiableAt.differentiableWithinAt

lemma eval_integral {F : ℝ → C(R, ℂ)} {a b : ℝ} (hF : IntervalIntegrable F MeasureTheory.volume a b)
    (s : R) : (∫ x in a..b, F x) s = ∫ x in a..b, F x s :=
  ((ContinuousMap.evalCLM ℂ s).intervalIntegral_comp_comm hF).symm

/-- One side of the contour, as a `C(R, ℂ)`-valued integral. -/
lemma side {g : ℂ → ℂ} {S : Set ℂ} (hg : ContinuousOn g S) {φ : ℝ → ℂ} (hφ : Continuous φ)
    (hφR : ∀ x, φ x ∉ R) {a b : ℝ} (hφS : ∀ x ∈ [[a, b]], φ x ∈ S) :
    IntervalIntegrable (fun x => g (φ x) • kern R (φ x)) MeasureTheory.volume a b ∧
      ∀ s : R, (∫ x in a..b, g (φ x) • kern R (φ x)) s = ∫ x in a..b, g (φ x) / (φ x - s) := by
  have hc : ContinuousOn (fun x => g (φ x) • kern R (φ x)) [[a, b]] := by
    refine (hg.comp hφ.continuousOn hφS).smul ?_
    exact continuousOn_kern.comp_continuous hφ hφR |>.continuousOn
  refine ⟨hc.intervalIntegrable, fun s => ?_⟩
  rw [eval_integral hc.intervalIntegrable]
  congr 1; funext x
  rw [ContinuousMap.smul_apply, kern_apply (hφR x), smul_eq_mul, div_eq_mul_inv]

lemma L_side (L : C(R, ℂ) →L[ℂ] ℂ) (hL : ∀ u, u ∉ R → L (kern R u) = 0) {g : ℂ → ℂ} {φ : ℝ → ℂ}
    (hφR : ∀ x, φ x ∉ R) {a b : ℝ}
    (hi : IntervalIntegrable (fun x => g (φ x) • kern R (φ x)) MeasureTheory.volume a b) :
    L (∫ x in a..b, g (φ x) • kern R (φ x)) = 0 := by
  rw [← L.intervalIntegral_comp_comm hi]
  simp [hL _ (hφR _)]

/-- **A functional killing every Cauchy kernel kills every function holomorphic near a rectangle
around `R`.** -/
theorem annihilate (L : C(R, ℂ) →L[ℂ] ℂ) (hL : ∀ u, u ∉ R → L (kern R u) = 0) {z w : ℂ}
    (hRin : ∀ s ∈ R, z.re < s.re ∧ s.re < w.re ∧ z.im < s.im ∧ s.im < w.im)
    {U : Set ℂ} (hU : IsOpen U) (hrect : [[z.re, w.re]] ×ℂ [[z.im, w.im]] ⊆ U)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U) (hgR : ContinuousOn g R) :
    L (toC g hgR) = 0 := by
  have hgc := hg.continuousOn
  rcases R.eq_empty_or_nonempty with hR | ⟨s₀, hs₀⟩
  · subst hR
    have : toC g hgR = 0 := by ext s; exact absurd s.2 (notMem_empty _)
    rw [this, map_zero]
  have mem : ∀ x y : ℝ, x ∈ [[z.re, w.re]] → y ∈ [[z.im, w.im]] → (x : ℂ) + y * I ∈ U :=
    fun x y hx hy => hrect ⟨by simpa using hx, by simpa using hy⟩
  have lo : z.re ∈ [[z.re, w.re]] := left_mem_uIcc
  have hi : w.re ∈ [[z.re, w.re]] := right_mem_uIcc
  have lo' : z.im ∈ [[z.im, w.im]] := left_mem_uIcc
  have hi' : w.im ∈ [[z.im, w.im]] := right_mem_uIcc
  obtain ⟨ib, eb⟩ := side hgc (φ := fun x : ℝ => (x : ℂ) + z.im * I) (by fun_prop)
    (fun x hx => absurd (hRin _ hx).2.2.1 (by simp)) (fun x hx => mem x _ hx lo')
  obtain ⟨it, et⟩ := side hgc (φ := fun x : ℝ => (x : ℂ) + w.im * I) (by fun_prop)
    (fun x hx => absurd (hRin _ hx).2.2.2 (by simp)) (fun x hx => mem x _ hx hi')
  obtain ⟨ir, er⟩ := side hgc (φ := fun y : ℝ => (w.re : ℂ) + y * I) (by fun_prop)
    (fun x hx => absurd (hRin _ hx).2.1 (by simp)) (fun y hy => mem _ y hi hy)
  obtain ⟨il, el⟩ := side hgc (φ := fun y : ℝ => (z.re : ℂ) + y * I) (by fun_prop)
    (fun x hx => absurd (hRin _ hx).1 (by simp)) (fun y hy => mem _ y lo hy)
  have key : toC g hgR = (2 * Real.pi * I)⁻¹ •
      ((∫ x in z.re..w.re, g ((x : ℂ) + z.im * I) • kern R ((x : ℂ) + z.im * I)) -
        (∫ x in z.re..w.re, g ((x : ℂ) + w.im * I) • kern R ((x : ℂ) + w.im * I)) +
        I • (∫ y in z.im..w.im, g ((w.re : ℂ) + y * I) • kern R ((w.re : ℂ) + y * I)) -
        I • (∫ y in z.im..w.im, g ((z.re : ℂ) + y * I) • kern R ((z.re : ℂ) + y * I))) := by
    ext s
    simp only [toC_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply, ContinuousMap.add_apply,
      smul_eq_mul, eb s, et s, er s, el s]
    have h := hRin s s.2
    have := rectInt_div_sub hU hg hrect h.1 h.2.1 h.2.2.1 h.2.2.2
    unfold rectInt at this
    rw [this]
    field_simp
  rw [key, map_smul, map_sub, map_add, map_sub, map_smul, map_smul,
    L_side L hL (fun x hx => absurd (hRin _ hx).2.2.1 (by simp)) ib,
    L_side L hL (fun x hx => absurd (hRin _ hx).2.2.2 (by simp)) it,
    L_side L hL (fun x hx => absurd (hRin _ hx).2.1 (by simp)) ir,
    L_side L hL (fun x hx => absurd (hRin _ hx).1 (by simp)) il]
  simp

/-- **Identity theorem + Liouville.** -/
theorem eq_zero_of_extends {K : Set ℂ} (hK : IsCompact K) {Φ Ψ : ℂ → ℂ} {V W : Set ℂ}
    (hΦ : DifferentiableOn ℂ Φ Kᶜ) (hΦ0 : Tendsto Φ (cocompact ℂ) (𝓝 0)) (hV : IsOpen V)
    (hKV : K ⊆ V) (hΨ : DifferentiableOn ℂ Ψ V) (hconn : IsPreconnected (V \ K)) (hW : IsOpen W)
    (hWne : W.Nonempty) (hWsub : W ⊆ V \ K) (hEq : EqOn Φ Ψ W) : ∀ u ∉ K, Φ u = 0 := by
  have hVK : IsOpen (V \ K) := hV.sdiff hK.isClosed
  have hKc : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  obtain ⟨u₀, hu₀⟩ := hWne
  have eq : EqOn Φ Ψ (V \ K) :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      ((hΦ.mono fun x hx => hx.2).analyticOnNhd hVK) ((hΨ.mono sdiff_subset).analyticOnNhd hVK)
      hconn (hWsub hu₀) (Filter.eventuallyEq_of_mem (hW.mem_nhds hu₀) hEq)
  classical
  set E : ℂ → ℂ := fun u => if u ∈ K then Ψ u else Φ u
  have hE : Differentiable ℂ E := by
    intro u
    by_cases hu : u ∈ K
    · have : E =ᶠ[𝓝 u] Ψ := by
        filter_upwards [hV.mem_nhds (hKV hu)] with v hv
        by_cases hvK : v ∈ K
        · simp [E, hvK]
        · simp only [E, hvK, if_false]; exact eq ⟨hv, hvK⟩
      exact (hΨ.differentiableAt (hV.mem_nhds (hKV hu))).congr_of_eventuallyEq this
    · have : E =ᶠ[𝓝 u] Φ := by
        filter_upwards [hKc.mem_nhds hu] with v hv
        simp [E, show v ∉ K from hv]
      exact (hΦ.differentiableAt (hKc.mem_nhds hu)).congr_of_eventuallyEq this
  have hT : Tendsto E (cocompact ℂ) (𝓝 0) := by
    refine hΦ0.congr' ?_
    filter_upwards [hK.compl_mem_cocompact] with v hv
    simp [E, show v ∉ K from hv]
  intro u hu
  have := hE.apply_eq_of_tendsto_cocompact u hT
  simpa [E, hu] using this

/-- `{Re u < c} ∖ ([a, b] × [−T, T])` is preconnected when `a ≤ b < c`. -/
lemma isPreconnected_halfPlane_diff_rect {a b c T : ℝ} (hab : a ≤ b) (hbc : b < c) :
    IsPreconnected ({u : ℂ | u.re < c} \ (Icc a b ×ℂ Icc (-T) T)) := by
  set A : Set ℂ := {u | u.re < a}
  set Bp : Set ℂ := {u : ℂ | u.re < c} ∩ {u | T < u.im}
  set Bm : Set ℂ := {u : ℂ | u.re < c} ∩ {u | u.im < -T}
  set C : Set ℂ := {u : ℂ | b < u.re} ∩ {u | u.re < c}
  have hA : IsPreconnected A := (convex_halfSpace_re_lt a).isPreconnected
  have hBp : IsPreconnected Bp := ((convex_halfSpace_re_lt c).inter (convex_halfSpace_im_gt T)).isPreconnected
  have hBm : IsPreconnected Bm :=
    ((convex_halfSpace_re_lt c).inter (convex_halfSpace_im_lt (-T))).isPreconnected
  have hC : IsPreconnected C :=
    ((convex_halfSpace_re_gt b).inter (convex_halfSpace_re_lt c)).isPreconnected
  have e : {u : ℂ | u.re < c} \ (Icc a b ×ℂ Icc (-T) T) = ((A ∪ Bp) ∪ Bm) ∪ C := by
    ext u
    simp only [Set.mem_sdiff, mem_ofPred_eq, mem_reProdIm, mem_Icc, mem_union, mem_inter_iff, A, Bp, Bm, C]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases ha : u.re < a
      · left; left; left; exact ha
      by_cases hb : b < u.re
      · right; exact ⟨hb, h1⟩
      by_cases hT : T < u.im
      · left; left; right; exact ⟨h1, hT⟩
      left; right; refine ⟨h1, ?_⟩
      by_contra hT'
      exact h2 ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rintro (((h | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩)
      · exact ⟨by linarith, fun h' => by linarith [h'.1.1]⟩
      · exact ⟨h1, fun h' => by linarith [h'.2.2]⟩
      · exact ⟨h1, fun h' => by linarith [h'.2.1]⟩
      · exact ⟨h2, fun h' => by linarith [h'.1.2]⟩
  rw [e]
  have p1 : ((a - 1 : ℝ) + (|T| + 1 : ℝ) * I : ℂ) ∈ A ∩ Bp := by
    simp only [A, Bp, Bm, C, mem_union, mem_inter_iff, mem_ofPred_eq, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
    refine ⟨?_, ?_, ?_⟩ <;> linarith [le_abs_self T]
  have p2 : ((a - 1 : ℝ) + (-(|T| + 1) : ℝ) * I : ℂ) ∈ (A ∪ Bp) ∩ Bm := by
    simp only [A, Bp, Bm, C, mem_union, mem_inter_iff, mem_ofPred_eq, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
    refine ⟨Or.inl ?_, ?_, ?_⟩ <;> linarith [neg_abs_le T, le_abs_self T]
  have p3 : ((((b + c) / 2 : ℝ)) + (|T| + 1 : ℝ) * I : ℂ) ∈ ((A ∪ Bp) ∪ Bm) ∩ C := by
    simp only [A, Bp, Bm, C, mem_union, mem_inter_iff, mem_ofPred_eq, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
    refine ⟨Or.inl (Or.inr ⟨?_, ?_⟩), ?_, ?_⟩ <;> linarith [le_abs_self T]
  exact (((hA.union _ p1.1 p1.2 hBp).union _ p2.1 p2.2 hBm).union _ p3.1 p3.2 hC)

end LeanClassics.CauchyTransform
