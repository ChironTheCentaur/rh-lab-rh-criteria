/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/VolWeight.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import LeanClassics.VolLine
import LeanClassics.VolGreen

/-
Volchkov's criterion, converse, step 3: **the weight and its Green identity**.

For 1/2 < c ≤ 1 let s₀ = c + 1/2, s₁ = c − 1/2, K(t) = −(1/8)/(1 + 4t²) (so K″ = k, Volchkov's kernel) and
F_c(s) = (1/32)(1/(s₀ − s) + 1/(s − s₁)). The function φ_c = K + Re F_c and its σ-derivative vanish on the
line σ = c (`Ff_re_line`, `F1_re_line`, `F1_im_line`). With smooth cutoffs χ_n(t) (= 1 for |t| ≤ n, 0 for
|t| ≥ n + 1) and η_n(σ) (= 1 for σ ≤ n, 0 for σ ≥ n + 1), the weight
  ψs = Kχη + Re F_c (χη − 1) = φ_c χη − Re F_c
is C² (`contDiff_ψs`; near the poles χη ≡ 1), with Δψs = k χη + E off the poles (`lap_ψs`), where the cutoff
error E vanishes for |t| < n, σ < n and satisfies |E| ≤ C/(1/4 + t²) (`abs_Elap_le`).

`green_weight`: for f analytic on [c, X] × [−T, T] (X, T > n + 1), zero-free on the border, f(s₀) ≠ 0,
  ∫∫ log‖f‖ (k χη + E) = 2π Σ_ρ ord_ρ f · φ_c(ρ) χη(ρ) − (π/16) Re f′/f(s₀),
from `VolGreen.green_rect`, the residue of Re F_c at s₀ (`flux_re_pole`) and the analytic part at s₁.

`phi_nonpos` / `phi_neg`: φ_c(s) ≤ 0 when 3t² ≥ 1/4, strictly when moreover σ > c.
-/

open Real Set Filter Topology

noncomputable section

namespace LeanClassics.Volchkov.Green
open Complex

lemma hasDerivAt_hline {φ : ℂ → ℝ} {D : ℂ →L[ℝ] ℝ} {x t : ℝ}
    (h : HasFDerivAt φ D ((x : ℂ) + t * I)) :
    HasDerivAt (fun x' : ℝ => φ (x' + t * I)) (D 1) x := by
  have hl : HasDerivAt (fun x' : ℝ => (x' : ℂ) + t * I) 1 x := by
    simpa using (hasDerivAt_id (x : ℝ)).ofReal_comp.add_const ((t : ℂ) * I)
  exact h.comp_hasDerivAt x hl

lemma hasDerivAt_vline {φ : ℂ → ℝ} {D : ℂ →L[ℝ] ℝ} {x t : ℝ}
    (h : HasFDerivAt φ D ((x : ℂ) + t * I)) :
    HasDerivAt (fun t' : ℝ => φ (x + t' * I)) (D I) t := by
  have hl : HasDerivAt (fun t' : ℝ => (x : ℂ) + t' * I) I t := by
    simpa using ((hasDerivAt_id (t : ℝ)).ofReal_comp.mul_const I).const_add (x : ℂ)
  exact h.comp_hasDerivAt t hl

lemma hasDerivAt_hline_clm {Φ : ℂ → ℂ →L[ℝ] ℝ} {D : ℂ →L[ℝ] ℂ →L[ℝ] ℝ} {x t : ℝ} (v : ℂ)
    (h : HasFDerivAt Φ D ((x : ℂ) + t * I)) :
    HasDerivAt (fun x' : ℝ => Φ (x' + t * I) v) (D 1 v) x := by
  have hl : HasDerivAt (fun x' : ℝ => (x' : ℂ) + t * I) 1 x := by
    simpa using (hasDerivAt_id (x : ℝ)).ofReal_comp.add_const ((t : ℂ) * I)
  have := (h.comp_hasDerivAt x hl)
  exact this.clm_apply (hasDerivAt_const x v) |>.congr_deriv (by simp)

lemma hasDerivAt_vline_clm {Φ : ℂ → ℂ →L[ℝ] ℝ} {D : ℂ →L[ℝ] ℂ →L[ℝ] ℝ} {x t : ℝ} (v : ℂ)
    (h : HasFDerivAt Φ D ((x : ℂ) + t * I)) :
    HasDerivAt (fun t' : ℝ => Φ (x + t' * I) v) (D I v) t := by
  have hl : HasDerivAt (fun t' : ℝ => (x : ℂ) + t' * I) I t := by
    simpa using ((hasDerivAt_id (t : ℝ)).ofReal_comp.mul_const I).const_add (x : ℂ)
  have := (h.comp_hasDerivAt t hl)
  exact this.clm_apply (hasDerivAt_const t v) |>.congr_deriv (by simp)

/-- The Laplacian of a `C²` function from second derivatives along the two lines through a point. -/
lemma lap_of_lines {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ) {x t : ℝ} {px pt : ℝ → ℝ} {pxx ptt : ℝ}
    (hx1 : ∀ᶠ x' in 𝓝 x, HasDerivAt (fun x'' : ℝ => ψ (x'' + t * I)) (px x') x')
    (hx2 : HasDerivAt px pxx x)
    (ht1 : ∀ᶠ t' in 𝓝 t, HasDerivAt (fun t'' : ℝ => ψ (x + t'' * I)) (pt t') t')
    (ht2 : HasDerivAt pt ptt t) :
    fderiv ℝ (fderiv ℝ ψ) ((x : ℂ) + t * I) 1 1 + fderiv ℝ (fderiv ℝ ψ) ((x : ℂ) + t * I) I I
      = pxx + ptt := by
  have hd1 : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have hD : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ.fderiv_right (m := 1) (by norm_num)
  have hd2 : Differentiable ℝ (fderiv ℝ ψ) := hD.differentiable (by norm_num)
  have ex : px =ᶠ[𝓝 x] fun x' => fderiv ℝ ψ ((x' : ℂ) + t * I) 1 := by
    filter_upwards [hx1] with x' hx'
    exact hx'.unique (hasDerivAt_hline (hd1 _).hasFDerivAt)
  have et : pt =ᶠ[𝓝 t] fun t' => fderiv ℝ ψ ((x : ℂ) + t' * I) I := by
    filter_upwards [ht1] with t' ht'
    exact ht'.unique (hasDerivAt_vline (hd1 _).hasFDerivAt)
  have h1 := hasDerivAt_hline_clm (Φ := fderiv ℝ ψ) (x := x) (t := t) 1 (hd2 _).hasFDerivAt
  have h2 := hasDerivAt_vline_clm (Φ := fderiv ℝ ψ) (x := x) (t := t) I (hd2 _).hasFDerivAt
  rw [(hx2.congr_of_eventuallyEq ex.symm).unique h1, (ht2.congr_of_eventuallyEq et.symm).unique h2]

/-- **Green identity for a `C²` weight given by `ContDiff`.** -/
theorem green_rect_contDiff {f : ℂ → ℂ} {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ) {x₀ x₁ y₀ y₁ : ℝ}
    (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁)
    (hf : AnalyticOnNhd ℂ f (Rectangle (x₀ + y₀ * I) (x₁ + y₁ * I)))
    (hborder : ∀ s ∈ RectangleBorder (x₀ + y₀ * I) (x₁ + y₁ * I), f s ≠ 0)
    (Z : Finset ℂ) (hZ : ∀ s ∈ Rectangle (x₀ + y₀ * I) (x₁ + y₁ * I), f s = 0 ↔ s ∈ Z)
    (hZsub : (Z : Set ℂ) ⊆ Rectangle (x₀ + y₀ * I) (x₁ + y₁ * I)) :
    (∫ x in x₀..x₁, ∫ y in y₀..y₁, Real.log ‖f (x + y * I)‖
        * (fderiv ℝ (fderiv ℝ ψ) (x + y * I) 1 1 + fderiv ℝ (fderiv ℝ ψ) (x + y * I) I I))
      = 2 * Real.pi * ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * ψ ρ
        + flux (fun s => Real.log ‖f s‖) (fun s => (logDeriv f s).re)
            (fun s => -(logDeriv f s).im) ψ (fun s => fderiv ℝ ψ s 1) (fun s => fderiv ℝ ψ s I)
            x₀ x₁ y₀ y₁ := by
  have hd1 : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have hD : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ.fderiv_right (m := 1) (by norm_num)
  have hd2 : Differentiable ℝ (fderiv ℝ ψ) := hD.differentiable (by norm_num)
  exact green_rect (fun s => (hd1 s).hasFDerivAt) (fun s => (hd2 s).hasFDerivAt)
    (hD.continuous_fderiv (by norm_num)) hx hy hf hborder Z hZ hZsub

end LeanClassics.Volchkov.Green

namespace LeanClassics.Volchkov.Weight

/-! ### The kernel antiderivatives -/

/-- `K'' = volK`, `K = −(1/8)/(1 + 4t²)`. -/
def Kf (t : ℝ) : ℝ := -(1 / 8) / (1 + 4 * t ^ 2)
/-- `K' = t/(1 + 4t²)²`. -/
def K1 (t : ℝ) : ℝ := t / (1 + 4 * t ^ 2) ^ 2

lemma one_add_pos (t : ℝ) : 0 < 1 + 4 * t ^ 2 := by positivity

lemma hasDerivAt_Kf (t : ℝ) : HasDerivAt Kf (K1 t) t := by
  have hg : HasDerivAt (fun t : ℝ => 1 + 4 * t ^ 2) (8 * t) t := by
    have := ((hasDerivAt_pow 2 t).const_mul 4).const_add 1
    exact this.congr_deriv (by norm_num; ring)
  have := (hasDerivAt_const t (-(1 / 8 : ℝ))).div hg (one_add_pos t).ne'
  exact this.congr_deriv (by unfold K1; have := one_add_pos t; field_simp; ring)

lemma hasDerivAt_K1 (t : ℝ) : HasDerivAt K1 (volK t) t := by
  have hg : HasDerivAt (fun t : ℝ => (1 + 4 * t ^ 2) ^ 2) (2 * (1 + 4 * t ^ 2) * (8 * t)) t := by
    have h1 : HasDerivAt (fun t : ℝ => 1 + 4 * t ^ 2) (8 * t) t := by
      have := ((hasDerivAt_pow 2 t).const_mul 4).const_add 1
      exact this.congr_deriv (by norm_num; ring)
    exact (h1.pow 2).congr_deriv (by norm_num)
  have := (hasDerivAt_id t).div hg (pow_pos (one_add_pos t) 2).ne'
  exact this.congr_deriv (by unfold volK; have := one_add_pos t; simp only [id]; field_simp; ring)

lemma abs_Kf_le (t : ℝ) : |Kf t| ≤ (1 / 32) / (1 / 4 + t ^ 2) := by
  unfold Kf
  have h : (0 : ℝ) < 1 / 4 + t ^ 2 := by positivity
  rw [abs_div, abs_of_pos (one_add_pos t)]
  rw [div_le_div_iff₀ (one_add_pos t) h]; norm_num; nlinarith

lemma abs_K1_le (t : ℝ) : |K1 t| ≤ (1 / 16) / (1 / 4 + t ^ 2) := by
  unfold K1
  have h : (0 : ℝ) < 1 / 4 + t ^ 2 := by positivity
  have h2 : (0 : ℝ) < (1 + 4 * t ^ 2) ^ 2 := by positivity
  rw [abs_div, abs_of_pos h2, div_le_div_iff₀ h2 h]
  have : |t| ≤ 1 / 4 + t ^ 2 := by
    nlinarith [sq_abs t, sq_nonneg (|t| - 1 / 2)]
  nlinarith [abs_nonneg t]

/-! ### The cutoff -/

/-- `om = 1` on `x ≤ 0`, `om = 0` on `x ≥ 1`. -/
def om (x : ℝ) : ℝ := smoothTransition (1 - x)
def w1 : ℝ → ℝ := deriv om
def w2 : ℝ → ℝ := deriv w1

lemma contDiff_om {k : ℕ∞} : ContDiff ℝ k om :=
  smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

lemma contDiff_w1 : ContDiff ℝ (⊤ : ℕ∞) w1 :=
  (contDiff_infty_iff_deriv.mp contDiff_om).2

lemma contDiff_w2 : ContDiff ℝ (⊤ : ℕ∞) w2 :=
  (contDiff_infty_iff_deriv.mp contDiff_w1).2

lemma hasDerivAt_om (x : ℝ) : HasDerivAt om (w1 x) x :=
  (((contDiff_om (k := 1)).differentiable (by simp)) x).hasDerivAt

lemma hasDerivAt_w1 (x : ℝ) : HasDerivAt w1 (w2 x) x :=
  ((contDiff_w1.differentiable (by simp)) x).hasDerivAt

lemma om_of_nonpos {x : ℝ} (hx : x ≤ 0) : om x = 1 :=
  smoothTransition.one_of_one_le (by linarith)

lemma om_of_one_le {x : ℝ} (hx : 1 ≤ x) : om x = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

lemma om_nonneg (x : ℝ) : 0 ≤ om x := smoothTransition.nonneg _
lemma om_le_one (x : ℝ) : om x ≤ 1 := smoothTransition.le_one _

lemma w1_of_neg {x : ℝ} (hx : x < 0) : w1 x = 0 := by
  have : om =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [Iio_mem_nhds hx] with y hy using om_of_nonpos (le_of_lt hy)
  unfold w1; rw [this.deriv_eq]; simp

lemma w1_of_one_lt {x : ℝ} (hx : 1 < x) : w1 x = 0 := by
  have : om =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using om_of_one_le (le_of_lt hy)
  unfold w1; rw [this.deriv_eq]; simp

lemma w2_of_neg {x : ℝ} (hx : x < 0) : w2 x = 0 := by
  have : w1 =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds hx] with y hy using w1_of_neg hy
  unfold w2; rw [this.deriv_eq]; simp

lemma w2_of_one_lt {x : ℝ} (hx : 1 < x) : w2 x = 0 := by
  have : w1 =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using w1_of_one_lt hy
  unfold w2; rw [this.deriv_eq]; simp

lemma exists_bound_of_cont_supp {g : ℝ → ℝ} (hg : Continuous g)
    (h0 : ∀ x < 0, g x = 0) (h1 : ∀ x, 1 < x → g x = 0) : ∃ M, 0 ≤ M ∧ ∀ x, |g x| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hg.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx0 : x < 0
  · rw [h0 x hx0]; simp
  by_cases hx1 : 1 < x
  · rw [h1 x hx1]; simp
  have := hM x ⟨not_lt.mp hx0, not_lt.mp hx1⟩
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

/-- A common bound `B ≥ 1` for `|w1|`, `|w2|` and the products below. -/
lemma exists_wbound : ∃ M, 1 ≤ M ∧ ∀ x, |w1 x| ≤ M ∧ |w2 x| ≤ M := by
  obtain ⟨M1, h1, hM1⟩ := exists_bound_of_cont_supp contDiff_w1.continuous
    (fun x hx => w1_of_neg hx) (fun x hx => w1_of_one_lt hx)
  obtain ⟨M2, h2, hM2⟩ := exists_bound_of_cont_supp contDiff_w2.continuous
    (fun x hx => w2_of_neg hx) (fun x hx => w2_of_one_lt hx)
  refine ⟨max 1 (max M1 M2), le_max_left _ _, fun x => ⟨?_, ?_⟩⟩
  · exact (hM1 x).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hM2 x).trans ((le_max_right _ _).trans (le_max_right _ _))

def wB : ℝ := exists_wbound.choose
lemma one_le_wB : 1 ≤ wB := exists_wbound.choose_spec.1
lemma abs_w1_le (x : ℝ) : |w1 x| ≤ wB := (exists_wbound.choose_spec.2 x).1
lemma abs_w2_le (x : ℝ) : |w2 x| ≤ wB := (exists_wbound.choose_spec.2 x).2
lemma abs_om_le (x : ℝ) : |om x| ≤ 1 := by
  rw [abs_of_nonneg (om_nonneg x)]; exact om_le_one x

/-! ### Cutoffs in `t` and `σ` -/

variable (n : ℝ)

def χ (t : ℝ) : ℝ := om (t - n) * om (-t - n)
def χ1 (t : ℝ) : ℝ := w1 (t - n) * om (-t - n) - om (t - n) * w1 (-t - n)
def χ2 (t : ℝ) : ℝ := w2 (t - n) * om (-t - n) - 2 * (w1 (t - n) * w1 (-t - n)) + om (t - n) * w2 (-t - n)
def η (x : ℝ) : ℝ := om (x - n)
def η1 (x : ℝ) : ℝ := w1 (x - n)
def η2 (x : ℝ) : ℝ := w2 (x - n)

lemma hasDerivAt_χ (t : ℝ) : HasDerivAt (χ n) (χ1 n t) t := by
  have ha := (hasDerivAt_om (t - n)).comp t ((hasDerivAt_id t).sub_const n)
  have hb := (hasDerivAt_om (-t - n)).comp t ((hasDerivAt_neg t).sub_const n)
  exact (ha.mul hb).congr_deriv (by unfold χ1; simp; ring)

lemma hasDerivAt_χ1 (t : ℝ) : HasDerivAt (χ1 n) (χ2 n t) t := by
  have ha := (hasDerivAt_om (t - n)).comp t ((hasDerivAt_id t).sub_const n)
  have hb := (hasDerivAt_om (-t - n)).comp t ((hasDerivAt_neg t).sub_const n)
  have ha' := (hasDerivAt_w1 (t - n)).comp t ((hasDerivAt_id t).sub_const n)
  have hb' := (hasDerivAt_w1 (-t - n)).comp t ((hasDerivAt_neg t).sub_const n)
  exact ((ha'.mul hb).sub (ha.mul hb')).congr_deriv (by unfold χ2; simp; ring)

lemma hasDerivAt_η (x : ℝ) : HasDerivAt (η n) (η1 n x) x := by
  have := (hasDerivAt_om (x - n)).comp x ((hasDerivAt_id x).sub_const n)
  exact this.congr_deriv (mul_one _)

lemma hasDerivAt_η1 (x : ℝ) : HasDerivAt (η1 n) (η2 n x) x := by
  have := (hasDerivAt_w1 (x - n)).comp x ((hasDerivAt_id x).sub_const n)
  exact this.congr_deriv (mul_one _)

lemma contDiff_χ : ContDiff ℝ 2 (χ n) := by
  have h := contDiff_om (k := 2)
  exact (h.comp (contDiff_id.sub contDiff_const)).mul (h.comp (contDiff_neg.sub contDiff_const))

lemma contDiff_η : ContDiff ℝ 2 (η n) := by
  have h := contDiff_om (k := 2)
  exact h.comp (contDiff_id.sub contDiff_const)

variable {n}

lemma χ_of_lt {t : ℝ} (ht : |t| < n) : χ n t = 1 ∧ χ1 n t = 0 ∧ χ2 n t = 0 := by
  have h1 : t - n < 0 := by linarith [le_abs_self t]
  have h2 : -t - n < 0 := by linarith [neg_abs_le t]
  simp [χ, χ1, χ2, om_of_nonpos h1.le, om_of_nonpos h2.le, w1_of_neg h1, w1_of_neg h2,
    w2_of_neg h1, w2_of_neg h2]

lemma χ_of_gt {t : ℝ} (ht : n + 1 < |t|) : χ n t = 0 ∧ χ1 n t = 0 ∧ χ2 n t = 0 := by
  rcases le_or_gt 0 t with h | h
  · rw [abs_of_nonneg h] at ht
    have h1 : 1 < t - n := by linarith
    simp [χ, χ1, χ2, om_of_one_le h1.le, w1_of_one_lt h1, w2_of_one_lt h1]
  · rw [abs_of_neg h] at ht
    have h1 : 1 < -t - n := by linarith
    simp [χ, χ1, χ2, om_of_one_le h1.le, w1_of_one_lt h1, w2_of_one_lt h1]

lemma η_of_lt {x : ℝ} (hx : x < n) : η n x = 1 ∧ η1 n x = 0 ∧ η2 n x = 0 := by
  have h1 : x - n < 0 := by linarith
  simp [η, η1, η2, om_of_nonpos h1.le, w1_of_neg h1, w2_of_neg h1]

lemma η_of_gt {x : ℝ} (hx : n + 1 < x) : η n x = 0 ∧ η1 n x = 0 ∧ η2 n x = 0 := by
  have h1 : 1 < x - n := by linarith
  simp [η, η1, η2, om_of_one_le h1.le, w1_of_one_lt h1, w2_of_one_lt h1]

/-- The common bound for the cutoffs and their derivatives. -/
def cB : ℝ := 4 * wB ^ 2

lemma one_le_cB : 1 ≤ cB := by unfold cB; nlinarith [one_le_wB]

lemma χ_bounds (t : ℝ) : 0 ≤ χ n t ∧ χ n t ≤ 1 ∧ |χ1 n t| ≤ cB ∧ |χ2 n t| ≤ cB := by
  have a0 := om_nonneg (t - n); have a1 := om_le_one (t - n)
  have b0 := om_nonneg (-t - n); have b1 := om_le_one (-t - n)
  have hB := one_le_wB
  refine ⟨mul_nonneg a0 b0, by simpa [χ] using mul_le_mul a1 b1 b0 zero_le_one, ?_, ?_⟩
  · unfold χ1 cB
    have e1 := abs_w1_le (t - n); have e2 := abs_w1_le (-t - n)
    calc |w1 (t - n) * om (-t - n) - om (t - n) * w1 (-t - n)|
        ≤ |w1 (t - n)| * |om (-t - n)| + |om (t - n)| * |w1 (-t - n)| := by
          rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
      _ ≤ wB * 1 + 1 * wB := by
          gcongr
          · exact abs_om_le _
          · exact abs_om_le _
      _ ≤ 4 * wB ^ 2 := by nlinarith
  · unfold χ2 cB
    have e1 := abs_w1_le (t - n); have e2 := abs_w1_le (-t - n)
    have f1 := abs_w2_le (t - n); have f2 := abs_w2_le (-t - n)
    calc |w2 (t - n) * om (-t - n) - 2 * (w1 (t - n) * w1 (-t - n)) + om (t - n) * w2 (-t - n)|
        ≤ |w2 (t - n)| * |om (-t - n)| + 2 * (|w1 (t - n)| * |w1 (-t - n)|)
            + |om (t - n)| * |w2 (-t - n)| := by
          rw [← abs_mul, ← abs_mul, ← abs_mul]
          refine (abs_add_le _ _).trans ?_
          gcongr
          refine (abs_sub _ _).trans ?_
          rw [abs_mul (2 : ℝ), abs_two]
      _ ≤ wB * 1 + 2 * (wB * wB) + 1 * wB := by
          gcongr
          · exact abs_om_le _
          · exact abs_om_le _
      _ ≤ 4 * wB ^ 2 := by nlinarith

lemma η_bounds (x : ℝ) : 0 ≤ η n x ∧ η n x ≤ 1 ∧ |η1 n x| ≤ cB ∧ |η2 n x| ≤ cB := by
  have hB := one_le_wB
  refine ⟨om_nonneg _, om_le_one _, (abs_w1_le _).trans ?_, (abs_w2_le _).trans ?_⟩ <;>
    unfold cB <;> nlinarith


/-! ### The rational part `F_c` -/

open Complex MeasureTheory

section F
variable (c : ℝ)

def s0 : ℂ := (c : ℂ) + 1 / 2
def s1 : ℂ := (c : ℂ) - 1 / 2

def Ff (s : ℂ) : ℂ := (1 / 32) * ((s0 c - s)⁻¹ + (s - s1 c)⁻¹)
def F1 (s : ℂ) : ℂ := (1 / 32) * (((s0 c - s) ^ 2)⁻¹ - ((s - s1 c) ^ 2)⁻¹)
def F2 (s : ℂ) : ℂ := (1 / 32) * (2 * ((s0 c - s) ^ 3)⁻¹ + 2 * ((s - s1 c) ^ 3)⁻¹)

variable {c}

lemma hasDerivAt_Ff {s : ℂ} (h0 : s ≠ s0 c) (h1 : s ≠ s1 c) : HasDerivAt (Ff c) (F1 c s) s := by
  have a0 : s0 c - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h0)
  have a1 : s - s1 c ≠ 0 := sub_ne_zero.mpr h1
  have ha := ((hasDerivAt_id s).const_sub (s0 c)).inv a0
  have hb := ((hasDerivAt_id s).sub_const (s1 c)).inv a1
  exact ((ha.add hb).const_mul (1 / 32 : ℂ)).congr_deriv (by
    unfold F1; simp only [id]; field_simp; ring)

lemma hasDerivAt_F1 {s : ℂ} (h0 : s ≠ s0 c) (h1 : s ≠ s1 c) : HasDerivAt (F1 c) (F2 c s) s := by
  have a0 : (s0 c - s) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm h0))
  have a1 : (s - s1 c) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr h1)
  have b0 : s0 c - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h0)
  have b1 : s - s1 c ≠ 0 := sub_ne_zero.mpr h1
  have ha := (((hasDerivAt_id s).const_sub (s0 c)).pow 2).inv a0
  have hb := (((hasDerivAt_id s).sub_const (s1 c)).pow 2).inv a1
  exact ((ha.sub hb).const_mul (1 / 32 : ℂ)).congr_deriv (by
    unfold F2; simp only [id]; norm_num; field_simp; ring)

/-- Derivative of `Re g` along a real line. -/
lemma line_re {g : ℂ → ℂ} {d : ℂ} {L : ℝ → ℂ} {L' : ℂ} {x : ℝ} (hg : HasDerivAt g d (L x))
    (hL : HasDerivAt L L' x) : HasDerivAt (fun y => (g (L y)).re) (d * L').re x := by
  have h := hg.comp x hL
  have := reCLM.hasFDerivAt.comp_hasDerivAt x h
  exact this

lemma hasDerivAt_hl (x t : ℝ) : HasDerivAt (fun y : ℝ => (y : ℂ) + t * I) 1 x := by
  simpa using (hasDerivAt_id (x : ℝ)).ofReal_comp.add_const ((t : ℂ) * I)

lemma hasDerivAt_vl (x t : ℝ) : HasDerivAt (fun y : ℝ => (x : ℂ) + y * I) I t := by
  simpa using ((hasDerivAt_id (t : ℝ)).ofReal_comp.mul_const I).const_add (x : ℂ)

/-- Points away from both poles. -/
def Off (c : ℝ) (s : ℂ) : Prop := s ≠ s0 c ∧ s ≠ s1 c

lemma isOpen_off : IsOpen {s : ℂ | Off c s} :=
  (isOpen_ne.inter isOpen_ne)

lemma off_eventually_h {x t : ℝ} (h : Off c ((x : ℂ) + t * I)) :
    ∀ᶠ y : ℝ in 𝓝 x, Off c ((y : ℂ) + t * I) :=
  (hasDerivAt_hl x t).continuousAt.eventually (isOpen_off.mem_nhds h)

lemma off_eventually_v {x t : ℝ} (h : Off c ((x : ℂ) + t * I)) :
    ∀ᶠ y : ℝ in 𝓝 t, Off c ((x : ℂ) + y * I) :=
  (hasDerivAt_vl x t).continuousAt.eventually (isOpen_off.mem_nhds h)

end F


/-! ### The weight -/

open LeanClassics.Volchkov.Green

lemma contDiff_Kf : ContDiff ℝ 2 Kf :=
  contDiff_const.div (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2)))
    (fun t => (one_add_pos t).ne')

section psi
variable (c n : ℝ)

/-- The smoothed weight `ψs = Kχη + Re F_c (χη − 1)`; it equals `(K + Re F_c)χη − Re F_c`. -/
def ψs (s : ℂ) : ℝ := Kf s.im * χ n s.im * η n s.re + (Ff c s).re * (χ n s.im * η n s.re - 1)

/-- The part of `Δψs` coming from derivatives of the cutoffs. -/
def Elap (s : ℂ) : ℝ :=
  Kf s.im * χ n s.im * η2 n s.re + 2 * K1 s.im * χ1 n s.im * η n s.re + Kf s.im * χ2 n s.im * η n s.re
  + 2 * (F1 c s).re * χ n s.im * η1 n s.re - 2 * (F1 c s).im * χ1 n s.im * η n s.re
  + (Ff c s).re * (χ n s.im * η2 n s.re + χ2 n s.im * η n s.re)

variable {c n}

lemma ψs_apply (x t : ℝ) : ψs c n ((x : ℂ) + t * I)
    = Kf t * χ n t * η n x + (Ff c ((x : ℂ) + t * I)).re * (χ n t * η n x - 1) := by
  simp [ψs]

lemma contDiffAt_reFf {s : ℂ} (h : Off c s) : ContDiffAt ℝ 2 (fun s => (Ff c s).re) s := by
  have a0 : s0 c - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h.1)
  have a1 : s - s1 c ≠ 0 := sub_ne_zero.mpr h.2
  have hF : ContDiffAt ℝ 2 (Ff c) s := by
    unfold Ff
    exact contDiffAt_const.mul
      (((contDiffAt_const.sub contDiffAt_id).inv a0).add ((contDiffAt_id.sub contDiffAt_const).inv a1))
  exact reCLM.contDiff.contDiffAt.comp s hF

lemma contDiff_cut : ContDiff ℝ 2 (fun s : ℂ => χ n s.im * η n s.re) :=
  ((contDiff_χ n).comp imCLM.contDiff).mul ((contDiff_η n).comp reCLM.contDiff)

lemma contDiff_Kpart : ContDiff ℝ 2 (fun s : ℂ => Kf s.im * χ n s.im * η n s.re) :=
  ((contDiff_Kf.comp imCLM.contDiff).mul ((contDiff_χ n).comp imCLM.contDiff)).mul
    ((contDiff_η n).comp reCLM.contDiff)

lemma cut_eq_one_near {s : ℂ} (h : |s.im| < n ∧ s.re < n) :
    ∀ᶠ s' in 𝓝 s, χ n s'.im * η n s'.re = 1 := by
  have hU : IsOpen {s : ℂ | |s.im| < n ∧ s.re < n} :=
    (isOpen_lt (continuous_abs.comp continuous_im) continuous_const).inter
      (isOpen_lt continuous_re continuous_const)
  filter_upwards [hU.mem_nhds h] with s' hs'
  rw [(χ_of_lt hs'.1).1, (η_of_lt hs'.2).1, mul_one]

lemma poles_inside (hc : c ≤ 1) (hn : 2 ≤ n) {s : ℂ} (h : ¬ Off c s) : |s.im| < n ∧ s.re < n := by
  unfold Off at h
  rw [not_and_or, not_not, not_not] at h
  rcases h with rfl | rfl <;> simp [s0, s1] <;> constructor <;> linarith

theorem contDiff_ψs (hc : c ≤ 1) (hn : 2 ≤ n) : ContDiff ℝ 2 (ψs c n) := by
  rw [contDiff_iff_contDiffAt]
  intro s
  by_cases hs : Off c s
  · exact (contDiff_Kpart (n := n)).contDiffAt.add
      ((contDiffAt_reFf hs).mul (contDiff_cut.contDiffAt.sub contDiffAt_const))
  · refine (contDiff_Kpart (n := n)).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [cut_eq_one_near (poles_inside hc hn hs)] with s' hs'
    simp only [ψs]; rw [hs']; ring

lemma hasDerivAt_ψs_h {x t : ℝ} (hy : Off c ((x : ℂ) + t * I)) :
    HasDerivAt (fun x'' : ℝ => ψs c n (x'' + t * I))
      (Kf t * χ n t * η1 n x + (F1 c (x + t * I)).re * (χ n t * η n x - 1)
        + (Ff c (x + t * I)).re * (χ n t * η1 n x)) x := by
  have e : (fun x'' : ℝ => ψs c n (x'' + t * I)) = fun x'' : ℝ =>
      Kf t * χ n t * η n x'' + (Ff c (x'' + t * I)).re * (χ n t * η n x'' - 1) := by
    funext x''; exact ψs_apply x'' t
  rw [e]
  exact (((hasDerivAt_η n x).const_mul (Kf t * χ n t)).add
    ((line_re (L := fun y : ℝ => (y : ℂ) + t * I) (hasDerivAt_Ff hy.1 hy.2) (hasDerivAt_hl x t)).mul
      (((hasDerivAt_η n x).const_mul (χ n t)).sub_const 1))).congr_deriv (by simp; ring)

lemma hasDerivAt_ψs_v {x t : ℝ} (hy : Off c ((x : ℂ) + t * I)) :
    HasDerivAt (fun t'' : ℝ => ψs c n (x + t'' * I))
      ((K1 t * χ n t + Kf t * χ1 n t) * η n x + (F1 c (x + t * I) * I).re * (χ n t * η n x - 1)
        + (Ff c (x + t * I)).re * (χ1 n t * η n x)) t := by
  have e : (fun t'' : ℝ => ψs c n (x + t'' * I)) = fun t'' : ℝ =>
      Kf t'' * χ n t'' * η n x + (Ff c (x + t'' * I)).re * (χ n t'' * η n x - 1) := by
    funext t''; exact ψs_apply x t''
  rw [e]
  exact ((((hasDerivAt_Kf t).mul (hasDerivAt_χ n t)).mul_const (η n x)).add
    ((line_re (L := fun y : ℝ => (x : ℂ) + y * I) (hasDerivAt_Ff hy.1 hy.2) (hasDerivAt_vl x t)).mul
      (((hasDerivAt_χ n t).mul_const (η n x)).sub_const 1))).congr_deriv (by ring)

/-- **The Laplacian of the weight** away from the two poles. -/
theorem lap_ψs (hc : c ≤ 1) (hn : 2 ≤ n) {x t : ℝ} (h : Off c ((x : ℂ) + t * I)) :
    fderiv ℝ (fderiv ℝ (ψs c n)) ((x : ℂ) + t * I) 1 1
      + fderiv ℝ (fderiv ℝ (ψs c n)) ((x : ℂ) + t * I) I I
      = volK t * χ n t * η n x + Elap c n ((x : ℂ) + t * I) := by
  have hx1 : ∀ᶠ y : ℝ in 𝓝 x, HasDerivAt (fun x'' : ℝ => ψs c n (x'' + t * I))
      (Kf t * χ n t * η1 n y + (F1 c (y + t * I)).re * (χ n t * η n y - 1)
        + (Ff c (y + t * I)).re * (χ n t * η1 n y)) y := by
    filter_upwards [off_eventually_h h] with y hy using hasDerivAt_ψs_h hy
  have hx2 := (((hasDerivAt_η1 n x).const_mul (Kf t * χ n t)).add
      ((line_re (L := fun y : ℝ => (y : ℂ) + t * I) (hasDerivAt_F1 h.1 h.2) (hasDerivAt_hl x t)).mul
        (((hasDerivAt_η n x).const_mul (χ n t)).sub_const 1))).add
      ((line_re (L := fun y : ℝ => (y : ℂ) + t * I) (hasDerivAt_Ff h.1 h.2) (hasDerivAt_hl x t)).mul
        ((hasDerivAt_η1 n x).const_mul (χ n t)))
  have ht1 : ∀ᶠ y : ℝ in 𝓝 t, HasDerivAt (fun t'' : ℝ => ψs c n (x + t'' * I))
      ((K1 y * χ n y + Kf y * χ1 n y) * η n x + (F1 c (x + y * I) * I).re * (χ n y * η n x - 1)
        + (Ff c (x + y * I)).re * (χ1 n y * η n x)) y := by
    filter_upwards [off_eventually_v h] with y hy using hasDerivAt_ψs_v hy
  have ht2 := ((((hasDerivAt_K1 t).mul (hasDerivAt_χ n t)).add
      ((hasDerivAt_Kf t).mul (hasDerivAt_χ1 n t))).mul_const (η n x)).add
      ((line_re (L := fun y : ℝ => (x : ℂ) + y * I) (g := fun s => F1 c s * I)
        ((hasDerivAt_F1 h.1 h.2).mul_const I) (hasDerivAt_vl x t)).mul
        (((hasDerivAt_χ n t).mul_const (η n x)).sub_const 1)) |>.add
      ((line_re (L := fun y : ℝ => (x : ℂ) + y * I) (hasDerivAt_Ff h.1 h.2) (hasDerivAt_vl x t)).mul
        ((hasDerivAt_χ1 n t).mul_const (η n x)))
  rw [lap_of_lines (contDiff_ψs hc hn) hx1 hx2 ht1 ht2]
  simp only [Elap, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, one_re, one_im]
  ring_nf

lemma fderiv_ψs_one (hc : c ≤ 1) (hn : 2 ≤ n) {x t : ℝ} (h : Off c ((x : ℂ) + t * I)) :
    fderiv ℝ (ψs c n) ((x : ℂ) + t * I) 1
      = Kf t * χ n t * η1 n x + (F1 c (x + t * I)).re * (χ n t * η n x - 1)
        + (Ff c (x + t * I)).re * (χ n t * η1 n x) :=
  (hasDerivAt_hline (((contDiff_ψs hc hn).differentiable (by norm_num)) _).hasFDerivAt).unique
    (hasDerivAt_ψs_h h)

lemma fderiv_ψs_I (hc : c ≤ 1) (hn : 2 ≤ n) {x t : ℝ} (h : Off c ((x : ℂ) + t * I)) :
    fderiv ℝ (ψs c n) ((x : ℂ) + t * I) I
      = (K1 t * χ n t + Kf t * χ1 n t) * η n x + (F1 c (x + t * I) * I).re * (χ n t * η n x - 1)
        + (Ff c (x + t * I)).re * (χ1 n t * η n x) :=
  (hasDerivAt_vline (((contDiff_ψs hc hn).differentiable (by norm_num)) _).hasFDerivAt).unique
    (hasDerivAt_ψs_v h)

/-! ### On the left edge `σ = c` -/

lemma s0_sub_line (t : ℝ) : s0 c - ((c : ℂ) + t * I) = 1 / 2 - t * I := by unfold s0; ring
lemma line_sub_s1 (t : ℝ) : ((c : ℂ) + t * I) - s1 c = 1 / 2 + t * I := by unfold s1; ring

lemma Ff_re_line (t : ℝ) : Kf t + (Ff c ((c : ℂ) + t * I)).re = 0 := by
  unfold Ff; rw [s0_sub_line, line_sub_s1]
  have : ((1 / 32 : ℂ) * ((1 / 2 - t * I)⁻¹ + (1 / 2 + t * I)⁻¹)).re = 1 / (8 * (1 + 4 * t ^ 2)) := by
    simp [inv_re, inv_im, normSq]; field_simp; ring
  rw [this]; unfold Kf; have := one_add_pos t; field_simp; ring

lemma F1_re_line (t : ℝ) : (F1 c ((c : ℂ) + t * I)).re = 0 := by
  unfold F1; rw [s0_sub_line, line_sub_s1]
  simp [inv_re, inv_im, normSq, pow_two]; field_simp; ring

lemma F1_im_line (t : ℝ) : (F1 c ((c : ℂ) + t * I)).im = K1 t := by
  unfold F1 K1; rw [s0_sub_line, line_sub_s1]
  simp [inv_re, inv_im, normSq, pow_two]; field_simp; ring

/-! ### The weight on the border -/

/-- On the border the weight is `−Re F_c` to first order. -/
structure BorderVal (c n : ℝ) (b : ℂ) : Prop where
  off : Off c b
  val : ψs c n b = -(Ff c b).re
  dx : fderiv ℝ (ψs c n) b 1 = -(F1 c b).re
  dt : fderiv ℝ (ψs c n) b I = (F1 c b).im

lemma off_of_re {b : ℂ} (h0 : b.re ≠ c + 1 / 2) (h1 : b.re ≠ c - 1 / 2) : Off c b := by
  constructor
  · intro h; apply h0; rw [h]; simp [s0]
  · intro h; apply h1; rw [h]; simp [s1]

lemma off_of_im {b : ℂ} (h : b.im ≠ 0) : Off c b := by
  constructor
  · intro h'; apply h; rw [h']; simp [s0]
  · intro h'; apply h; rw [h']; simp [s1]

lemma borderVal_left (hc : c ≤ 1) (hn : 2 ≤ n) (t : ℝ) : BorderVal c n ((c : ℂ) + t * I) := by
  have hoff : Off c ((c : ℂ) + t * I) := off_of_re (by simp) (by simp; intro h; linarith)
  obtain ⟨e0, e1, -⟩ := η_of_lt (n := n) (x := c) (by linarith)
  have hK := Ff_re_line (c := c) t
  have hr := F1_re_line (c := c) t
  have hi := F1_im_line (c := c) t
  refine ⟨hoff, ?_, ?_, ?_⟩
  · rw [ψs_apply, e0]; linear_combination χ n t * hK
  · rw [fderiv_ψs_one hc hn hoff, e0, e1, hr]; ring
  · rw [fderiv_ψs_I hc hn hoff, e0, mul_re, I_re, I_im, hi, hr]
    linear_combination χ1 n t * hK

lemma borderVal_right (hc : c ≤ 1) (hn : 2 ≤ n) {X : ℝ} (hX : n + 1 < X) (t : ℝ) :
    BorderVal c n ((X : ℂ) + t * I) := by
  have hoff : Off c ((X : ℂ) + t * I) := off_of_re (by simp; linarith) (by simp; linarith)
  obtain ⟨e0, e1, -⟩ := η_of_gt (n := n) hX
  refine ⟨hoff, ?_, ?_, ?_⟩
  · rw [ψs_apply, e0]; ring
  · rw [fderiv_ψs_one hc hn hoff, e0, e1]; ring
  · rw [fderiv_ψs_I hc hn hoff, e0, mul_re, I_re, I_im]; ring

lemma borderVal_hor (hc : c ≤ 1) (hn : 2 ≤ n) {T : ℝ} (hT : n + 1 < |T|) (x : ℝ) :
    BorderVal c n ((x : ℂ) + T * I) := by
  have hT0 : T ≠ 0 := by intro h; rw [h] at hT; simp at hT; linarith
  have hoff : Off c ((x : ℂ) + T * I) := off_of_im (by simpa using hT0)
  obtain ⟨e0, e1, -⟩ := χ_of_gt (n := n) hT
  refine ⟨hoff, ?_, ?_, ?_⟩
  · rw [ψs_apply, e0]; ring
  · rw [fderiv_ψs_one hc hn hoff, e0]; ring
  · rw [fderiv_ψs_I hc hn hoff, e0, e1, mul_re, I_re, I_im]; ring

/-! ### Flux bookkeeping -/

lemma flux_congr {u ux ut φ φx φt φ' φx' φt' : ℂ → ℝ} {x₀ x₁ y₀ y₁ : ℝ}
    (h : ∀ s ∈ RectangleBorder (x₀ + y₀ * I) (x₁ + y₁ * I),
      φ s = φ' s ∧ φx s = φx' s ∧ φt s = φt' s) :
    flux u ux ut φ φx φt x₀ x₁ y₀ y₁ = flux u ux ut φ' φx' φt' x₀ x₁ y₀ y₁ := by
  unfold flux
  have hr := fun (y : ℝ) (hy : y ∈ Set.uIcc y₀ y₁) => h _ (right_mem_border (x₀ := x₀) (y := y) hy)
  have hl := fun (y : ℝ) (hy : y ∈ Set.uIcc y₀ y₁) => h _ (left_mem_border (x₁ := x₁) (y := y) hy)
  have ht := fun (x : ℝ) (hx : x ∈ Set.uIcc x₀ x₁) => h _ (top_mem_border (y₀ := y₀) (x := x) hx)
  have hb := fun (x : ℝ) (hx : x ∈ Set.uIcc x₀ x₁) => h _ (bot_mem_border (y₁ := y₁) (x := x) hx)
  congr 1
  · congr 1
    · congr 1
      · refine intervalIntegral.integral_congr (fun y hy => ?_)
        rw [(hr y hy).1, (hr y hy).2.1]
      · refine intervalIntegral.integral_congr (fun y hy => ?_)
        rw [(hl y hy).1, (hl y hy).2.1]
    · refine intervalIntegral.integral_congr (fun x hx => ?_)
      rw [(ht x hx).1, (ht x hx).2.2]
  · refine intervalIntegral.integral_congr (fun x hx => ?_)
    rw [(hb x hx).1, (hb x hx).2.2]

lemma flux_zero {u ux ut : ℂ → ℝ} {x₀ x₁ y₀ y₁ : ℝ} :
    flux u ux ut (fun _ => 0) (fun _ => 0) (fun _ => 0) x₀ x₁ y₀ y₁ = 0 := by
  simp [flux]

lemma cont_u {f : ℂ → ℂ} {b : ℂ} (hf : AnalyticAt ℂ f b) (hfb : f b ≠ 0) :
    ContinuousAt (fun s => Real.log ‖f s‖) b ∧ ContinuousAt (fun s => (logDeriv f s).re) b
      ∧ ContinuousAt (fun s => -(logDeriv f s).im) b := by
  have hc := hf.continuousAt
  have hL : ContinuousAt (logDeriv f) b := by
    unfold logDeriv
    exact (hf.deriv.continuousAt).div hc hfb
  exact ⟨hc.norm.log (norm_ne_zero_iff.mpr hfb), continuous_re.continuousAt.comp hL,
    (continuous_im.continuousAt.comp hL).neg⟩

lemma cont_h {h : ℂ → ℂ} {b : ℂ} (hh : AnalyticAt ℂ h b) :
    ContinuousAt (fun s => (h s).re) b ∧ ContinuousAt (fun s => (deriv h s).re) b
      ∧ ContinuousAt (fun s => -(deriv h s).im) b :=
  ⟨continuous_re.continuousAt.comp hh.continuousAt,
    continuous_re.continuousAt.comp hh.deriv.continuousAt,
    (continuous_im.continuousAt.comp hh.deriv.continuousAt).neg⟩

lemma deriv_pole {A z s : ℂ} (h : s ≠ z) : deriv (fun s => A / (s - z)) s = -A / (s - z) ^ 2 := by
  have hz : s - z ≠ 0 := sub_ne_zero.mpr h
  have : HasDerivAt (fun s => A / (s - z)) (-A / (s - z) ^ 2) s :=
    ((hasDerivAt_const s A).div ((hasDerivAt_id s).sub_const z) hz).congr_deriv (by simp [neg_div])
  exact this.deriv

lemma analyticAt_pole {A z s : ℂ} (h : s ≠ z) : AnalyticAt ℂ (fun s => A / (s - z)) s :=
  analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr h)

lemma Ff_eq_poles (s : ℂ) : Ff c s = (-1 / 32 : ℂ) / (s - s0 c) + (1 / 32 : ℂ) / (s - s1 c) := by
  unfold Ff
  rw [show s - s0 c = -(s0 c - s) by ring, div_neg, div_eq_mul_inv, div_eq_mul_inv]
  ring

lemma F1_eq_poles {s : ℂ} (h : Off c s) :
    F1 c s = deriv (fun s => (-1 / 32 : ℂ) / (s - s0 c)) s + deriv (fun s => (1 / 32 : ℂ) / (s - s1 c)) s := by
  rw [deriv_pole h.1, deriv_pole h.2]
  unfold F1
  rw [show (s - s0 c) ^ 2 = (s0 c - s) ^ 2 by ring]
  ring

/-- **Green's identity for the weight `ψs`** on `[c, X] × [−T, T]`. -/
theorem green_weight {f : ℂ → ℂ} {X T : ℝ} (hc : c ≤ 1) (hn : 2 ≤ n) (hX : n + 1 < X) (hT : n + 1 < T)
    (hf : AnalyticOnNhd ℂ f (Rectangle ((c : ℂ) + ((-T : ℝ) : ℂ) * I) ((X : ℂ) + (T : ℂ) * I)))
    (hborder : ∀ s ∈ RectangleBorder ((c : ℂ) + ((-T : ℝ) : ℂ) * I) ((X : ℂ) + (T : ℂ) * I), f s ≠ 0)
    (Z : Finset ℂ) (hZ : ∀ s ∈ Rectangle ((c : ℂ) + ((-T : ℝ) : ℂ) * I) ((X : ℂ) + (T : ℂ) * I), f s = 0 ↔ s ∈ Z)
    (hZsub : (Z : Set ℂ) ⊆ Rectangle ((c : ℂ) + ((-T : ℝ) : ℂ) * I) ((X : ℂ) + (T : ℂ) * I)) (hf0 : f (s0 c) ≠ 0) :
    (∫ x in c..X, ∫ y in (-T)..T, Real.log ‖f (x + y * I)‖
        * (volK y * χ n y * η n x + Elap c n (x + y * I)))
      = 2 * Real.pi * ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ)
          * ((Kf ρ.im + (Ff c ρ).re) * χ n ρ.im * η n ρ.re)
        - Real.pi / 16 * (logDeriv f (s0 c)).re := by
  have hcX : c ≤ X := by linarith
  have hTT : -T ≤ T := by linarith
  have hT' : n + 1 < |T| := by rw [abs_of_pos (by linarith)]; exact hT
  have hT'' : n + 1 < |-T| := by rwa [abs_neg]
  have hBR := rectangleBorder_subset_rectangle ((c : ℂ) + (-T : ℝ) * I) ((X : ℂ) + T * I)
  -- border values
  have hBV : ∀ b ∈ RectangleBorder ((c : ℂ) + (-T : ℝ) * I) ((X : ℂ) + T * I), BorderVal c n b := by
    intro b hb
    have hb' : b = (b.re : ℂ) + (b.im : ℂ) * I := (re_add_im b).symm
    simp only [RectangleBorder, mem_union, mem_reProdIm, mem_singleton_iff, add_re, ofReal_re,
      mul_re, I_re, I_im, ofReal_im, add_im, mul_im] at hb
    rcases hb with ((⟨-, h⟩ | ⟨h, -⟩) | ⟨-, h⟩) | ⟨h, -⟩
    · rw [hb']; simp at h; rw [h]; exact borderVal_hor hc hn hT'' _
    · rw [hb']; simp at h; rw [h]; exact borderVal_left hc hn _
    · rw [hb']; simp at h; rw [h]; exact borderVal_hor hc hn hT' _
    · rw [hb']; simp at h; rw [h]; exact borderVal_right hc hn hX _
  -- Green
  have G := green_rect_contDiff (f := f) (contDiff_ψs hc hn) hcX hTT hf hborder Z hZ hZsub
  -- the Laplacian, off two vertical lines
  have hLHS : (∫ x in c..X, ∫ y in (-T)..T, Real.log ‖f (x + y * I)‖
        * (volK y * χ n y * η n x + Elap c n (x + y * I)))
      = ∫ x in c..X, ∫ y in (-T)..T, Real.log ‖f (x + y * I)‖
        * (fderiv ℝ (fderiv ℝ (ψs c n)) (x + y * I) 1 1
          + fderiv ℝ (fderiv ℝ (ψs c n)) (x + y * I) I I) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hfin : ({c + 1 / 2, c - 1 / 2} : Set ℝ).Countable := (Set.toFinite _).countable
    filter_upwards [hfin.ae_notMem volume] with x hx _
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hx
    refine intervalIntegral.integral_congr (fun y _ => ?_)
    rw [lap_ψs hc hn (off_of_re (by simpa using hx.1) (by simpa using hx.2))]
  -- the flux
  set A : ℂ := -1 / 32
  set g : ℂ → ℂ := fun s => (1 / 32 : ℂ) / (s - s1 c)
  set P : ℂ → ℂ := fun s => A / (s - s0 c)
  have hP : ∀ b ∈ RectangleBorder ((c : ℂ) + (-T : ℝ) * I) ((X : ℂ) + T * I), AnalyticAt ℂ P b :=
    fun b hb => analyticAt_pole (hBV b hb).off.1
  have hg : AnalyticOnNhd ℂ g (Rectangle ((c : ℂ) + (-T : ℝ) * I) ((X : ℂ) + T * I)) := by
    intro b hb
    refine analyticAt_pole ?_
    intro h
    have : c ≤ b.re := by
      have := hb.1; simp [uIcc_of_le hcX] at this; exact this.1
    rw [h] at this; simp [s1] at this; linarith
  have hfB := fun b hb => cont_u (hf b (hBR hb)) (hborder b hb)
  have hPB := fun b hb => cont_h (hP b hb)
  have hgB := fun b hb => cont_h (hg b (hBR hb))
  have hflux : flux (fun s => Real.log ‖f s‖) (fun s => (logDeriv f s).re) (fun s => -(logDeriv f s).im)
      (ψs c n) (fun s => fderiv ℝ (ψs c n) s 1) (fun s => fderiv ℝ (ψs c n) s I) c X (-T) T
      = flux (fun s => Real.log ‖f s‖) (fun s => (logDeriv f s).re) (fun s => -(logDeriv f s).im)
          (fun s => (0 - (P s).re) - (g s).re) (fun s => (0 - (deriv P s).re) - (deriv g s).re)
          (fun s => (0 - -(deriv P s).im) - -(deriv g s).im) c X (-T) T := by
    refine flux_congr (fun b hb => ?_)
    have hv := hBV b hb
    refine ⟨?_, ?_, ?_⟩
    · rw [hv.val, Ff_eq_poles]; simp [P, g, A]; ring
    · rw [hv.dx, F1_eq_poles hv.off]; simp [P, g, A]; ring
    · rw [hv.dt, F1_eq_poles hv.off]; simp [P, g, A]
  have h1 : ContinuousOn (fun s => Real.log ‖f s‖ * (0 - (deriv P s).re) - (0 - (P s).re) * (logDeriv f s).re)
      (RectangleBorder ((c : ℂ) + ((-T : ℝ) : ℂ) * I) ((X : ℂ) + (T : ℂ) * I)) := fun b hb =>
    (((hfB b hb).1.mul (continuousAt_const.sub (hPB b hb).2.1)).sub
      ((continuousAt_const.sub (hPB b hb).1).mul (hfB b hb).2.1)).continuousWithinAt
  have h2 : ContinuousOn (fun s => Real.log ‖f s‖ * (0 - -(deriv P s).im) - (0 - (P s).re) * -(logDeriv f s).im)
      (RectangleBorder ((c : ℂ) + ((-T : ℝ) : ℂ) * I) ((X : ℂ) + (T : ℂ) * I)) := fun b hb =>
    (((hfB b hb).1.mul (continuousAt_const.sub (hPB b hb).2.2)).sub
      ((continuousAt_const.sub (hPB b hb).1).mul (hfB b hb).2.2)).continuousWithinAt
  have h3 : ContinuousOn (fun s => Real.log ‖f s‖ * (deriv g s).re - (g s).re * (logDeriv f s).re)
      (RectangleBorder ((c : ℂ) + ((-T : ℝ) : ℂ) * I) ((X : ℂ) + (T : ℂ) * I)) := fun b hb =>
    (((hfB b hb).1.mul (hgB b hb).2.1).sub ((hgB b hb).1.mul (hfB b hb).2.1)).continuousWithinAt
  have h4 : ContinuousOn (fun s => Real.log ‖f s‖ * -(deriv g s).im - (g s).re * -(logDeriv f s).im)
      (RectangleBorder ((c : ℂ) + ((-T : ℝ) : ℂ) * I) ((X : ℂ) + (T : ℂ) * I)) := fun b hb =>
    (((hfB b hb).1.mul (hgB b hb).2.2).sub ((hgB b hb).1.mul (hfB b hb).2.2)).continuousWithinAt
  have h5 : ContinuousOn (fun s => Real.log ‖f s‖ * (0 : ℝ) - (0 : ℝ) * (logDeriv f s).re)
      (RectangleBorder ((c : ℂ) + ((-T : ℝ) : ℂ) * I) ((X : ℂ) + (T : ℂ) * I)) := fun b hb =>
    (((hfB b hb).1.mul continuousAt_const).sub (continuousAt_const.mul (hfB b hb).2.1)).continuousWithinAt
  have h6 : ContinuousOn (fun s => Real.log ‖f s‖ * (0 : ℝ) - (0 : ℝ) * -(logDeriv f s).im)
      (RectangleBorder ((c : ℂ) + ((-T : ℝ) : ℂ) * I) ((X : ℂ) + (T : ℂ) * I)) := fun b hb =>
    (((hfB b hb).1.mul continuousAt_const).sub (continuousAt_const.mul (hfB b hb).2.2)).continuousWithinAt
  have h7 : ContinuousOn (fun s => Real.log ‖f s‖ * (deriv P s).re - (P s).re * (logDeriv f s).re)
      (RectangleBorder ((c : ℂ) + ((-T : ℝ) : ℂ) * I) ((X : ℂ) + (T : ℂ) * I)) := fun b hb =>
    (((hfB b hb).1.mul (hPB b hb).2.1).sub ((hPB b hb).1.mul (hfB b hb).2.1)).continuousWithinAt
  have h8 : ContinuousOn (fun s => Real.log ‖f s‖ * -(deriv P s).im - (P s).re * -(logDeriv f s).im)
      (RectangleBorder ((c : ℂ) + ((-T : ℝ) : ℂ) * I) ((X : ℂ) + (T : ℂ) * I)) := fun b hb =>
    (((hfB b hb).1.mul (hPB b hb).2.2).sub ((hPB b hb).1.mul (hfB b hb).2.2)).continuousWithinAt
  rw [flux_sub (φ := fun s => 0 - (P s).re) (χ := fun s => (g s).re) h1 h2 h3 h4,
    flux_sub (φ := fun _ => (0 : ℝ)) (χ := fun s => (P s).re) h5 h6 h7 h8, flux_zero] at hflux
  have hs0 : Rectangle ((c : ℂ) + ((-T : ℝ) : ℂ) * I) ((X : ℂ) + (T : ℂ) * I) ∈ 𝓝 (s0 c) := by
    rw [rectangle_mem_nhds_iff, mem_reProdIm]
    simp [s0, uIoo_of_le hcX, uIoo_of_le hTT]
    exact ⟨by linarith, by linarith⟩
  rw [flux_re_pole hcX hTT hf hborder Z hZ hZsub hs0 hf0,
    flux_re_analytic hcX hTT hf hg hborder Z hZ hZsub] at hflux
  rw [hLHS, G, hflux]
  have hre : (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) * (A / (ρ - s0 c)) + A * logDeriv f (s0 c)).re
      = ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * (A / (ρ - s0 c)).re
        + (-1 / 32) * (logDeriv f (s0 c)).re := by
    simp [Complex.re_sum, A, mul_re]
  have hsum : ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * ((Kf ρ.im + (Ff c ρ).re) * χ n ρ.im * η n ρ.re)
      = ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * ψs c n ρ
        + ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * (A / (ρ - s0 c)).re
        + ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * (g ρ).re := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    simp only [ψs, Ff_eq_poles, add_re, g, A]
    ring
  rw [hre, hsum]
  ring


/-! ### Bounds for the cutoff error -/

lemma elap_arith {Kf K1 fr fi ff χ χ1 χ2 η η1 η2 q B : ℝ} (hq : 0 ≤ q) (hB : 1 ≤ B)
    (hKf : |Kf| ≤ q / 32) (hK1 : |K1| ≤ q / 16) (hfr : |fr| ≤ q / 8) (hfi : |fi| ≤ q / 8)
    (hff : |ff| ≤ q / 16) (hχ : |χ| ≤ 1) (hη : |η| ≤ 1) (hχ1 : |χ1| ≤ B) (hχ2 : |χ2| ≤ B)
    (hη1 : |η1| ≤ B) (hη2 : |η2| ≤ B) :
    |Kf * χ * η2 + 2 * K1 * χ1 * η + Kf * χ2 * η + 2 * fr * χ * η1 - 2 * fi * χ1 * η
      + ff * (χ * η2 + χ2 * η)| ≤ B * q := by
  have t1 := abs_add_le (Kf * χ * η2 + 2 * K1 * χ1 * η + Kf * χ2 * η + 2 * fr * χ * η1 - 2 * fi * χ1 * η)
    (ff * (χ * η2 + χ2 * η))
  have t2 := abs_sub (Kf * χ * η2 + 2 * K1 * χ1 * η + Kf * χ2 * η + 2 * fr * χ * η1) (2 * fi * χ1 * η)
  have t3 := abs_add_le (Kf * χ * η2 + 2 * K1 * χ1 * η + Kf * χ2 * η) (2 * fr * χ * η1)
  have t4 := abs_add_le (Kf * χ * η2 + 2 * K1 * χ1 * η) (Kf * χ2 * η)
  have t5 := abs_add_le (Kf * χ * η2) (2 * K1 * χ1 * η)
  have t6 := abs_add_le (χ * η2) (χ2 * η)
  have p1 : |Kf * χ * η2| ≤ q / 32 * 1 * B := by
    rw [abs_mul, abs_mul]; gcongr
  have p2 : |2 * K1 * χ1 * η| ≤ 2 * (q / 16) * B * 1 := by
    rw [abs_mul, abs_mul, abs_mul, abs_two]; gcongr
  have p3 : |Kf * χ2 * η| ≤ q / 32 * B * 1 := by
    rw [abs_mul, abs_mul]; gcongr
  have p4 : |2 * fr * χ * η1| ≤ 2 * (q / 8) * 1 * B := by
    rw [abs_mul, abs_mul, abs_mul, abs_two]; gcongr
  have p5 : |2 * fi * χ1 * η| ≤ 2 * (q / 8) * B * 1 := by
    rw [abs_mul, abs_mul, abs_mul, abs_two]; gcongr
  have p6 : |χ * η2| + |χ2 * η| ≤ 1 * B + B * 1 := by
    rw [abs_mul, abs_mul]; gcongr
  have p7 : |ff * (χ * η2 + χ2 * η)| ≤ q / 16 * (1 * B + B * 1) := by
    rw [abs_mul]; gcongr; exact t6.trans p6
  nlinarith [mul_nonneg hq (zero_le_one.trans hB)]

lemma F_bounds {s : ℂ} (hcσ : c ≤ s.re) (hc : c ≤ 1) (hs : 2 ≤ |s.im| ∨ 2 ≤ s.re) :
    |(Ff c s).re| ≤ (1 / (1 / 4 + s.im ^ 2)) / 16 ∧ |(F1 c s).re| ≤ (1 / (1 / 4 + s.im ^ 2)) / 8
      ∧ |(F1 c s).im| ≤ (1 / (1 / 4 + s.im ^ 2)) / 8 := by
  set p := 1 / 4 + s.im ^ 2 with hp
  have hp0 : 0 < p := by positivity
  set a := s0 c - s with ha
  set b := s - s1 c with hb
  have hna : ‖a‖ ^ 2 = (c + 1 / 2 - s.re) ^ 2 + s.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [a, s0]; ring
  have hnb : ‖b‖ ^ 2 = (s.re - c + 1 / 2) ^ 2 + s.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [b, s1]; ring
  have hA : p / 2 ≤ ‖a‖ ^ 2 := by
    rw [hna]
    rcases hs with h | h
    · have : 4 ≤ s.im ^ 2 := by nlinarith [sq_abs s.im, abs_nonneg s.im]
      nlinarith [sq_nonneg (c + 1 / 2 - s.re)]
    · nlinarith
  have hB : p / 2 ≤ ‖b‖ ^ 2 := by rw [hnb]; nlinarith
  have a0 : 0 < ‖a‖ := by
    rcases (norm_nonneg a).lt_or_eq with h | h
    · exact h
    · rw [← h] at hA; nlinarith
  have b0 : 0 < ‖b‖ := by
    rcases (norm_nonneg b).lt_or_eq with h | h
    · exact h
    · rw [← h] at hB; nlinarith
  have hab : a + b = 1 := by simp [a, b, s0, s1]; ring
  have hFf : Ff c s = (1 / 32) / (a * b) := by
    have : a ≠ 0 := norm_pos_iff.mp a0
    have : b ≠ 0 := norm_pos_iff.mp b0
    unfold Ff; rw [← ha, ← hb]; field_simp; rw [add_comm, hab]
  have hprod : p / 2 ≤ ‖a‖ * ‖b‖ := by
    by_contra hcon
    push Not at hcon
    have : (‖a‖ * ‖b‖) ^ 2 < (p / 2) ^ 2 := by
      have := mul_pos a0 b0
      nlinarith
    nlinarith [mul_le_mul hA hB (by positivity) (by positivity)]
  have h1 : ‖Ff c s‖ ≤ (1 / p) / 16 := by
    have e : ‖Ff c s‖ = (1 / 32) / (‖a‖ * ‖b‖) := by rw [hFf, norm_div, norm_mul]; norm_num
    rw [e]
    calc (1 / 32) / (‖a‖ * ‖b‖) ≤ (1 / 32) / (p / 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hprod
      _ = (1 / p) / 16 := by field_simp; ring
  have h2 : ‖F1 c s‖ ≤ (1 / p) / 8 := by
    unfold F1; rw [← ha, ← hb]
    have ea : ‖(a ^ 2)⁻¹‖ ≤ 2 / p := by
      rw [norm_inv, norm_pow, inv_le_iff_one_le_mul₀ (by positivity)]
      rw [div_mul_eq_mul_div, le_div_iff₀ hp0]; linarith
    have eb : ‖(b ^ 2)⁻¹‖ ≤ 2 / p := by
      rw [norm_inv, norm_pow, inv_le_iff_one_le_mul₀ (by positivity)]
      rw [div_mul_eq_mul_div, le_div_iff₀ hp0]; linarith
    rw [norm_mul]
    calc ‖(1 / 32 : ℂ)‖ * ‖(a ^ 2)⁻¹ - (b ^ 2)⁻¹‖ ≤ (1 / 32) * (2 / p + 2 / p) := by
          gcongr
          · simp
          · exact (norm_sub_le _ _).trans (add_le_add ea eb)
      _ = (1 / p) / 8 := by ring
  exact ⟨(abs_re_le_norm _).trans h1, (abs_re_le_norm _).trans h2, (abs_im_le_norm _).trans h2⟩

lemma Elap_eq_zero {s : ℂ} (h : |s.im| < n ∧ s.re < n) : Elap c n s = 0 := by
  obtain ⟨a0, a1, a2⟩ := χ_of_lt h.1
  obtain ⟨b0, b1, b2⟩ := η_of_lt h.2
  simp [Elap, a0, a1, a2, b0, b1, b2]

/-- **The cutoff error is `O(1/(1/4 + t²))`**, uniformly in `n ≥ 2` and `c ≤ 1`. -/
theorem abs_Elap_le (hc : c ≤ 1) (hn : 2 ≤ n) {s : ℂ} (hcσ : c ≤ s.re) :
    |Elap c n s| ≤ cB * (1 / (1 / 4 + s.im ^ 2)) := by
  have hq : 0 ≤ 1 / (1 / 4 + s.im ^ 2) := by positivity
  by_cases h : |s.im| < n ∧ s.re < n
  · rw [Elap_eq_zero h, abs_zero]; exact mul_nonneg (zero_le_one.trans one_le_cB) hq
  rw [not_and_or, not_lt, not_lt] at h
  have hs : 2 ≤ |s.im| ∨ 2 ≤ s.re := h.imp (fun h => hn.trans h) (fun h => hn.trans h)
  obtain ⟨f1, f2, f3⟩ := F_bounds hcσ hc hs
  obtain ⟨x0, x1, x2, x3⟩ := χ_bounds (n := n) s.im
  obtain ⟨y0, y1, y2, y3⟩ := η_bounds (n := n) s.re
  have hK := abs_Kf_le s.im
  have hK1 := abs_K1_le s.im
  unfold Elap
  refine elap_arith hq one_le_cB (hK.trans (le_of_eq (by ring)))
    (hK1.trans (le_of_eq (by ring))) f2 f3 f1 (by rw [abs_of_nonneg x0]; exact x1)
    (by rw [abs_of_nonneg y0]; exact y1) x2 x3 y2 y3


/-! ### The sign of the weight at a zero -/

/-- `K + Re F_c = −(a²(a² + 3t² − 1/4)) / (32 A B (1/4 + t²))`, `a = σ − c`, for `t ≠ 0`. -/
lemma phi_eq {s : ℂ} (ht : s.im ≠ 0) :
    Kf s.im + (Ff c s).re
      = -((s.re - c) ^ 2 * ((s.re - c) ^ 2 + 3 * s.im ^ 2 - 1 / 4))
        / (32 * (((1 / 2 - (s.re - c)) ^ 2 + s.im ^ 2) * ((1 / 2 + (s.re - c)) ^ 2 + s.im ^ 2)
          * (1 / 4 + s.im ^ 2))) := by
  have hA : 0 < (1 / 2 - (s.re - c)) ^ 2 + s.im ^ 2 := by positivity
  have hB : 0 < (1 / 2 + (s.re - c)) ^ 2 + s.im ^ 2 := by positivity
  have hp : 0 < 1 / 4 + s.im ^ 2 := by positivity
  have e : (Ff c s).re = (1 / 32) * ((1 / 2 - (s.re - c)) / ((1 / 2 - (s.re - c)) ^ 2 + s.im ^ 2)
      + (1 / 2 + (s.re - c)) / ((1 / 2 + (s.re - c)) ^ 2 + s.im ^ 2)) := by
    unfold Ff
    simp only [mul_re, add_re, inv_re, normSq_apply, sub_re, sub_im, s0, s1, add_im, ofReal_re,
      ofReal_im]
    norm_num
    ring
  rw [e]; unfold Kf
  have := one_add_pos s.im
  field_simp
  ring

lemma phi_nonpos {s : ℂ} (ht : 1 / 4 ≤ 3 * s.im ^ 2) : Kf s.im + (Ff c s).re ≤ 0 := by
  have h0 : s.im ≠ 0 := by intro h; rw [h] at ht; norm_num at ht
  rw [phi_eq h0]
  apply div_nonpos_of_nonpos_of_nonneg
  · have : 0 ≤ (s.re - c) ^ 2 * ((s.re - c) ^ 2 + 3 * s.im ^ 2 - 1 / 4) :=
      mul_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg (s.re - c)])
    linarith
  · positivity

lemma phi_neg {s : ℂ} (ht : 1 / 4 ≤ 3 * s.im ^ 2) (hσ : c < s.re) : Kf s.im + (Ff c s).re < 0 := by
  have h0 : s.im ≠ 0 := by intro h; rw [h] at ht; norm_num at ht
  rw [phi_eq h0]
  apply div_neg_of_neg_of_pos
  · have ha : 0 < (s.re - c) ^ 2 := by nlinarith
    have : 0 < (s.re - c) ^ 2 * ((s.re - c) ^ 2 + 3 * s.im ^ 2 - 1 / 4) :=
      mul_pos ha (by nlinarith)
    linarith
  · have hA : 0 < (1 / 2 - (s.re - c)) ^ 2 + s.im ^ 2 := by positivity
    have hB : 0 < (1 / 2 + (s.re - c)) ^ 2 + s.im ^ 2 := by positivity
    positivity

end psi

end LeanClassics.Volchkov.Weight
