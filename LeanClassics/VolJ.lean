/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/VolJ.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
Volchkov's criterion, step 3: the elementary integral
  ∫ k(t) log‖x + it‖ dt = −π / (4 (2|x| + 1)²),   k(t) = (1 − 12t²)/(1 + 4t²)³,
for real x ∉ {0, ±1/2} (the excluded points are a null set, which is all the criterion needs).

Since (t/(1 + 4t²)²)′ = k(t), one integration by parts leaves the rational integral
∫ t²/((1 + 4t²)²(x² + t²)) dt; its partial fractions (valid for 4x² ≠ 1) give an explicit
antiderivative with two arctangents. Everything is checked by `HasDerivAt` and limits at ±∞.
-/
import LeanClassics.VolLine

open Complex Real Set Filter MeasureTheory Topology

noncomputable section

namespace LeanClassics.Volchkov

open LeanClassics.BSY

lemma log_norm_add_mul_I (x t : ℝ) : Real.log ‖(x : ℂ) + t * I‖ = Real.log (x ^ 2 + t ^ 2) / 2 := by
  rw [Complex.norm_add_mul_I, Real.log_sqrt (by positivity)]

lemma abs_volK_le (t : ℝ) : |volK t| ≤ (3 / 4) * (1 / (1 / 4 + t ^ 2)) := by
  have h1 : (0 : ℝ) < 1 + 4 * t ^ 2 := by positivity
  rw [volK, abs_div, abs_of_pos (pow_pos h1 3), div_le_iff₀ (pow_pos h1 3)]
  have e : 3 / 4 * (1 / (1 / 4 + t ^ 2)) * (1 + 4 * t ^ 2) ^ 3 = 3 * (1 + 4 * t ^ 2) ^ 2 := by
    field_simp
  rw [e, abs_le]; constructor <;> nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]

lemma measurable_volK : Measurable volK := by unfold volK; fun_prop

/-- |log(x² + t²)| ≤ a + 2 log(2 + |t|) with a = |log x²| + log(x² + 1). -/
lemma abs_log_sq_add_le {x : ℝ} (hx : x ≠ 0) (t : ℝ) :
    |Real.log (x ^ 2 + t ^ 2)| ≤ |Real.log (x ^ 2)| + Real.log (x ^ 2 + 1) + 2 * Real.log (2 + |t|) := by
  have hx2 : 0 < x ^ 2 := by positivity
  have hlo : Real.log (x ^ 2) ≤ Real.log (x ^ 2 + t ^ 2) :=
    Real.log_le_log hx2 (by nlinarith [sq_nonneg t])
  have hup : Real.log (x ^ 2 + t ^ 2) ≤ Real.log (x ^ 2 + 1) + 2 * Real.log (2 + |t|) := by
    have h2 : 0 < 2 + |t| := by positivity
    rw [← Real.log_rpow h2, ← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    rw [show ((2 : ℝ) + |t|) ^ (2 : ℝ) = (2 + |t|) ^ 2 by norm_cast]
    nlinarith [abs_nonneg t, sq_abs t, sq_nonneg t]
  have h1 : 0 ≤ Real.log (x ^ 2 + 1) := Real.log_nonneg (by linarith)
  have h2 : 0 ≤ Real.log (2 + |t|) := Real.log_nonneg (by have := abs_nonneg t; linarith)
  rw [abs_le]; constructor
  · have := neg_abs_le (Real.log (x ^ 2)); linarith
  · have := abs_nonneg (Real.log (x ^ 2)); linarith

lemma integrable_volK_log {x : ℝ} (hx : x ≠ 0) :
    Integrable (fun t => volK t * (Real.log (x ^ 2 + t ^ 2) / 2)) := by
  set a := |Real.log (x ^ 2)| + Real.log (x ^ 2 + 1)
  have hbi : Integrable (fun t : ℝ => (3 / 4) * (a * (1 / (1 / 4 + t ^ 2))
      + 2 * (Real.log (2 + |t|) / (1 / 4 + t ^ 2)))) :=
    ((integrable_inv_quarter.const_mul a).add (integrable_log_two_add.const_mul 2)).const_mul _
  refine hbi.mono' ((measurable_volK.mul (by fun_prop)).aestronglyMeasurable) (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_two]
  have hk := abs_volK_le t
  have hl := abs_log_sq_add_le hx t
  have hq : 0 < 1 / 4 + t ^ 2 := by positivity
  have hL : 0 ≤ Real.log (2 + |t|) := Real.log_nonneg (by have := abs_nonneg t; linarith)
  have ha : 0 ≤ a := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ x ^ 2 + 1 by nlinarith [sq_nonneg x])
    positivity
  calc |volK t| * (|Real.log (x ^ 2 + t ^ 2)| / 2)
      ≤ (3 / 4 * (1 / (1 / 4 + t ^ 2))) * ((a + 2 * Real.log (2 + |t|)) / 2) := by
        gcongr
    _ ≤ 3 / 4 * (a * (1 / (1 / 4 + t ^ 2)) + 2 * (Real.log (2 + |t|) / (1 / 4 + t ^ 2))) := by
        rw [show (3 / 4 * (1 / (1 / 4 + t ^ 2))) * ((a + 2 * Real.log (2 + |t|)) / 2)
          = (1 / 2) * (3 / 4 * (a * (1 / (1 / 4 + t ^ 2))
            + 2 * (Real.log (2 + |t|) / (1 / 4 + t ^ 2)))) by ring]
        have : 0 ≤ 3 / 4 * (a * (1 / (1 / 4 + t ^ 2)) + 2 * (Real.log (2 + |t|) / (1 / 4 + t ^ 2))) := by
          positivity
        linarith

/-- The antiderivative, for x > 0, 4x² ≠ 1. -/
def Fx (x t : ℝ) : ℝ :=
  t / (1 + 4 * t ^ 2) ^ 2 * (Real.log (x ^ 2 + t ^ 2) / 2)
    - (4 * x ^ 2 / (4 * x ^ 2 - 1) ^ 2 / 2 * Real.arctan (2 * t)
      + (-x ^ 2 / (4 * x ^ 2 - 1) ^ 2) / x * Real.arctan (t / x)
      + (-1 / (4 * x ^ 2 - 1)) * (t / (2 * (1 + 4 * t ^ 2)) + Real.arctan (2 * t) / 4))

lemma hasDerivAt_Fx {x : ℝ} (hx : 0 < x) (hd : 4 * x ^ 2 - 1 ≠ 0) (t : ℝ) :
    HasDerivAt (Fx x) (volK t * (Real.log (x ^ 2 + t ^ 2) / 2)) t := by
  have hp : (0 : ℝ) < 1 + 4 * t ^ 2 := by positivity
  have hq : (0 : ℝ) < x ^ 2 + t ^ 2 := by positivity
  have hx0 : x ≠ 0 := hx.ne'
  -- pieces
  have hP : HasDerivAt (fun t : ℝ => 1 + 4 * t ^ 2) (4 * (2 * t)) t := by
    have := ((hasDerivAt_id' t).fun_pow 2).const_mul 4 |>.const_add 1
    exact this.congr_deriv (by push_cast; ring)
  have hP2 := hP.fun_pow 2
  have hA : HasDerivAt (fun t : ℝ => t / (1 + 4 * t ^ 2) ^ 2) _ t :=
    (hasDerivAt_id' t).div hP2 (pow_ne_zero 2 hp.ne')
  have hQ : HasDerivAt (fun t : ℝ => x ^ 2 + t ^ 2) (2 * t) t :=
    (((hasDerivAt_id' t).fun_pow 2).const_add (x ^ 2)).congr_deriv (by push_cast; ring)
  have hL : HasDerivAt (fun t : ℝ => Real.log (x ^ 2 + t ^ 2) / 2) (2 * t / (x ^ 2 + t ^ 2) / 2) t :=
    (hQ.log hq.ne').div_const 2
  have h2t : HasDerivAt (fun t : ℝ => 2 * t) 2 t := ((hasDerivAt_id' t).const_mul 2).congr_deriv (by ring)
  have hat1 := h2t.arctan
  have htx : HasDerivAt (fun t : ℝ => t / x) (1 / x) t := (hasDerivAt_id' t).div_const x
  have hat2 := htx.arctan
  have hB : HasDerivAt (fun t : ℝ => t / (2 * (1 + 4 * t ^ 2))) _ t :=
    (hasDerivAt_id' t).div (hP.const_mul 2) (by positivity)
  have hall := (hA.mul hL).sub
    (((hat1.const_mul (4 * x ^ 2 / (4 * x ^ 2 - 1) ^ 2 / 2)).add
      (hat2.const_mul ((-x ^ 2 / (4 * x ^ 2 - 1) ^ 2) / x))).add
      ((hB.add (hat1.div_const 4)).const_mul (-1 / (4 * x ^ 2 - 1))))
  unfold Fx
  refine hall.congr_deriv ?_
  unfold volK
  field_simp
  ring

lemma tendsto_Fx_first {x : ℝ} (hx : 0 < x) (l : Filter ℝ) (hl : Tendsto (fun t : ℝ => |t|) l atTop) :
    Tendsto (fun t : ℝ => t / (1 + 4 * t ^ 2) ^ 2 * (Real.log (x ^ 2 + t ^ 2) / 2)) l (𝓝 0) := by
  set c := |Real.log (x ^ 2)| + x ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  have hbound : ∀ t : ℝ, t ≠ 0 →
      ‖t / (1 + 4 * t ^ 2) ^ 2 * (Real.log (x ^ 2 + t ^ 2) / 2)‖ ≤ (c + 1) * |t|⁻¹ := by
    intro t ht
    have hp : (0 : ℝ) < 1 + 4 * t ^ 2 := by positivity
    have hta : 0 < |t| := abs_pos.mpr ht
    have hlog : |Real.log (x ^ 2 + t ^ 2)| ≤ c + t ^ 2 := by
      have hx2 : 0 < x ^ 2 := by positivity
      rw [abs_le]; constructor
      · have h1 : Real.log (x ^ 2) ≤ Real.log (x ^ 2 + t ^ 2) :=
          Real.log_le_log hx2 (by nlinarith [sq_nonneg t])
        have := neg_abs_le (Real.log (x ^ 2)); nlinarith [sq_nonneg t]
      · have h1 := Real.log_le_sub_one_of_pos (show 0 < x ^ 2 + t ^ 2 by positivity)
        have := abs_nonneg (Real.log (x ^ 2)); linarith
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_div, abs_two, abs_of_pos (pow_pos hp 2)]
    have hsq : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    rw [inv_eq_one_div, mul_one_div, div_mul_div_comm, div_le_div_iff₀ (by positivity) hta]
    have : |t| * |Real.log (x ^ 2 + t ^ 2)| * |t| ≤ |t| * (c + t ^ 2) * |t| := by gcongr
    nlinarith [sq_nonneg t, sq_nonneg (t ^ 2), mul_nonneg hc0 (sq_nonneg t), abs_nonneg t]
  have hinv : Tendsto (fun t : ℝ => (c + 1) * |t|⁻¹) l (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hl).const_mul (c + 1)
  apply squeeze_zero_norm' _ hinv
  filter_upwards [hl.eventually (eventually_gt_atTop 0)] with t ht
  exact hbound t (abs_pos.mp ht)

/-- **The elementary integral**, x > 0, 4x² ≠ 1. -/
theorem integral_volK_log_sq {x : ℝ} (hx : 0 < x) (hd : 4 * x ^ 2 - 1 ≠ 0) :
    ∫ t : ℝ, volK t * (Real.log (x ^ 2 + t ^ 2) / 2) = -π / (4 * (2 * x + 1) ^ 2) := by
  set A := 4 * x ^ 2 / (4 * x ^ 2 - 1) ^ 2 / 2
  set B := (-x ^ 2 / (4 * x ^ 2 - 1) ^ 2) / x
  set C := -1 / (4 * x ^ 2 - 1)
  have hat2top : Tendsto (fun t : ℝ => Real.arctan (2 * t)) atTop (𝓝 (π / 2)) :=
    (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (tendsto_id.const_mul_atTop (by norm_num))
  have hat2bot : Tendsto (fun t : ℝ => Real.arctan (2 * t)) atBot (𝓝 (-(π / 2))) :=
    (tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
      (tendsto_id.const_mul_atBot (by norm_num))
  have hatxtop : Tendsto (fun t : ℝ => Real.arctan (t / x)) atTop (𝓝 (π / 2)) :=
    (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (tendsto_id.atTop_div_const hx)
  have hatxbot : Tendsto (fun t : ℝ => Real.arctan (t / x)) atBot (𝓝 (-(π / 2))) :=
    (tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp (tendsto_id.atBot_div_const hx)
  have hrat : ∀ l : Filter ℝ, Tendsto (fun t : ℝ => |t|) l atTop →
      Tendsto (fun t : ℝ => t / (2 * (1 + 4 * t ^ 2))) l (𝓝 0) := by
    intro l hl
    have hinv : Tendsto (fun t : ℝ => |t|⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.comp hl
    apply squeeze_zero_norm' _ hinv
    filter_upwards [hl.eventually (eventually_gt_atTop 0)] with t ht
    have hp : (0 : ℝ) < 2 * (1 + 4 * t ^ 2) := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hp, div_le_iff₀ hp, inv_mul_eq_div,
      le_div_iff₀ ht]
    nlinarith [sq_abs t, abs_nonneg t]
  have htop : Tendsto (Fx x) atTop
      (𝓝 (0 - (A * (π / 2) + B * (π / 2) + C * (0 + (π / 2) / 4)))) := by
    have h1 := tendsto_Fx_first hx atTop tendsto_abs_atTop_atTop
    have h2 := hrat atTop tendsto_abs_atTop_atTop
    exact h1.sub (((hat2top.const_mul A).add (hatxtop.const_mul B)).add
      ((h2.add (hat2top.div_const 4)).const_mul C))
  have hbot : Tendsto (Fx x) atBot
      (𝓝 (0 - (A * (-(π / 2)) + B * (-(π / 2)) + C * (0 + (-(π / 2)) / 4)))) := by
    have h1 := tendsto_Fx_first hx atBot tendsto_abs_atBot_atTop
    have h2 := hrat atBot tendsto_abs_atBot_atTop
    exact h1.sub (((hat2bot.const_mul A).add (hatxbot.const_mul B)).add
      ((h2.add (hat2bot.div_const 4)).const_mul C))
  rw [integral_of_hasDerivAt_of_tendsto (hasDerivAt_Fx hx hd) (integrable_volK_log hx.ne') hbot htop]
  have hx0 : x ≠ 0 := hx.ne'
  have h2x : 2 * x + 1 ≠ 0 := by linarith
  simp only [A, B, C]
  field_simp
  ring

/-- **J(x) = ∫ k(t) log‖x + it‖ dt = −π/(4(2|x| + 1)²)** for x ∉ {0, ±1/2}. -/
theorem integral_volK_log_norm {x : ℝ} (hx : x ≠ 0) (hd : 4 * x ^ 2 - 1 ≠ 0) :
    ∫ t : ℝ, volK t * Real.log ‖(x : ℂ) + t * I‖ = -π / (4 * (2 * |x| + 1) ^ 2) := by
  have e : ∀ t : ℝ, volK t * Real.log ‖(x : ℂ) + t * I‖
      = volK t * (Real.log (|x| ^ 2 + t ^ 2) / 2) := by
    intro t; rw [log_norm_add_mul_I, sq_abs]
  simp_rw [e]
  exact integral_volK_log_sq (abs_pos.mpr hx) (by rw [sq_abs]; exact hd)

lemma integrable_volK_log_norm {x : ℝ} (hx : x ≠ 0) :
    Integrable (fun t : ℝ => volK t * Real.log ‖(x : ℂ) + t * I‖) := by
  have e : (fun t : ℝ => volK t * Real.log ‖(x : ℂ) + t * I‖)
      = fun t => volK t * (Real.log (x ^ 2 + t ^ 2) / 2) := by
    funext t; rw [log_norm_add_mul_I]
  rw [e]; exact integrable_volK_log hx

end LeanClassics.Volchkov
