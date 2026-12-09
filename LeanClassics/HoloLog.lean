/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/HoloLog.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import Mathlib

/-!
# Holomorphic logarithms on convex open sets

A function holomorphic and zero-free on a convex open set `U ⊆ ℂ` has a holomorphic logarithm on `U`
(`exists_holo_log`). The continuous branch comes from Mathlib's covering-space lift
(`Complex.exists_continuousOn_eqOn_exp_comp`, convex sets being simply connected); it is holomorphic because
near each point `x` it equals `f x + log (g · / g x)` with the principal branch.
-/

open Complex Set Filter Topology Metric

noncomputable section

namespace LeanClassics.HoloLog

theorem exists_holo_log {U : Set ℂ} (hUo : IsOpen U) (hUc : Convex ℝ U) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g U) (h0 : ∀ s ∈ U, g s ≠ 0) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f U ∧ ∀ s ∈ U, exp (f s) = g s := by
  rcases U.eq_empty_or_nonempty with hU | hne
  · exact ⟨0, by simp [hU], by simp [hU]⟩
  have hsc : IsSimplyConnected U := by
    have := hUc.contractibleSpace hne
    exact SimplyConnectedSpace.ofContractible U
  obtain ⟨f, hfc, hfe⟩ := exists_continuousOn_eqOn_exp_comp hsc hUo hg.continuousOn
    (by rintro ⟨s, hs, h⟩; exact h0 s hs h)
  refine ⟨f, fun x hx => ?_, fun s hs => hfe hs⟩
  have hgx := h0 x hx
  have hev : ∀ᶠ y in 𝓝 x, y ∈ U ∧ dist (f y) (f x) < 1 :=
    Filter.Eventually.and (hUo.mem_nhds hx) ((hfc.continuousAt (hUo.mem_nhds hx)).eventually (ball_mem_nhds _ one_pos))
  have heq : f =ᶠ[𝓝 x] fun y => f x + log (g y / g x) := hev.mono fun y ⟨hyU, hy⟩ => by
    have hexp : g y / g x = exp (f y - f x) := by
      rw [exp_sub, show exp (f y) = g y from hfe hyU, show exp (f x) = g x from hfe hx]
    have him : |(f y - f x).im| < 1 := (abs_im_le_norm _).trans_lt (by rwa [← dist_eq_norm])
    rw [abs_lt] at him
    show f y = f x + log (g y / g x)
    rw [hexp, log_exp (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])]
    ring
  have hd : DifferentiableAt ℂ (fun y => f x + log (g y / g x)) x := by
    refine (DifferentiableAt.clog ?_ ?_).const_add _
    · exact (hg.differentiableAt (hUo.mem_nhds hx)).div_const _
    · rw [div_self hgx]; exact one_mem_slitPlane
  exact (hd.congr_of_eventuallyEq heq).differentiableWithinAt

end LeanClassics.HoloLog
