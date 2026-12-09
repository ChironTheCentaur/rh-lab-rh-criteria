/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/ZetaLowLine.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
**No zero of ζ on the critical line with |t| ≤ 2** (`LandauMertens.LowLineZeroFree`), unconditionally.

Proof: PNT+'s Euler–Maclaurin form with N = 2 (`Zeta0EqZeta`): for Re s > 0, s ≠ 1,
  ζ(s) = 1 + 2^{−s}/2 + 2^{1−s}/(s − 1) + s J₂(s),  J₂(s) = ∫_2^∞ (⌊x⌋ + 1/2 − x) x^{−s−1} dx,
and |J₂(s)| ≤ |s + 1| (π²/6 − 1)/12 (each [k, k+1] contributes ≤ |s + 1|/(12k²), the mean-value argument of
`xi_jensen3`'s `ZetaSmall`, which does N = 1 and stops at |t| ≤ 8/5; N = 1 cannot reach |t| = 2).
If ζ(s) = 0 then (s − 1) + 2^{−s}(s + 3)/2 = −s(s − 1)J₂(s). On s = 1/2 + it, with θ = t log 2,
  |(s − 1) + 2^{−s}(s + 3)/2|² = 57/32 + 9t²/8 + √2 ((t²/2 − 7/8) cos θ − 2t sin θ),
while |s(s − 1)J₂|² ≤ c²(t² + 1/4)²(t² + 9/4), c = (π²/6 − 1)/12. For 0 ≤ t ≤ 2 the first exceeds the second
(float minimum of the difference ≈ 0.54; with the Taylor bounds sin θ ≤ θ − θ³/6 + θ⁵/120, cos θ ≥ 1 − θ²/2,
cos θ ≤ 1 it is ≈ 0.45). Negative t follow from ζ(conj s) = conj ζ(s).

The mean-value lemmas (`zf` … `piece_floor`) are copied from `XiJensen3.ZetaSmall` (rh-lab
problems/xi_jensen3/XiJensen3/ZetaSmall.lean), which is in another package.
-/
import Zeta23.FromPNTPlus.ZetaBounds
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open Complex MeasureTheory Set Filter Topology

noncomputable section

namespace LeanClassics.ZetaLowLine

/-! ### The Euler–Maclaurin remainder (after `XiJensen3.ZetaSmall`) -/

/-- `x ↦ x^{−(s+1)}` on the reals. -/
def zf (s : ℂ) (x : ℝ) : ℂ := (x : ℂ) ^ (-(s + 1))

theorem hasDerivAt_zf (s : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (zf s) (-(s + 1) * (x : ℂ) ^ (-(s + 1) - 1)) x := by
  have h := (hasStrictDerivAt_cpow_const (c := -(s + 1))
    (Complex.ofReal_mem_slitPlane.mpr hx)).hasDerivAt
  exact h.comp_ofReal

theorem norm_deriv_zf_le (s : ℂ) (hσ : 0 ≤ s.re) {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (hy : (n : ℝ) ≤ y) :
    ‖deriv (zf s) y‖ ≤ ‖s + 1‖ / (n : ℝ) ^ 2 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hy0 : 0 < y := by linarith
  rw [(hasDerivAt_zf s hy0).deriv, norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos hy0, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hre : (-(s + 1) - 1).re = -s.re - 2 := by simp; ring
  rw [hre]
  calc y ^ (-s.re - 2) ≤ y ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = (y ^ 2)⁻¹ := by rw [Real.rpow_neg hy0.le]; norm_cast
    _ ≤ ((n : ℝ) ^ 2)⁻¹ := by
        apply inv_anti₀ (by positivity); exact pow_le_pow_left₀ (by positivity) hy 2

theorem continuousOn_zf (s : ℂ) {a b : ℝ} (ha : 0 < a) : ContinuousOn (zf s) (Icc a b) :=
  fun x hx => (hasDerivAt_zf s (by linarith [hx.1])).continuousAt.continuousWithinAt

/-- One piece: `|∫_n^{n+1} (n + 1/2 − x) x^{−s−1} dx| ≤ |s + 1| / (12 n²)`. -/
theorem norm_piece_le {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hσ : 0 ≤ s.re) :
    ‖∫ x in (n : ℝ)..(n + 1), ((n : ℂ) + 1 / 2 - x) * zf s x‖ ≤ ‖s + 1‖ / (12 * (n : ℝ) ^ 2) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set m : ℝ := n + 1 / 2
  set C : ℝ := ‖s + 1‖ / (n : ℝ) ^ 2
  have hle : (n : ℝ) ≤ n + 1 := by linarith
  have hcont : ContinuousOn (zf s) (uIcc (n : ℝ) (n + 1)) := by
    rw [uIcc_of_le hle]; exact continuousOn_zf s hn0
  have hw : Continuous fun x : ℝ => ((n : ℂ) + 1 / 2 - x) := by fun_prop
  have hi1 : IntervalIntegrable (fun x : ℝ => ((n : ℂ) + 1 / 2 - x) * (zf s x - zf s m))
      volume (n : ℝ) (n + 1) :=
    (hw.continuousOn.mul (hcont.sub continuousOn_const)).intervalIntegrable
  have hi2 : IntervalIntegrable (fun x : ℝ => ((n : ℂ) + 1 / 2 - x) * zf s m) volume (n : ℝ) (n + 1) :=
    (hw.continuousOn.mul continuousOn_const).intervalIntegrable
  have hsplit : (∫ x in (n : ℝ)..(n + 1), ((n : ℂ) + 1 / 2 - x) * zf s x) =
      (∫ x in (n : ℝ)..(n + 1), ((n : ℂ) + 1 / 2 - x) * (zf s x - zf s m)) +
        ∫ x in (n : ℝ)..(n + 1), ((n : ℂ) + 1 / 2 - x) * zf s m := by
    rw [← intervalIntegral.integral_add hi1 hi2]
    congr 1; funext x; ring
  have hzero : (∫ x in (n : ℝ)..(n + 1), ((n : ℂ) + 1 / 2 - x) * zf s m) = 0 := by
    rw [intervalIntegral.integral_mul_const]
    have : (∫ x in (n : ℝ)..(n + 1), ((n : ℂ) + 1 / 2 - x)) =
        ((∫ x in (n : ℝ)..(n + 1), (m - x) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]; congr 1; funext x; push_cast [m]; ring
    rw [this, intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
      intervalIntegral.integral_const, integral_id]
    simp only [m, smul_eq_mul]
    push_cast
    ring_nf
  rw [hsplit, hzero, add_zero]
  have hpt : ∀ x ∈ Ioc (n : ℝ) (n + 1),
      ‖((n : ℂ) + 1 / 2 - x) * (zf s x - zf s m)‖ ≤ C * (x - m) ^ 2 := by
    intro x hx
    have hxI : x ∈ Icc (n : ℝ) (n + 1) := Ioc_subset_Icc_self hx
    have hmI : m ∈ Icc (n : ℝ) (n + 1) := ⟨by simp [m], by simp only [m]; linarith⟩
    have hmv := (convex_Icc (n : ℝ) (n + 1)).norm_image_sub_le_of_norm_deriv_le
      (f := zf s) (C := C)
      (fun y hy => (hasDerivAt_zf s (by linarith [hy.1])).differentiableAt)
      (fun y hy => norm_deriv_zf_le s hσ hn hy.1) hmI hxI
    have hw' : ‖((n : ℂ) + 1 / 2 - x)‖ = |m - x| := by
      rw [show ((n : ℂ) + 1 / 2 - x) = ((m - x : ℝ) : ℂ) by push_cast [m]; ring, Complex.norm_real,
        Real.norm_eq_abs]
    rw [norm_mul, hw']
    rw [Real.norm_eq_abs] at hmv
    have hC : 0 ≤ C := by positivity
    calc |m - x| * ‖zf s x - zf s m‖ ≤ |m - x| * (C * |x - m|) :=
          mul_le_mul_of_nonneg_left hmv (abs_nonneg _)
      _ = C * (x - m) ^ 2 := by rw [abs_sub_comm, ← mul_assoc, mul_comm _ C, mul_assoc, ← sq,
          sq_abs]
  calc ‖∫ x in (n : ℝ)..(n + 1), ((n : ℂ) + 1 / 2 - x) * (zf s x - zf s m)‖
      ≤ ∫ x in (n : ℝ)..(n + 1), C * (x - m) ^ 2 :=
        intervalIntegral.norm_integral_le_of_norm_le hle (ae_of_all _ hpt)
          (by apply Continuous.intervalIntegrable; fun_prop)
    _ = ‖s + 1‖ / (12 * (n : ℝ) ^ 2) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_right (fun x => x ^ 2) m, integral_pow]
        simp only [m, C]
        field_simp
        ring

/-- On `(n, n+1)` the floor is `n`. -/
theorem piece_floor (n : ℕ) (s : ℂ) :
    (∫ x in (n : ℝ)..(n + 1), ((⌊x⌋ : ℂ) + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))) =
      ∫ x in (n : ℝ)..(n + 1), ((n : ℂ) + 1 / 2 - x) * zf s x := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_singleton ((n : ℝ) + 1))] with x hx hxI
  rw [uIoc_of_le (by linarith)] at hxI
  have hx' : x < (n : ℝ) + 1 := lt_of_le_of_ne hxI.2 (by simpa using hx)
  have hfl : ⌊x⌋ = (n : ℤ) := by
    rw [Int.floor_eq_iff]; exact ⟨by exact_mod_cast hxI.1.le, by exact_mod_cast hx'⟩
  rw [hfl, zf]; push_cast; rfl

/-- `|J₂(s)| ≤ |s + 1| (π²/6 − 1)/12` for `Re s > 0` (the tail from 2). -/
theorem norm_J2_le {s : ℂ} (hσ : 0 < s.re) :
    ‖∫ x in Ioi (2 : ℝ), ((⌊x⌋ : ℂ) + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))‖ ≤
      ‖s + 1‖ * ((Real.pi ^ 2 / 6 - 1) / 12) := by
  set g : ℝ → ℂ := fun x => ((⌊x⌋ : ℂ) + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))
  have hint : IntegrableOn g (Ioi 2) := by
    simpa [g] using integrableOn_of_Zeta0_fun (N := 2) two_pos hσ
  have htend := intervalIntegral_tendsto_integral_Ioi 2 hint
    (b := fun N : ℕ => (N : ℝ) + 2) (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  refine le_of_tendsto' htend.norm fun N => ?_
  have hII : ∀ k < N, IntervalIntegrable g volume ((k : ℝ) + 2) (((k + 1 : ℕ) : ℝ) + 2) := by
    intro k _
    have hle : (k : ℝ) + 2 ≤ ((k + 1 : ℕ) : ℝ) + 2 := by push_cast; linarith
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    refine hint.mono_set fun x hx => ?_
    simp only [mem_Ioi]; have := hx.1; have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ) + 2) hII
  simp only [Nat.cast_zero, zero_add] at hsum
  rw [← hsum]
  have hpiece : ∀ k ∈ Finset.range N,
      ‖∫ x in ((k : ℝ) + 2)..(((k + 1 : ℕ) : ℝ) + 2), g x‖ ≤
        ‖s + 1‖ / 12 * (1 / ((k + 2 : ℕ) : ℝ) ^ 2) := by
    intro k _
    have h1 : ((k : ℝ) + 2) = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
    have h2 : (((k + 1 : ℕ) : ℝ) + 2) = ((k + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [h1, h2, piece_floor]
    calc _ ≤ ‖s + 1‖ / (12 * ((k + 2 : ℕ) : ℝ) ^ 2) := norm_piece_le (by omega) hσ.le
      _ = _ := by field_simp
  calc ‖∑ k ∈ Finset.range N, ∫ x in ((k : ℝ) + 2)..(((k + 1 : ℕ) : ℝ) + 2), g x‖
      ≤ ∑ k ∈ Finset.range N, ‖s + 1‖ / 12 * (1 / ((k + 2 : ℕ) : ℝ) ^ 2) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hpiece)
    _ = ‖s + 1‖ / 12 * ∑ k ∈ Finset.range N, (1 / ((k + 2 : ℕ) : ℝ) ^ 2) := by
        rw [Finset.mul_sum]
    _ ≤ ‖s + 1‖ / 12 * (Real.pi ^ 2 / 6 - 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h := sum_le_hasSum (Finset.range (N + 2)) (fun i _ => by positivity) hasSum_zeta_two
        rw [Finset.sum_range_succ', Finset.sum_range_succ'] at h
        simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one] at h
        have e : ∀ k : ℕ, (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2 = 1 / ((k : ℝ) + 1 + 1) ^ 2 := by
          intro k; push_cast; ring
        simp only [e]
        norm_num at h ⊢
        linarith
    _ = ‖s + 1‖ * ((Real.pi ^ 2 / 6 - 1) / 12) := by ring

/-- `ζ(s) = 1 + 2^{−s}/2 + 2^{1−s}/(s − 1) + s J₂(s)` for `Re s > 0`, `s ≠ 1`. -/
theorem zeta_eq_two {s : ℂ} (hσ : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = 1 + (2 : ℂ) ^ (-s) / 2 + 2 * (2 : ℂ) ^ (-s) / (s - 1) +
      s * ∫ x in Ioi (2 : ℝ), ((⌊x⌋ : ℂ) + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hσ
  rw [← Zeta0EqZeta two_pos hσ hs1, riemannZeta0_apply]
  have hsm1 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have hsm1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have h21 : (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ two_ne_zero, Complex.cpow_one]
  have hsum : ∑ n ∈ Finset.range (2 + 1), 1 / (n : ℂ) ^ s = 1 + 1 / (2 : ℂ) ^ s := by
    simp [Finset.sum_range_succ, zero_cpow hs0]
  simp only [Nat.cast_ofNat] at *
  rw [hsum, h21, Complex.cpow_neg]
  field_simp
  ring

/-! ### Taylor bounds for sin and cos on `x ≥ 0` -/

lemma nonneg_of_hasDerivAt {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (h0 : f 0 = 0)
    (hd : ∀ x, 0 < x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun y _ => (hf y).continuousAt.continuousWithinAt)
    (fun y _ => (hf y).differentiableAt.differentiableWithinAt)
    (fun y hy => by
      rw [interior_Ici] at hy
      rw [(hf y).deriv]; exact hd y hy)
  have := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  linarith

lemma sin_ge_cubic {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have h := nonneg_of_hasDerivAt (f := fun x => Real.sin x - x + x ^ 3 / 6)
    (f' := fun x => Real.cos x - 1 + x ^ 2 / 2)
    (fun x => by
      have := ((Real.hasDerivAt_sin x).sub (hasDerivAt_id' x)).add ((hasDerivAt_pow 3 x).div_const 6)
      exact this.congr_deriv (by push_cast; ring))
    (by norm_num) (fun y _ => by have := Real.one_sub_sq_div_two_le_cos (x := y); linarith) hx
  linarith

lemma cos_le_quartic {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := nonneg_of_hasDerivAt (f := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x)
    (f' := fun x => -x + x ^ 3 / 6 + Real.sin x)
    (fun x => by
      have := (((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 4 x).div_const 24)).sub (Real.hasDerivAt_cos x)
      exact this.congr_deriv (by push_cast; ring))
    (by norm_num) (fun y hy => by have := sin_ge_cubic hy.le; linarith) hx
  linarith

lemma sin_le_quintic {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := nonneg_of_hasDerivAt (f := fun x => x - x ^ 3 / 6 + x ^ 5 / 120 - Real.sin x)
    (f' := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x)
    (fun x => by
      have := (((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
        ((hasDerivAt_pow 5 x).div_const 120)).sub (Real.hasDerivAt_sin x)
      exact this.congr_deriv (by push_cast; ring))
    (by norm_num) (fun y hy => by have := cos_le_quartic hy.le; linarith) hx
  linarith

/-! ### The inequality on the line -/

/-- The polynomial inequality for `t² ≤ 7/4`. -/
lemma poly_A {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2) (h : t ^ 2 ≤ 7 / 4) :
    (0.0538 : ℝ) ^ 2 * ((t ^ 2 + 1 / 4) ^ 2 * (t ^ 2 + 9 / 4)) < 57 / 32 + 9 * t ^ 2 / 8 +
      1.41422 * ((t ^ 2 / 2 - 7 / 8) -
        2 * t * (0.6932 * t - (0.6932 * t) ^ 3 / 6 + (0.6932 * t) ^ 5 / 120)) := by
  nlinarith [mul_nonneg ht0 (sub_nonneg.2 ht2), sq_nonneg t, pow_nonneg ht0 3, pow_nonneg ht0 4,
    pow_nonneg ht0 5, pow_nonneg ht0 6]

/-- The polynomial inequality for `t² ≥ 7/4`. -/
lemma poly_B {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2) (h : 7 / 4 ≤ t ^ 2) :
    (0.0538 : ℝ) ^ 2 * ((t ^ 2 + 1 / 4) ^ 2 * (t ^ 2 + 9 / 4)) < 57 / 32 + 9 * t ^ 2 / 8 +
      1.41422 * -(2 * t * (0.6932 * t - (0.6932 * t) ^ 3 / 6 + (0.6932 * t) ^ 5 / 120)) := by
  nlinarith [mul_nonneg ht0 (sub_nonneg.2 ht2), sq_nonneg t, pow_nonneg ht0 3, pow_nonneg ht0 4,
    pow_nonneg ht0 5, pow_nonneg ht0 6]

lemma poly_base {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
    (0.0538 : ℝ) ^ 2 * ((t ^ 2 + 1 / 4) ^ 2 * (t ^ 2 + 9 / 4)) < 57 / 32 + 9 * t ^ 2 / 8 := by
  nlinarith [mul_nonneg ht0 (sub_nonneg.2 ht2), sq_nonneg t, pow_nonneg ht0 3, pow_nonneg ht0 4,
    pow_nonneg ht0 5, pow_nonneg ht0 6]

/-- `x − x³/6 + x⁵/120` is increasing on `[0, 1.3864]`. -/
lemma quintic_mono {θ b : ℝ} (hθ0 : 0 ≤ θ) (hθb : θ ≤ b) (hb1 : b ≤ 1.3864) :
    θ - θ ^ 3 / 6 + θ ^ 5 / 120 ≤ b - b ^ 3 / 6 + b ^ 5 / 120 := by
  have hb0 : 0 ≤ b := hθ0.trans hθb
  have hsq : b ^ 2 + b * θ + θ ^ 2 ≤ 6 := by nlinarith
  have hQ : 0 ≤ 1 - (b ^ 2 + b * θ + θ ^ 2) / 6 +
      (b ^ 4 + b ^ 3 * θ + b ^ 2 * θ ^ 2 + b * θ ^ 3 + θ ^ 4) / 120 := by
    have : 0 ≤ b ^ 4 + b ^ 3 * θ + b ^ 2 * θ ^ 2 + b * θ ^ 3 + θ ^ 4 := by positivity
    linarith
  have e : (b - b ^ 3 / 6 + b ^ 5 / 120) - (θ - θ ^ 3 / 6 + θ ^ 5 / 120) = (b - θ) *
      (1 - (b ^ 2 + b * θ + θ ^ 2) / 6 +
        (b ^ 4 + b ^ 3 * θ + b ^ 2 * θ ^ 2 + b * θ ^ 3 + θ ^ 4) / 120) := by ring
  nlinarith [mul_nonneg (sub_nonneg.2 hθb) hQ]

/-- The real inequality behind the theorem, for `0 ≤ t ≤ 2`, `θ = t log 2`, `p = 2^{−1/2}`. -/
lemma key_ineq {t θ p C S c : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2)
    (hθl : 0.6931 * t ≤ θ) (hθu : θ ≤ 0.6932 * t)
    (hp2 : p ^ 2 = 1 / 2) (hp0 : 0 < p)
    (hC1 : 1 - θ ^ 2 / 2 ≤ C) (hC2 : C ≤ 1) (hS1 : S ≤ θ - θ ^ 3 / 6 + θ ^ 5 / 120)
    (hCS : C ^ 2 + S ^ 2 = 1) (hc0 : 0 ≤ c) (hc : c ≤ 0.0538) :
    c ^ 2 * ((t ^ 2 + 1 / 4) ^ 2 * (t ^ 2 + 9 / 4)) <
      (-1 / 2 + p * (7 / 4 * C + t / 2 * S)) ^ 2 + (t + p * (t / 2 * C - 7 / 4 * S)) ^ 2 := by
  have hexp : (-1 / 2 + p * (7 / 4 * C + t / 2 * S)) ^ 2 + (t + p * (t / 2 * C - 7 / 4 * S)) ^ 2
      = 57 / 32 + 9 * t ^ 2 / 8 + 2 * p * (C * (t ^ 2 / 2 - 7 / 8) - 2 * t * S) := by
    linear_combination (49 / 16 + t ^ 2 / 4) * (p ^ 2 * hCS + hp2)
  rw [hexp]
  have hpu : p ≤ 0.70711 := by nlinarith
  have hθ0 : 0 ≤ θ := by linarith
  have hS' : S ≤ 0.6932 * t - (0.6932 * t) ^ 3 / 6 + (0.6932 * t) ^ 5 / 120 :=
    hS1.trans (quintic_mono hθ0 hθu (by linarith))
  have hc2 : c ^ 2 ≤ 0.0538 ^ 2 := pow_le_pow_left₀ hc0 hc 2
  have hR0 : 0 ≤ (t ^ 2 + 1 / 4) ^ 2 * (t ^ 2 + 9 / 4) := by positivity
  have hcR : c ^ 2 * ((t ^ 2 + 1 / 4) ^ 2 * (t ^ 2 + 9 / 4)) ≤
      0.0538 ^ 2 * ((t ^ 2 + 1 / 4) ^ 2 * (t ^ 2 + 9 / 4)) := mul_le_mul_of_nonneg_right hc2 hR0
  have hbase := poly_base ht0 ht2
  have h2tS : 2 * t * S ≤ 2 * t * (0.6932 * t - (0.6932 * t) ^ 3 / 6 + (0.6932 * t) ^ 5 / 120) :=
    mul_le_mul_of_nonneg_left hS' (by positivity)
  -- a lower bound `Y₀ ≤ Y` and the polynomial inequality for `Y₀`
  obtain ⟨Y₀, hY, hpoly⟩ : ∃ Y₀ : ℝ, Y₀ ≤ C * (t ^ 2 / 2 - 7 / 8) - 2 * t * S ∧
      (0.0538 : ℝ) ^ 2 * ((t ^ 2 + 1 / 4) ^ 2 * (t ^ 2 + 9 / 4)) <
        57 / 32 + 9 * t ^ 2 / 8 + 1.41422 * Y₀ := by
    rcases le_total (t ^ 2) (7 / 4) with h | h
    · refine ⟨_, ?_, poly_A ht0 ht2 h⟩
      have := mul_nonneg (sub_nonneg.2 hC2) (show 0 ≤ -(t ^ 2 / 2 - 7 / 8) by linarith)
      linarith
    · refine ⟨_, ?_, poly_B ht0 ht2 h⟩
      have hθ2 : θ ^ 2 ≤ 2 := by nlinarith
      have hC0 : 0 ≤ C := by linarith
      have := mul_nonneg hC0 (show 0 ≤ t ^ 2 / 2 - 7 / 8 by linarith)
      linarith
  have h2p : 2 * p * Y₀ ≤ 2 * p * (C * (t ^ 2 / 2 - 7 / 8) - 2 * t * S) :=
    mul_le_mul_of_nonneg_left hY (by positivity)
  rcases le_or_gt Y₀ 0 with hY0 | hY0
  · have : 1.41422 * Y₀ ≤ 2 * p * Y₀ := by nlinarith
    linarith
  · have : 0 < 2 * p * Y₀ := by positivity
    linarith

/-- `2^{−s}` on the critical line: real part `p cos θ`, imaginary part `−p sin θ`,
`p = e^{−(log 2)/2}`, `θ = t log 2`. -/
lemma two_cpow_neg_line (t : ℝ) :
    ((2 : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + t * I))).re =
        Real.exp (-(Real.log 2 / 2)) * Real.cos (t * Real.log 2) ∧
      ((2 : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + t * I))).im =
        -(Real.exp (-(Real.log 2 / 2)) * Real.sin (t * Real.log 2)) := by
  have hlog : Complex.log 2 = ((Real.log 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_log (by norm_num)]; norm_num
  rw [Complex.cpow_def_of_ne_zero two_ne_zero, hlog, Complex.exp_re, Complex.exp_im]
  have hre : (((Real.log 2 : ℝ) : ℂ) * -(((1 / 2 : ℝ) : ℂ) + t * I)).re = -(Real.log 2 / 2) := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
      Complex.neg_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]; ring
  have him : (((Real.log 2 : ℝ) : ℂ) * -(((1 / 2 : ℝ) : ℂ) + t * I)).im = -(t * Real.log 2) := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
      Complex.neg_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]; ring
  rw [hre, him, Real.cos_neg, Real.sin_neg]
  exact ⟨rfl, by ring⟩

/-- **No zero of ζ on the critical line with `0 ≤ t ≤ 2`.** -/
theorem zeta_ne_zero_line_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
    riemannZeta (((1 / 2 : ℝ) : ℂ) + t * I) ≠ 0 := by
  set s : ℂ := ((1 / 2 : ℝ) : ℂ) + t * I with hs
  have hsre : s.re = 1 / 2 := by simp [hs]
  have hsim : s.im = t := by simp [hs]
  have hσ : 0 < s.re := by rw [hsre]; norm_num
  have hs1 : s ≠ 1 := by
    intro h; have := congrArg Complex.re h; rw [hsre] at this; norm_num at this
  have hsm1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  set J := ∫ x in Ioi (2 : ℝ), ((⌊x⌋ : ℂ) + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) with hJ
  set w : ℂ := (2 : ℂ) ^ (-s) with hw
  intro hz
  rw [zeta_eq_two hσ hs1, ← hJ, ← hw] at hz
  have key : (s - 1) + w * (s + 3) / 2 = -(s * (s - 1) * J) := by
    have h2 : 2 * w / (s - 1) * (s - 1) = 2 * w := div_mul_cancel₀ _ hsm1
    linear_combination (s - 1) * hz - h2
  -- the right side
  set c : ℝ := (Real.pi ^ 2 / 6 - 1) / 12 with hc
  have hJb : ‖J‖ ≤ ‖s + 1‖ * c := norm_J2_le hσ
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d4
  have hc0 : 0 ≤ c := by rw [hc]; nlinarith
  have hcu : c ≤ 0.0538 := by rw [hc]; nlinarith
  have hn2 : ‖s‖ ^ 2 = t ^ 2 + 1 / 4 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hsre, hsim]; ring
  have hn3 : ‖s - 1‖ ^ 2 = t ^ 2 + 1 / 4 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [hsre, hsim]; ring
  have hn4 : ‖s + 1‖ ^ 2 = t ^ 2 + 9 / 4 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [hsre, hsim]; ring
  have hR : ‖(s - 1) + w * (s + 3) / 2‖ ^ 2 ≤ c ^ 2 * ((t ^ 2 + 1 / 4) ^ 2 * (t ^ 2 + 9 / 4)) := by
    rw [key, norm_neg, norm_mul, norm_mul]
    have h1 : ‖s‖ * ‖s - 1‖ * ‖J‖ ≤ ‖s‖ * ‖s - 1‖ * (‖s + 1‖ * c) :=
      mul_le_mul_of_nonneg_left hJb (by positivity)
    have h2 : 0 ≤ ‖s‖ * ‖s - 1‖ * ‖J‖ := by positivity
    calc (‖s‖ * ‖s - 1‖ * ‖J‖) ^ 2 ≤ (‖s‖ * ‖s - 1‖ * (‖s + 1‖ * c)) ^ 2 :=
          pow_le_pow_left₀ h2 h1 2
      _ = ‖s‖ ^ 2 * ‖s - 1‖ ^ 2 * ‖s + 1‖ ^ 2 * c ^ 2 := by ring
      _ = c ^ 2 * ((t ^ 2 + 1 / 4) ^ 2 * (t ^ 2 + 9 / 4)) := by rw [hn2, hn3, hn4]; ring
  -- the left side
  set L := Real.log 2 with hL
  set p := Real.exp (-(L / 2)) with hp
  set θ := t * L with hθ
  obtain ⟨hwre, hwim⟩ := two_cpow_neg_line t
  rw [← hs, ← hw] at hwre hwim
  have hLre : ((s - 1) + w * (s + 3) / 2).re = -1 / 2 + p * (7 / 4 * Real.cos θ + t / 2 * Real.sin θ) := by
    simp [hsre, hsim, hwre, hwim]; ring
  have hLim : ((s - 1) + w * (s + 3) / 2).im = t + p * (t / 2 * Real.cos θ - 7 / 4 * Real.sin θ) := by
    simp [hsre, hsim, hwre, hwim]; ring
  have hL2 : ‖(s - 1) + w * (s + 3) / 2‖ ^ 2 =
      (-1 / 2 + p * (7 / 4 * Real.cos θ + t / 2 * Real.sin θ)) ^ 2 +
        (t + p * (t / 2 * Real.cos θ - 7 / 4 * Real.sin θ)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hLre, hLim]; ring
  have hlo := Real.log_two_gt_d9
  have hhi := Real.log_two_lt_d9
  have hθl : 0.6931 * t ≤ θ := by rw [hθ]; nlinarith
  have hθu : θ ≤ 0.6932 * t := by rw [hθ]; nlinarith
  have hp2 : p ^ 2 = 1 / 2 := by
    rw [hp, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * -(L / 2) = -L by push_cast; ring, Real.exp_neg,
      hL, Real.exp_log (by norm_num)]
    norm_num
  have hp0 : 0 < p := Real.exp_pos _
  have hθ0 : 0 ≤ θ := by linarith
  have hS0 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith)
  have hk := key_ineq ht0 ht2 hθl hθu hp2 hp0 (Real.one_sub_sq_div_two_le_cos (x := θ))
    (Real.cos_le_one θ) (sin_le_quintic hθ0) (Real.cos_sq_add_sin_sq θ) hc0 hcu
  rw [← hL2] at hk
  linarith

/-- **`LandauMertens.LowLineZeroFree` holds**: `ζ(1/2 + it) ≠ 0` for `|t| ≤ 2`. -/
theorem zeta_ne_zero_line {t : ℝ} (ht : |t| ≤ 2) :
    riemannZeta (((1 / 2 : ℝ) : ℂ) + t * I) ≠ 0 := by
  rcases le_or_gt 0 t with h0 | h0
  · exact zeta_ne_zero_line_nonneg h0 (le_trans (le_abs_self t) ht)
  · have e : (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) =
        (starRingEnd ℂ) (((1 / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I) := by
      apply Complex.ext <;> simp
    rw [e, riemannZeta_conj, map_ne_zero]
    exact zeta_ne_zero_line_nonneg (by linarith) (by rw [abs_of_neg h0] at ht; linarith)

end LeanClassics.ZetaLowLine
