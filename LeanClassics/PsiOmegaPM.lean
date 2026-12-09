/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/PsiOmegaPM.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import LeanClassics.PsiSign

/-!
# Landau's Ω± theorem for ψ: `ψ(x) − x = Ω±(x^θ)` for every `θ < 1/2`

`psi_sub_omega_pm`: for `0 ≤ θ < 1/2` and every real `c`, `ψ(n) − n > c n^θ` for infinitely many
`n`, and `ψ(n) − n < −c n^θ` for infinitely many `n`. This strengthens `PsiSign` (`c = 0`) and the
one-sided `PsiOmega.psi_sub_not_isBigO`. (E. Schmidt's 1903 `Ω±(√x)` is not proved here.)

Proof, as in `PsiSign`, with `A(n) = ψ(n) − n`. Suppose `b(n) = c n^θ + ε A(n) ≥ 0` for all
`n ≥ N₀` (`ε = ±1`, or any `ε ≠ 0`), and let `b(n) = 0` for `n < N₀`. Then
`L(A, w) = L(P, w) + ε⁻¹ L(b, w) − ε⁻¹ c ζ(w − θ)` with `P` finitely supported, and
  `Φ(w) = L(A, w)(w − 1)h(w − 1) + E(w − 1)h(w − 1) + h'(w − 1) + ζ₀(w − 1)h(w − 1)`
vanishes on `Re w > 2` and is holomorphic where `L(b, ·)` converges absolutely and `Re w > 1 + θ`.
Landau's theorem (`LandauNonneg`) pushes the abscissa of `b` down to `1 + θ` (`h ≠ 0` on `(0, 1]`),
so `g(s) = s L(A, s + 1) + E(s)` continues `−ζ'/ζ − ζ` to `Re s > θ`, and the comparison of the
analytic orders of `h` and `h'` rules out zeros of ζ there, against Hardy's zeros on `Re s = 1/2`.
-/

open Complex Filter Topology LSeries

noncomputable section

namespace LeanClassics.PsiOmegaPM

open LeanClassics.Psi (a A A_eq)
open LeanClassics.PsiSign (K K_pos abs_psi_sub_le norm_A_le A_zero E E_eq E_differentiableOn
  LSeries_a_mul hE_at hh_at hh'_at hz0_at riemannZeta₁_ne_zero_of_real)

/-- `Q(n) = n^θ`. -/
def Q (θ : ℝ) (n : ℕ) : ℂ := (n : ℂ) ^ (θ : ℂ)

lemma norm_Q (θ : ℝ) (n : ℕ) : ‖Q θ n‖ = (n : ℝ) ^ θ := by
  rw [Q, show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]

lemma LSeriesSummable_Q (θ : ℝ) {w : ℂ} (hw : 1 + θ < w.re) : LSeriesSummable (Q θ) w :=
  LSeriesSummable_of_le_const_mul_rpow (x := 1 + θ) hw
    ⟨1, fun n _ => by rw [norm_Q, one_mul, show 1 + θ - 1 = θ by ring]⟩

lemma LSeries_Q (θ : ℝ) {w : ℂ} (hw : 1 + θ < w.re) :
    LSeries (Q θ) w = riemannZeta (w - θ) := by
  rw [zeta_eq_tsum_one_div_nat_cpow (by simp; linarith), LSeries]
  congr 1; funext n
  rcases eq_or_ne n 0 with rfl | hn
  · have : (w - θ) ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    simp [Complex.zero_cpow this]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [term_of_ne_zero hn, Q, Complex.cpow_sub _ _ hn']
  field_simp

variable (θ c : ℝ) (N₀ : ℕ) (ε : ℝ)

/-- `b(n) = c n^θ + ε (ψ(n) − n)` for `n ≥ N₀`, else 0. -/
def b (n : ℕ) : ℝ := if n < N₀ then 0 else c * (n : ℝ) ^ θ + ε * (Chebyshev.psi n - n)

/-- The finitely supported correction. -/
def P (n : ℕ) : ℂ := if n < N₀ then A n + (ε : ℂ)⁻¹ * c * Q θ n else 0

/-- `b` as a complex sequence. -/
def B (n : ℕ) : ℂ := (b θ c N₀ ε n : ℂ)

lemma A_split (hε : ε ≠ 0) :
    A = P θ c N₀ ε + (ε⁻¹ : ℂ) • B θ c N₀ ε - ((ε : ℂ)⁻¹ * c) • Q θ := by
  funext n
  have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε
  have hQ : ((n : ℝ) ^ θ : ℝ) = Q θ n := by
    rw [Q, Complex.ofReal_cpow (Nat.cast_nonneg n)]; push_cast; rfl
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, P, B, b]
  split_ifs
  · push_cast; ring
  · rw [A_eq, zero_add]; push_cast; rw [hQ]; field_simp; ring

lemma LSeriesSummable_P (w : ℂ) : LSeriesSummable (P θ c N₀ ε) w := by
  refine summable_of_ne_finset_zero (s := Finset.range N₀) fun n hn => ?_
  rw [Finset.mem_range, not_lt] at hn
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  rw [term_of_ne_zero hn0]
  simp [P, not_lt.mpr hn]

lemma abscissa_P : abscissaOfAbsConv (P θ c N₀ ε) = ⊥ := by
  refine le_bot_iff.mp (abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable' fun y _ => ?_)
  exact LSeriesSummable_P θ c N₀ ε y

lemma P_differentiable : Differentiable ℂ (LSeries (P θ c N₀ ε)) := fun w =>
  (LSeries_hasDerivAt (by rw [abscissa_P]; exact EReal.bot_lt_coe _)).differentiableAt

lemma LSeriesSummable_B (hθ1 : θ ≤ 1) {w : ℂ} (hw : 2 < w.re) :
    LSeriesSummable (B θ c N₀ ε) w :=
  LSeriesSummable_of_le_const_mul_rpow (x := 2) hw
    ⟨|c| + |ε| * K, fun n hn => by
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
      simp only [B, b, Complex.norm_real, Real.norm_eq_abs]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
      have hpow : (n : ℝ) ^ θ ≤ n := by
        calc (n : ℝ) ^ θ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 hθ1
          _ = n := Real.rpow_one _
      have hp0 : 0 ≤ (n : ℝ) ^ θ := Real.rpow_nonneg (Nat.cast_nonneg n) _
      split_ifs
      · simp only [abs_zero]; have := K_pos; positivity
      · refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hp0, add_mul, mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_left hpow (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (abs_psi_sub_le n) (abs_nonneg _))⟩

lemma abscissa_B_le (hθ1 : θ ≤ 1) : abscissaOfAbsConv (B θ c N₀ ε) ≤ ((2 : ℝ) : EReal) :=
  abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
    LSeriesSummable_B θ c N₀ ε hθ1 (by simpa using hy)

lemma LSeries_A (hε : ε ≠ 0) (hθ : θ < 1) {w : ℂ} (hw : 2 < w.re) :
    LSeries A w = LSeries (P θ c N₀ ε) w + (ε : ℂ)⁻¹ * LSeries (B θ c N₀ ε) w -
      (ε : ℂ)⁻¹ * c * riemannZeta (w - θ) := by
  have hQ := LSeriesSummable_Q θ (w := w) (by linarith)
  rw [A_split θ c N₀ ε hε, LSeries_sub ((LSeriesSummable_P θ c N₀ ε w).add
    ((LSeriesSummable_B θ c N₀ ε hθ.le hw).smul _)) (hQ.smul _),
    LSeries_add (LSeriesSummable_P θ c N₀ ε w) ((LSeriesSummable_B θ c N₀ ε hθ.le hw).smul _),
    LSeries_smul, LSeries_smul, LSeries_Q θ (by linarith)]

/-! ### The function Φ -/

/-- `Φ(w) = L(A, w)(w − 1)h(w − 1) + E(w − 1)h(w − 1) + h'(w − 1) + ζ₀(w − 1)h(w − 1)`, with
`L(A, w) = L(P, w) + ε⁻¹ L(B, w) − ε⁻¹ c ζ(w − θ)`. -/
def Φ (w : ℂ) : ℂ :=
  (LSeries (P θ c N₀ ε) w + (ε : ℂ)⁻¹ * LSeries (B θ c N₀ ε) w -
      (ε : ℂ)⁻¹ * c * riemannZeta (w - θ)) * (w - 1) * riemannZeta₁ (w - 1) +
    E (w - 1) * riemannZeta₁ (w - 1) + deriv riemannZeta₁ (w - 1) +
      riemannZeta₀ (w - 1) * riemannZeta₁ (w - 1)

lemma Φ_eq_zero (hε : ε ≠ 0) (hθ : θ < 1) {w : ℂ} (hw : 2 < w.re) : Φ θ c N₀ ε w = 0 := by
  set s := w - 1 with hs
  have hs1 : 1 < s.re := by simp [hs]; linarith
  have hw' : w = s + 1 := by rw [hs]; ring
  have hE := E_eq hs1
  have hL := LSeries_a_mul hs1
  rw [Φ, ← LSeries_A θ c N₀ ε hε hθ hw, ← hs, hw']
  linear_combination (riemannZeta₁ s) * hE + hL

lemma hzθ_at {w : ℂ} (hw : 1 + θ < w.re) :
    DifferentiableAt ℂ (fun w : ℂ => riemannZeta (w - θ)) w := by
  have hne : w - θ ≠ 1 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  exact (differentiableAt_riemannZeta hne).comp w (differentiableAt_id.sub_const _)

lemma Φ_analyticOn (hθ0 : 0 ≤ θ) {t : ℝ} (ht : 1 + θ ≤ t)
    (habs : abscissaOfAbsConv (B θ c N₀ ε) ≤ t) :
    AnalyticOnNhd ℂ (Φ θ c N₀ ε) {w : ℂ | t < w.re} := by
  have hU : IsOpen {w : ℂ | t < w.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) hU
  have hw : t < w.re := hw
  have hB : DifferentiableAt ℂ (LSeries (B θ c N₀ ε)) w :=
    (LSeries_hasDerivAt (habs.trans_lt (by exact_mod_cast hw))).differentiableAt
  have hL : DifferentiableAt ℂ (fun w => LSeries (P θ c N₀ ε) w + (ε : ℂ)⁻¹ *
      LSeries (B θ c N₀ ε) w - (ε : ℂ)⁻¹ * c * riemannZeta (w - θ)) w :=
    ((P_differentiable θ c N₀ ε w).add (hB.const_mul _)).sub
      ((hzθ_at θ (by linarith)).const_mul _)
  exact ((hL.mul (differentiableAt_id.sub_const 1)).mul (hh_at w) |>.add
    ((hE_at (by linarith)).mul (hh_at w)) |>.add (hh'_at w) |>.add
      ((hz0_at w).mul (hh_at w))).differentiableWithinAt

lemma Φ_eqOn_zero (hε : ε ≠ 0) (hθ0 : 0 ≤ θ) (hθ : θ < 1) {t : ℝ} (ht : 1 + θ ≤ t)
    (habs : abscissaOfAbsConv (B θ c N₀ ε) ≤ t) :
    Set.EqOn (Φ θ c N₀ ε) 0 {w : ℂ | t < w.re} := by
  set z₀ : ℂ := ((max t 2 + 1 : ℝ) : ℂ)
  have hz₀ : z₀ ∈ {w : ℂ | t < w.re} := by
    simp only [Set.mem_ofPred_eq, z₀, ofReal_re]; linarith [le_max_left t 2]
  refine (Φ_analyticOn θ c N₀ ε hθ0 ht habs).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_halfSpace_re_gt _).isPreconnected hz₀ ?_
  have : {w : ℂ | 2 < w.re} ∈ 𝓝 z₀ :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by simp only [Set.mem_ofPred_eq, z₀, ofReal_re]; linarith [le_max_right t 2])
  filter_upwards [this] with w hw using Φ_eq_zero θ c N₀ ε hε hθ hw

/-! ### Landau's theorem forces the abscissa down to 1 + θ -/

lemma abscissa_B_le_one_add (hε : ε ≠ 0) (hθ0 : 0 ≤ θ) (hθ : θ < 1)
    (hb : ∀ n, 0 ≤ b θ c N₀ ε n) :
    abscissaOfAbsConv (B θ c N₀ ε) ≤ ((1 + θ : ℝ) : EReal) := by
  by_contra hlt
  push Not at hlt
  have hle := abscissa_B_le θ c N₀ ε hθ.le
  obtain ⟨wc, hwc⟩ : ∃ wc : ℝ, abscissaOfAbsConv (B θ c N₀ ε) = wc := by
    induction h : abscissaOfAbsConv (B θ c N₀ ε) with
    | coe x => exact ⟨x, rfl⟩
    | bot => rw [h] at hlt; exact absurd hlt (not_lt.mpr bot_le)
    | top => rw [h] at hle; exact absurd hle (by simp)
  rw [hwc] at hlt hle
  have hwc1 : 1 + θ < wc := by exact_mod_cast hlt
  have hwc2 : wc ≤ 2 := EReal.coe_le_coe_iff.mp hle
  have hΦ := Φ_eqOn_zero θ c N₀ ε hε hθ0 hθ hwc1.le (le_of_eq hwc)
  have hh0 : riemannZeta₁ ((wc : ℂ) - 1) ≠ 0 := by
    have := riemannZeta₁_ne_zero_of_real (x := wc - 1) (by linarith) (by linarith)
    simpa using this
  have hcont : ContinuousAt (fun w : ℂ => riemannZeta₁ (w - 1)) (wc : ℂ) :=
    (differentiable_riemannZeta₁.continuous.comp (continuous_id.sub continuous_const)).continuousAt
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually_ne hh0)
  set r : ℝ := min r₁ (wc - (1 + θ)) with hr
  have hr0 : 0 < r := lt_min hr₁ (by linarith)
  have hball : ∀ w ∈ Metric.ball (wc : ℂ) r, riemannZeta₁ (w - 1) ≠ 0 ∧ 1 + θ < w.re := by
    intro w hw
    rw [Metric.mem_ball] at hw
    refine ⟨hball₁ (lt_of_lt_of_le hw (min_le_left _ _)), ?_⟩
    have h1 := Complex.abs_re_le_norm (w - wc)
    rw [← dist_eq] at h1
    simp only [sub_re, ofReal_re] at h1
    have h2 := neg_abs_le (w.re - wc)
    have h3 : dist w wc < wc - (1 + θ) := lt_of_lt_of_le hw (min_le_right _ _)
    linarith
  set H : ℂ → ℂ := fun w => ε * ((-deriv riemannZeta₁ (w - 1) -
    riemannZeta₀ (w - 1) * riemannZeta₁ (w - 1) - E (w - 1) * riemannZeta₁ (w - 1)) /
      ((w - 1) * riemannZeta₁ (w - 1)) - LSeries (P θ c N₀ ε) w) + c * riemannZeta (w - θ)
    with hH
  have hHdiff : ∀ w ∈ Metric.ball (wc : ℂ) r, DifferentiableAt ℂ H w := by
    intro w hw
    obtain ⟨hhw, hre⟩ := hball w hw
    have hw1 : w - 1 ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    exact ((((((hh'_at w).neg.sub ((hz0_at w).mul (hh_at w))).sub
      ((hE_at (by linarith)).mul (hh_at w))).div
        ((differentiableAt_id.sub_const 1).mul (hh_at w)) (mul_ne_zero hw1 hhw)).sub
          (P_differentiable θ c N₀ ε w)).const_mul ε).add ((hzθ_at θ hre).const_mul c)
  have hagree : ∀ w ∈ Metric.ball (wc : ℂ) r, wc < w.re →
      LSeries (B θ c N₀ ε) w = H w := by
    intro w hw hre
    obtain ⟨hhw, hre'⟩ := hball w hw
    have hw1 : w - 1 ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    have h0 := hΦ (show w ∈ {w : ℂ | wc < w.re} from hre)
    simp only [Φ, Pi.zero_apply] at h0
    have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε
    have hden : (w - 1) * riemannZeta₁ (w - 1) ≠ 0 := mul_ne_zero hw1 hhw
    rw [hH]
    simp only
    linear_combination (norm := skip) ((ε : ℂ) / ((w - 1) * riemannZeta₁ (w - 1))) * h0
    field_simp
    ring
  set G : ℂ → ℂ := fun w => if wc < w.re then LSeries (B θ c N₀ ε) w else H w with hG
  have hHalf : IsOpen {w : ℂ | wc < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hGdiff : DifferentiableOn ℂ G ({w : ℂ | wc < w.re} ∪ Metric.ball (wc : ℂ) r) := by
    rintro w (hw | hw)
    · have hev : G =ᶠ[𝓝 w] LSeries (B θ c N₀ ε) := by
        filter_upwards [hHalf.mem_nhds hw] with z hz
        simp only [hG, if_pos (show wc < z.re from hz)]
      have hL : DifferentiableAt ℂ (LSeries (B θ c N₀ ε)) w :=
        (LSeries_hasDerivAt (by rw [hwc]; exact_mod_cast (show wc < w.re from hw))).differentiableAt
      exact (hL.congr_of_eventuallyEq hev).differentiableWithinAt
    · have hev : G =ᶠ[𝓝 w] H := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hw] with z hz
        simp only [hG]
        split_ifs with hre
        · exact hagree z hz hre
        · rfl
      exact ((hHdiff w hw).congr_of_eventuallyEq hev).differentiableWithinAt
  have hGL : Set.EqOn G (LSeries (B θ c N₀ ε)) {w : ℂ | wc < w.re} := fun w hw => by
    simp only [hG, if_pos (show wc < w.re from hw)]
  exact LandauNonneg.landau_nonneg (a := b θ c N₀ ε) hb hwc hr0 hGdiff hGL

/-! ### No zeros with Re s > θ -/

/-- `g(s) = s (L(P, s + 1) + ε⁻¹ L(B, s + 1) − ε⁻¹ c ζ(s + 1 − θ)) + E(s)`. -/
def g (s : ℂ) : ℂ :=
  s * (LSeries (P θ c N₀ ε) (s + 1) + (ε : ℂ)⁻¹ * LSeries (B θ c N₀ ε) (s + 1) -
    (ε : ℂ)⁻¹ * c * riemannZeta (s + 1 - θ)) + E s

lemma g_eq (hε : ε ≠ 0) (hθ : θ < 1) {s : ℂ} (hs : 1 < s.re) : g θ c N₀ ε s = LSeries a s := by
  rw [g, ← LSeries_A θ c N₀ ε hε hθ (by simp; linarith), E_eq hs]; ring

lemma g_differentiableAt (hθ0 : 0 ≤ θ)
    (habs : abscissaOfAbsConv (B θ c N₀ ε) ≤ ((1 + θ : ℝ) : EReal)) {s : ℂ} (hs : θ < s.re) :
    DifferentiableAt ℂ (g θ c N₀ ε) s := by
  have hs1 : 1 + θ < (s + 1).re := by simp; linarith
  have hB : DifferentiableAt ℂ (LSeries (B θ c N₀ ε)) (s + 1) :=
    (LSeries_hasDerivAt (habs.trans_lt (by exact_mod_cast hs1))).differentiableAt
  have hB' : DifferentiableAt ℂ (fun s => LSeries (B θ c N₀ ε) (s + 1)) s :=
    hB.comp s (differentiableAt_id.add_const 1)
  have hP' : DifferentiableAt ℂ (fun s => LSeries (P θ c N₀ ε) (s + 1)) s :=
    (P_differentiable θ c N₀ ε (s + 1)).comp s (differentiableAt_id.add_const 1)
  have hZ : DifferentiableAt ℂ (fun s : ℂ => riemannZeta (s + 1 - θ)) s :=
    (hzθ_at θ hs1).comp (f := fun s : ℂ => s + 1) s (differentiableAt_id.add_const (1 : ℂ))
  have hE : DifferentiableAt ℂ E s :=
    E_differentiableOn.differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show 0 < s.re by linarith))
  exact (differentiableAt_id.mul ((hP'.add (hB'.const_mul _)).sub (hZ.const_mul _))).add hE

theorem riemannZeta_ne_zero (hε : ε ≠ 0) (hθ0 : 0 ≤ θ) (hθ : θ < 1)
    (hb : ∀ n, 0 ≤ b θ c N₀ ε n) {s : ℂ} (hs : θ < s.re) (hs1 : s ≠ 1) :
    riemannZeta s ≠ 0 := by
  have habs := abscissa_B_le_one_add θ c N₀ ε hε hθ0 (by linarith) hb
  set h := riemannZeta₁ with hh
  set U : Set ℂ := {z | θ < z.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : Convex ℝ U := convex_halfSpace_re_gt _
  have hgA : AnalyticOnNhd ℂ (g θ c N₀ ε) U :=
    DifferentiableOn.analyticOnNhd (f := g θ c N₀ ε)
      (fun z hz => (g_differentiableAt θ c N₀ ε hθ0 habs hz).differentiableWithinAt) hUo
  have hhA : ∀ z, AnalyticAt ℂ h z := fun z => differentiable_riemannZeta₁.analyticAt z
  have hh'A : ∀ z, AnalyticAt ℂ (deriv h) z := fun z => (hhA z).deriv
  set Ψ : ℂ → ℂ := fun z =>
    (z - 1) * deriv h z - h z + (z - 1) * h z * g θ c N₀ ε z + h z ^ 2 with hΨ
  have hΨA : AnalyticOnNhd ℂ Ψ U := fun z hz =>
    ((((analyticAt_id.sub analyticAt_const).mul (hh'A z)).sub (hhA z)).add
      (((analyticAt_id.sub analyticAt_const).mul (hhA z)).mul (hgA z hz))).add ((hhA z).pow 2)
  have hΨ0 : Ψ =ᶠ[nhds 2] 0 := by
    have : {z : ℂ | 1 < z.re} ∈ nhds (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [this] with z hz
    have hz1 : z ≠ 1 := by rintro rfl; simp at hz
    have hζ : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hz
    have hg := g_eq θ c N₀ ε hε (by linarith) hz
    rw [Psi.LSeries_a hz] at hg
    have hhz : h z = (z - 1) * riemannZeta z := by
      show riemannZeta₁ z = _
      rw [riemannZeta_eq_inv_sub_mul hz1]; field_simp [sub_ne_zero.mpr hz1]
    have hd := Psi.deriv_riemannZeta_eq hz1
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have key1 : (z - 1) * deriv h z - h z = (z - 1) ^ 2 * deriv riemannZeta z := by
      rw [hd]; field_simp; rfl
    have key2 : riemannZeta z * g θ c N₀ ε z = -deriv riemannZeta z - riemannZeta z ^ 2 := by
      rw [hg]; field_simp
    simp only [hΨ, Pi.zero_apply]
    linear_combination key1 + (z - 1) ^ 2 * key2 +
      ((z - 1) * g θ c N₀ ε z + h z + (z - 1) * riemannZeta z) * hhz
  have hEq := hΨA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hUc.isPreconnected (show (2:ℂ) ∈ U by simp [hU]; linarith) hΨ0
  intro hz
  have hρ : h s = 0 := by
    rw [riemannZeta_eq_inv_sub_mul hs1] at hz
    simpa [sub_ne_zero.mpr hs1] using hz
  set k : ℂ → ℂ := fun z => 1 - (z - 1) * g θ c N₀ ε z - h z with hk
  have hloc : (fun z => (z - 1)) * deriv h =ᶠ[nhds s] h * k := by
    filter_upwards [hUo.mem_nhds hs] with z hz
    have := hEq hz
    simp only [hΨ, Pi.zero_apply] at this
    simp only [Pi.mul_apply, hk]
    linear_combination this
  have hkA : AnalyticAt ℂ k s :=
    (analyticAt_const.sub ((analyticAt_id.sub analyticAt_const).mul (hgA s hs))).sub (hhA s)
  have hlinA : AnalyticAt ℂ (fun z : ℂ => z - 1) s := by fun_prop
  have hord := analyticOrderAt_congr hloc
  rw [analyticOrderAt_mul hlinA (hh'A s),
    analyticOrderAt_mul (hhA s) hkA] at hord
  have hlin : analyticOrderAt (fun z : ℂ => z - 1) s = 0 :=
    hlinA.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hs1)
  rw [hlin, zero_add] at hord
  have hder := (hhA s).analyticOrderAt_deriv_add_one
  simp only [hρ, sub_zero] at hder
  have hfin : analyticOrderAt h s ≠ ⊤ := by
    refine (AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected (x := 1) (U := Set.univ)
      (fun z _ => hhA z) isPreconnected_univ trivial trivial ?_)
    rw [(hhA 1).analyticOrderAt_eq_zero.mpr (by simp [hh])]
    simp
  have hfin' : analyticOrderAt (deriv h) s ≠ ⊤ := by
    intro htop; rw [htop] at hder; simp at hder; exact hfin hder.symm
  have : analyticOrderAt (deriv h) s + 1 ≤ analyticOrderAt (deriv h) s := by
    calc analyticOrderAt (deriv h) s + 1 = analyticOrderAt h s := hder
      _ ≤ analyticOrderAt h s + analyticOrderAt k s := le_self_add
      _ = analyticOrderAt (deriv h) s := hord.symm
  exact absurd this (not_le.mpr (ENat.lt_add_one_iff hfin' |>.mpr le_rfl))

/-! ### The theorems -/

/-- **One-sided bounds fail**: for `0 ≤ θ < 1/2`, `ε ≠ 0` and any `c`,
`c n^θ + ε (ψ(n) − n) ≥ 0` cannot hold for all `n ≥ N₀`. -/
theorem not_eventually_bound {θ c : ℝ} {N₀ : ℕ} {ε : ℝ} (hε : ε ≠ 0) (hθ0 : 0 ≤ θ)
    (hθ : θ < 1 / 2) (h : ∀ n, N₀ ≤ n → 0 ≤ c * (n : ℝ) ^ θ + ε * (Chebyshev.psi n - n)) :
    False := by
  have hb : ∀ n, 0 ≤ b θ c N₀ ε n := by
    intro n
    simp only [b]
    split_ifs with hn
    · exact le_rfl
    · exact h n (not_lt.mp hn)
  obtain ⟨ρ, hρ0, hρre⟩ := riemannZeta_zeros_on_critical_line_infinite.nonempty
  have hρ1 : ρ ≠ 1 := by rintro rfl; norm_num at hρre
  exact riemannZeta_ne_zero θ c N₀ ε hε hθ0 (by linarith) hb (by rw [hρre]; exact hθ) hρ1 hρ0

/-- **Landau's Ω± theorem**: for `0 ≤ θ < 1/2` and every real `c`, `ψ(n) − n > c n^θ` for
infinitely many `n`, and `ψ(n) − n < −c n^θ` for infinitely many `n`. -/
theorem psi_sub_omega_pm {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1 / 2) (c : ℝ) :
    (∃ᶠ n : ℕ in atTop, c * (n : ℝ) ^ θ < Chebyshev.psi n - n) ∧
      (∃ᶠ n : ℕ in atTop, Chebyshev.psi n - n < -(c * (n : ℝ) ^ θ)) := by
  constructor
  · rw [Nat.frequently_atTop_iff_infinite]
    intro hfin
    obtain ⟨N₀, hN₀⟩ := hfin.bddAbove
    refine not_eventually_bound (c := c) (N₀ := N₀ + 1) (ε := -1) (by norm_num) hθ0 hθ
      fun n hn => ?_
    have : ¬ c * (n : ℝ) ^ θ < Chebyshev.psi n - n := fun hlt => by
      have := hN₀ (show n ∈ {n : ℕ | c * (n : ℝ) ^ θ < Chebyshev.psi n - n} from hlt); omega
    linarith [not_lt.mp this]
  · rw [Nat.frequently_atTop_iff_infinite]
    intro hfin
    obtain ⟨N₀, hN₀⟩ := hfin.bddAbove
    refine not_eventually_bound (c := c) (N₀ := N₀ + 1) (ε := 1) one_ne_zero hθ0 hθ
      fun n hn => ?_
    have : ¬ Chebyshev.psi n - n < -(c * (n : ℝ) ^ θ) := fun hlt => by
      have := hN₀ (show n ∈ {n : ℕ | Chebyshev.psi n - n < -(c * (n : ℝ) ^ θ)} from hlt); omega
    linarith [not_lt.mp this]

end LeanClassics.PsiOmegaPM
