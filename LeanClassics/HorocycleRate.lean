/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/HorocycleRate.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import Mathlib
import LeanClassics.HorocycleH2

/-!
# Horocycle tangent, rung H4 (forward): no zero right of `b` gives the `φ(c)/c` rate

Rung H3 (`HorocycleUnfold.integral_Eh_X`) turns the horocycle average of an incomplete Eisenstein series at
height `y = X⁻²` into `ψ(y) + X⁻¹ T_g(X)` with `T_g(X) = ∑ (φ(c)/c) g(c/X)` and a weight `g` with `g(0) ≠ 0`.
H1/H2 (weights supported away from 0, arithmetic `φ(n)`) do not apply to it verbatim. This file proves the
needed analogue (`phiRate_of_zeroFreeRight`): if ζ has no zero with `Re s > b`, `b < 1`, then for every smooth
compactly supported `g` there are constants with `T_g(X) = c₁ X + c₀ + O(X^{b−1+ε})` for every `ε > 0`.

Route (elementary; no contour integral):

* **P1** `T_eq_sum_G`: `φ(c)/c = ∑_{d∣c} μ(d)/d` gives `T_g(X) = ∑_d (μ(d)/d)(G(X/d) − g(0))`, `G(Y) = ∑_{m≥0} g(m/Y)`.
* **P2** `G_trap`: trapezoid rule (H2's `trapezoid_sum`): `R(Y) = G(Y) − g(0)/2 − Y ∫₀^A g` has `|R(Y)| ≤ K/Y`.
* **P3** `deriv_R_bound`: `G'(Y) = −(1/Y) G_k(Y)` with `k(u) = u g'(u)` and `∫ k = −∫ g`, so `|R'(Y)| ≤ K'/Y²`.
* **P4** `abel_R_bound`: Abel summation against `|M(t)| ≤ C t^r` gives `∑_{d ≤ (A+1)X} μ(d) R(X/d)/d = O(X^{r−1})`.
* **P5** `dirichlet_tail`: `∑_{k ≤ x} μ(k) k^{−s} = L_s + O(x^{r−s})` for `r < s`, with `L_s = s ∫₁^∞ M(t) t^{−s−1}`
  (no prime number theorem is used, so `L₁` is not identified with `0`).
* **P6** `T_bound`: `T_g(X) = (∫₀^A g) L₂ X − (g(0)/2) L₁ + O(X^{r−1})` for `0 < r < 1`.
* `phiRate_of_zeroFreeRight`: Littlewood's criterion `Unify.zeroFreeRight_iff_mertens_bound` supplies `r`.

Evenness of `g` is not needed. Nothing here is claimed new: it is the textbook Möbius/partial-summation argument.
The converse and the horocycle corollary are separate rungs.
-/

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace LeanClassics.HorocycleRate

open LeanClassics.HorocycleTotient

variable {g : ℝ → ℝ} {A : ℝ}

/-- The weighted totient sum `T_g(X) = ∑ (φ(c)/c) g(c/X)`. -/
def T (g : ℝ → ℝ) (X : ℝ) : ℝ := ∑' c : ℕ, ((c.totient : ℝ) / c) * g (c / X)

/-- `G(Y) = ∑_{m ≥ 0} g(m/Y)` (the `m = 0` term included). -/
def G (g : ℝ → ℝ) (Y : ℝ) : ℝ := ∑' m : ℕ, g (m / Y)

lemma T_eq_sum (hA : ∀ x, A < x → g x = 0) {X : ℝ} (hX : 0 < X) {N : ℕ} (hN : A * X < N) :
    T g X = ∑ c ∈ Finset.range N, ((c.totient : ℝ) / c) * g (c / X) := by
  unfold T
  rw [tsum_eq_sum (s := Finset.range N)]
  intro c hc
  rw [Finset.mem_range, not_lt] at hc
  have : A < c / X := by
    rw [lt_div_iff₀ hX]; exact lt_of_lt_of_le hN (by exact_mod_cast hc)
  rw [hA _ this, mul_zero]

lemma G_eq_sum (hA : ∀ x, A < x → g x = 0) {Y : ℝ} (hY : 0 < Y) {N : ℕ} (hN : A * Y < N) :
    G g Y = ∑ m ∈ Finset.range N, g (m / Y) := by
  unfold G
  rw [tsum_eq_sum (s := Finset.range N)]
  intro m hm
  rw [Finset.mem_range, not_lt] at hm
  exact hA _ (by rw [lt_div_iff₀ hY]; exact lt_of_lt_of_le hN (by exact_mod_cast hm))

lemma totient_div_eq_sum (n : ℕ) :
    (n.totient : ℝ) / n = ∑ p ∈ n.divisorsAntidiagonal, muR p.1 / p.1 := by
  rw [totient_eq_sum, Finset.sum_div]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [Nat.mem_divisorsAntidiagonal] at hp
  have h1 : (p.1 : ℝ) ≠ 0 := by
    have := Nat.pos_of_ne_zero hp.2; exact_mod_cast (Nat.pos_of_mul_pos_right (hp.1 ▸ this)).ne'
  have h2 : (p.2 : ℝ) ≠ 0 := by
    have := Nat.pos_of_ne_zero hp.2; exact_mod_cast (Nat.pos_of_mul_pos_left (hp.1 ▸ this)).ne'
  rw [← hp.1]; push_cast; field_simp

/-- **P1.** `T_g(X) = ∑_d (μ(d)/d) (G(X/d) − g(0))` (finite form). -/
lemma T_eq_sum_G (hA0 : 0 ≤ A) (hA : ∀ x, A < x → g x = 0) {X : ℝ} (hX : 0 < X) {N : ℕ} (hN : A * X < N) :
    T g X = ∑ d ∈ Finset.range N, muR d / d * (G g (X / d) - g 0) := by
  set F : ℕ × ℕ → ℝ := fun p => muR p.1 / p.1 * g ((p.1 * p.2 : ℕ) / X) with hF
  have hNX : A < N / X := by rw [lt_div_iff₀ hX]; exact hN
  have hR : ∀ d ∈ Finset.range N, muR d / d * (G g (X / d) - g 0) =
      ∑ m ∈ Finset.range N, (if m = 0 then 0 else F (d, m)) := by
    intro d _
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [hF, muR]
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    have hN' : A * (X / d) < N := by
      refine lt_of_le_of_lt ?_ hN
      exact mul_le_mul_of_nonneg_left (div_le_self hX.le (by exact_mod_cast hd)) hA0
    rw [G_eq_sum hA (div_pos hX hd') hN']
    have hN0 : 0 < N := by
      by_contra h; push Not at h; interval_cases N; exact absurd hd (by simp_all)
    rw [Finset.sum_range_eq_add_Ico _ hN0, Finset.sum_range_eq_add_Ico _ hN0]
    simp only [CharP.cast_eq_zero, zero_div, add_sub_cancel_left, ite_true]
    rw [Finset.mul_sum, zero_add]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hm0 : m ≠ 0 := by simp at hm; omega
    simp only [hm0, ite_false, hF]; push_cast
    rw [div_div_eq_mul_div, mul_comm (m:ℝ)]
  rw [Finset.sum_congr rfl hR, ← Finset.sum_product']
  rw [T_eq_sum hA hX hN]
  set F' : ℕ × ℕ → ℝ := fun p => if p.2 = 0 then 0 else F p with hF'
  have hL : ∀ n ∈ Finset.range N, ((n.totient : ℝ) / n) * g (n / X) =
      ∑ p ∈ n.divisorsAntidiagonal, F' p := by
    intro n _
    rw [totient_div_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    rw [Nat.mem_divisorsAntidiagonal] at hp
    have : p.2 ≠ 0 := by rintro h; rw [h, mul_zero] at hp; exact hp.2 hp.1.symm
    simp only [hF', hF, this, ite_false, hp.1]
  rw [Finset.sum_congr rfl hL]
  set s' := (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 * p.2 < N)
  have hmaps : ∀ p ∈ s', p.1 * p.2 ∈ Finset.range N := by
    intro p hp; simp only [s', Finset.mem_filter] at hp; exact Finset.mem_range.mpr hp.2
  have hF0 : ∀ p : ℕ × ℕ, p.1 * p.2 = 0 → F' p = 0 := by
    intro p hp
    rcases Nat.mul_eq_zero.mp hp with h | h
    · simp [hF', hF, h, muR]
    · simp [hF', h]
  have hfib : ∀ n ∈ Finset.range N, ∑ p ∈ n.divisorsAntidiagonal, F' p =
      ∑ p ∈ s'.filter (fun p => p.1 * p.2 = n), F' p := by
    intro n hn
    rw [Finset.mem_range] at hn
    apply Finset.sum_subset
    · intro p hp
      rw [Nat.mem_divisorsAntidiagonal] at hp
      simp only [s', Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨⟨?_, ?_⟩, by omega⟩, hp.1⟩
      · exact lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hp.2) ⟨p.2, hp.1.symm⟩) hn
      · exact lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hp.2) ⟨p.1, by rw [← hp.1]; ring⟩) hn
    · intro p hp hnot
      simp only [Finset.mem_filter] at hp
      rw [Nat.mem_divisorsAntidiagonal] at hnot
      have : n = 0 := by by_contra h; exact hnot ⟨hp.2, h⟩
      exact hF0 p (hp.2.trans this)
  rw [Finset.sum_congr rfl hfib, Finset.sum_fiberwise_of_maps_to hmaps]
  have hcongr : ∀ p ∈ Finset.range N ×ˢ Finset.range N, (if p.2 = 0 then 0 else F p) = F' p :=
    fun p _ => rfl
  rw [Finset.sum_congr rfl hcongr]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro p _ hp
  simp only [Finset.mem_filter, not_and, not_lt] at hp
  have hp' := hp ‹_›
  simp only [hF', hF]
  split_ifs
  · rfl
  have : A < ((p.1 * p.2 : ℕ) : ℝ) / X := by
    refine lt_of_lt_of_le hNX ?_
    rw [div_le_div_iff_of_pos_right hX]; exact_mod_cast hp'
  rw [hA _ this, mul_zero]

section trap

variable {h : ℝ → ℝ}

lemma eq_zero_of_ge (hc : Continuous h) (hA : ∀ x, A < x → h x = 0) {x : ℝ} (hx : A ≤ x) : h x = 0 := by
  rcases hx.lt_or_eq with hx | rfl
  · exact hA x hx
  · have : Tendsto h (𝓝[>] A) (𝓝 (h A)) := hc.continuousAt.continuousWithinAt.tendsto
    have h0 : Tendsto h (𝓝[>] A) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy => (hA y hy).symm)
    exact tendsto_nhds_unique this h0

lemma deriv_eq_zero_of_gt' (hA : ∀ x, A < x → h x = 0) {x : ℝ} (hx : A < x) : deriv h x = 0 := by
  have : h =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using hA y hy
  rw [this.deriv_eq]; simp

/-- **P2 (trapezoid).** `|G(Y) − h(0)/2 − Y ∫₀^A h| ≤ (1/8) (∫₀^A |h''|) / Y`. -/
lemma G_trap (hs : ContDiff ℝ ∞ h) (_hA0 : 0 < A) (hA : ∀ x, A < x → h x = 0) {Y : ℝ} (hY : 0 < Y) :
    |G h Y - h 0 / 2 - Y * ∫ x in (0:ℝ)..A, h x| ≤
      (1 / 8) * (∫ x in (0:ℝ)..A, |deriv (deriv h) x|) / Y := by
  have hs1 := (contDiff_infty_iff_deriv.mp hs)
  have hs2 := (contDiff_infty_iff_deriv.mp hs1.2)
  have hd1 : ∀ x, A < x → deriv h x = 0 := fun x hx => deriv_eq_zero_of_gt' hA hx
  have hd2 : ∀ x, A < x → deriv (deriv h) x = 0 := fun x hx => deriv_eq_zero_of_gt' hd1 hx
  obtain ⟨N, hN⟩ := exists_nat_gt (A * Y)
  set f : ℝ → ℝ := fun t => h ((t - 1) / Y) with hf
  set f' : ℝ → ℝ := fun t => deriv h ((t - 1) / Y) / Y with hf'
  set f'' : ℝ → ℝ := fun t => deriv (deriv h) ((t - 1) / Y) / Y ^ 2 with hf''
  have hdf : ∀ t, HasDerivAt f (f' t) t := by
    intro t
    have h1 : HasDerivAt (fun t => (t - 1) / Y) (1 / Y) t := ((hasDerivAt_id t).sub_const 1).div_const Y
    have := (hs1.1 ((t - 1) / Y)).hasDerivAt.comp t h1
    exact this.congr_deriv (by simp only [hf']; ring)
  have hdf' : ∀ t, HasDerivAt f' (f'' t) t := by
    intro t
    have h1 : HasDerivAt (fun t => (t - 1) / Y) (1 / Y) t := ((hasDerivAt_id t).sub_const 1).div_const Y
    have := ((hs2.1 ((t - 1) / Y)).hasDerivAt.comp t h1).div_const Y
    exact this.congr_deriv (by simp only [hf'']; field_simp)
  have hcf' : Continuous f' := (hs1.2.continuous.comp ((continuous_id.sub continuous_const).div_const Y)).div_const Y
  have hcf'' : Continuous f'' :=
    (hs2.2.continuous.comp ((continuous_id.sub continuous_const).div_const Y)).div_const _
  have hT := trapezoid_sum (f := f) (f' := f') (f'' := f'') (fun t _ => hdf t) (fun t _ => hdf' t)
    hcf'.continuousOn hcf''.continuousOn N
  have hNY : A < N / Y := by rw [lt_div_iff₀ hY]; exact hN
  -- the sum
  have hsum : ∑ m ∈ Finset.range (N + 1), f (m + 1) = G h Y := by
    rw [G_eq_sum hA hY (N := N + 1) (by push_cast; linarith)]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    simp [hf]
  have hf1 : f 1 = h 0 := by simp [hf]
  have hfN : f (N + 1) = 0 := by simp only [hf, add_sub_cancel_right]; exact hA _ hNY
  -- the integrals
  have hcut : ∀ {u : ℝ → ℝ}, Continuous u → (∀ x, A < x → u x = 0) →
      ∫ x in (0:ℝ)..N / Y, u x = ∫ x in (0:ℝ)..A, u x := by
    intro u hu huA
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := A)
      (hu.intervalIntegrable _ _) (hu.intervalIntegrable _ _)]
    have : ∫ x in A..N / Y, u x = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
      · simp
      intro x hx
      rw [uIcc_of_le hNY.le] at hx
      exact eq_zero_of_ge hu huA hx.1
    rw [this, add_zero]
  have hint : ∫ t in (1:ℝ)..N + 1, f t = Y * ∫ x in (0:ℝ)..A, h x := by
    simp only [hf]
    rw [intervalIntegral.integral_comp_sub_right (fun u => h (u / Y)),
      intervalIntegral.integral_comp_div _ hY.ne']
    simp only [sub_self, zero_div, add_sub_cancel_right, smul_eq_mul]
    rw [hcut hs.continuous hA]
  have hint2 : ∫ t in (1:ℝ)..N + 1, |f'' t| = (∫ x in (0:ℝ)..A, |deriv (deriv h) x|) / Y := by
    simp only [hf'', abs_div, abs_of_pos (pow_pos hY 2)]
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_comp_sub_right (fun u => |deriv (deriv h) (u / Y)|),
      intervalIntegral.integral_comp_div (fun u => |deriv (deriv h) u|) hY.ne']
    simp only [sub_self, zero_div, add_sub_cancel_right, smul_eq_mul]
    rw [hcut hs2.2.continuous.abs (fun x hx => by rw [hd2 x hx, abs_zero])]
    field_simp
  rw [hsum, hf1, hfN, hint, hint2] at hT
  have : G h Y - h 0 / 2 - Y * ∫ x in (0:ℝ)..A, h x =
      G h Y - h 0 / 2 - 0 / 2 - Y * ∫ x in (0:ℝ)..A, h x := by ring
  rw [this, mul_div_assoc]; exact hT

end trap

section deriv

variable {h : ℝ → ℝ}

/-- `k(u) = u h'(u)`. -/
def kf (h : ℝ → ℝ) (u : ℝ) : ℝ := u * deriv h u

lemma kf_smooth (hs : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (kf h) :=
  contDiff_id.mul (contDiff_infty_iff_deriv.mp hs).2

lemma kf_zero (hA : ∀ x, A < x → h x = 0) : ∀ x, A < x → kf h x = 0 := by
  intro x hx; simp [kf, deriv_eq_zero_of_gt' hA hx]

/-- `G'(Y) = −(1/Y) G_k(Y)`. -/
lemma hasDerivAt_G (hs : ContDiff ℝ ∞ h) (hA0 : 0 ≤ A) (hA : ∀ x, A < x → h x = 0) {Y : ℝ}
    (hY : 0 < Y) : HasDerivAt (G h) (-(1 / Y) * G (kf h) Y) Y := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * A * Y)
  have hN' : ∀ Y', 0 < Y' → Y' < 2 * Y → A * Y' < N := by
    intro Y' _ h2; nlinarith
  have hev : G h =ᶠ[𝓝 Y] fun Y' => ∑ m ∈ Finset.range N, h (m / Y') := by
    filter_upwards [Ioo_mem_nhds (by linarith : Y / 2 < Y) (by linarith : Y < 2 * Y)] with Y' hY'
    exact G_eq_sum hA (by linarith [hY'.1]) (hN' Y' (by linarith [hY'.1]) hY'.2)
  rw [G_eq_sum (kf_zero hA) hY (hN' Y hY (by linarith)), Finset.mul_sum]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  apply HasDerivAt.fun_sum
  intro m _
  have h1 : HasDerivAt (fun Y' : ℝ => (m:ℝ) / Y') (-(m:ℝ) / Y ^ 2) Y := by
    have := (hasDerivAt_inv hY.ne').const_mul (m:ℝ)
    simpa [div_eq_mul_inv, neg_div] using this
  have hd := ((contDiff_infty_iff_deriv.mp hs).1 ((m:ℝ) / Y)).hasDerivAt.comp Y h1
  refine hd.congr_deriv ?_
  simp only [kf]; field_simp

lemma integral_kf (hs : ContDiff ℝ ∞ h) (hA : ∀ x, A < x → h x = 0) :
    ∫ x in (0:ℝ)..A, kf h x = -∫ x in (0:ℝ)..A, h x := by
  have hs1 := contDiff_infty_iff_deriv.mp hs
  have := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := A)
    (u := fun x => x) (u' := fun _ => 1) (v := h) (v' := deriv h)
    (fun x _ => hasDerivAt_id x) (fun x _ => (hs1.1 x).hasDerivAt)
    (continuous_const.intervalIntegrable _ _) (hs1.2.continuous.intervalIntegrable _ _)
  simp only [one_mul, zero_mul, sub_zero] at this
  rw [eq_zero_of_ge hs.continuous hA le_rfl, mul_zero, zero_sub] at this
  exact this

/-- The trapezoid remainder `R(Y) = G(Y) − h(0)/2 − Y ∫₀^A h`. -/
def R (h : ℝ → ℝ) (A Y : ℝ) : ℝ := G h Y - h 0 / 2 - Y * ∫ x in (0:ℝ)..A, h x

lemma hasDerivAt_R (hs : ContDiff ℝ ∞ h) (hA0 : 0 ≤ A) (hA : ∀ x, A < x → h x = 0) {Y : ℝ}
    (hY : 0 < Y) :
    HasDerivAt (R h A) (-(1 / Y) * G (kf h) Y - ∫ x in (0:ℝ)..A, h x) Y := by
  have := ((hasDerivAt_G hs hA0 hA hY).sub_const (h 0 / 2)).fun_sub
    ((hasDerivAt_id Y).mul_const (∫ x in (0:ℝ)..A, h x))
  convert this using 1
  · funext y; simp [R]
  · simp

/-- **P3.** `|R'(Y)| ≤ K / Y²`. -/
lemma deriv_R_bound (hs : ContDiff ℝ ∞ h) (hA0 : 0 < A) (hA : ∀ x, A < x → h x = 0) {Y : ℝ}
    (hY : 0 < Y) :
    |-(1 / Y) * G (kf h) Y - ∫ x in (0:ℝ)..A, h x| ≤
      (1 / 8) * (∫ x in (0:ℝ)..A, |deriv (deriv (kf h)) x|) / Y ^ 2 := by
  have hT := G_trap (kf_smooth hs) hA0 (kf_zero hA) hY
  rw [integral_kf hs hA] at hT
  have hk0 : kf h 0 = 0 := by simp [kf]
  rw [hk0] at hT
  have heq : -(1 / Y) * G (kf h) Y - ∫ x in (0:ℝ)..A, h x =
      -(G (kf h) Y - 0 / 2 - Y * -∫ x in (0:ℝ)..A, h x) / Y := by
    field_simp; ring
  rw [heq, abs_div, abs_neg, abs_of_pos hY, pow_two, ← div_div]
  exact div_le_div_of_nonneg_right hT hY.le

end deriv

section abel

variable {h : ℝ → ℝ}

/-- `R'` as a function. -/
def R' (h : ℝ → ℝ) (A Y : ℝ) : ℝ := -(1 / Y) * G (kf h) Y - ∫ x in (0:ℝ)..A, h x

lemma continuousOn_G (hs : ContDiff ℝ ∞ h) (hA0 : 0 ≤ A) (hA : ∀ x, A < x → h x = 0) :
    ContinuousOn (G h) (Ioi 0) :=
  fun Y hY => (hasDerivAt_G hs hA0 hA hY).continuousAt.continuousWithinAt

lemma continuousOn_R (hs : ContDiff ℝ ∞ h) (hA0 : 0 ≤ A) (hA : ∀ x, A < x → h x = 0) :
    ContinuousOn (R h A) (Ioi 0) :=
  fun Y hY => (hasDerivAt_R hs hA0 hA hY).continuousAt.continuousWithinAt

lemma continuousOn_R' (hs : ContDiff ℝ ∞ h) (hA0 : 0 ≤ A) (hA : ∀ x, A < x → h x = 0) :
    ContinuousOn (R' h A) (Ioi 0) := by
  have hk := continuousOn_G (kf_smooth hs) hA0 (kf_zero hA)
  unfold R'
  refine ContinuousOn.sub (ContinuousOn.mul ?_ hk) continuousOn_const
  exact (continuousOn_const.div continuousOn_id (fun Y hY => (mem_Ioi.mp hY).ne')).neg

lemma hasDerivAt_F (hs : ContDiff ℝ ∞ h) (hA0 : 0 ≤ A) (hA : ∀ x, A < x → h x = 0) {X t : ℝ}
    (hX : 0 < X) (ht : 0 < t) :
    HasDerivAt (fun t => R h A (X / t) / t)
      ((R' h A (X / t) * (-X / t ^ 2) * t - R h A (X / t) * 1) / t ^ 2) t := by
  have h1 : HasDerivAt (fun t : ℝ => X / t) (-X / t ^ 2) t := by
    have := (hasDerivAt_inv ht.ne').const_mul X
    simpa [div_eq_mul_inv, neg_div] using this
  have h2 := (hasDerivAt_R hs hA0 hA (div_pos hX ht)).comp t h1
  exact h2.div (hasDerivAt_id t) ht.ne'

/-- **P4 (Abel).** Under `|M(t)| ≤ C t^r`, `∑_{d ≤ (A+1)X} μ(d) R(X/d)/d = O(X^{r-1})`. -/
lemma abel_R_bound (hs : ContDiff ℝ ∞ h) (hA0 : 0 < A) (hA : ∀ x, A < x → h x = 0) {C r : ℝ}
    (hr0 : 0 < r) (hM : ∀ t, 1 ≤ t → |Mert t| ≤ C * t ^ r) :
    ∃ K, ∀ X, 1 ≤ X →
      |∑ k ∈ Finset.Icc 0 ⌊(A + 1) * X⌋₊, R h A (X / k) / k * muR k| ≤ K * X ^ (r - 1) := by
  set K1 := (1 / 8) * ∫ x in (0:ℝ)..A, |deriv (deriv h) x|
  set K2 := (1 / 8) * ∫ x in (0:ℝ)..A, |deriv (deriv (kf h)) x|
  have hK1 : 0 ≤ K1 := mul_nonneg (by norm_num)
    (intervalIntegral.integral_nonneg hA0.le (fun _ _ => abs_nonneg _))
  have hK2 : 0 ≤ K2 := mul_nonneg (by norm_num)
    (intervalIntegral.integral_nonneg hA0.le (fun _ _ => abs_nonneg _))
  have hC0 : 0 ≤ C := by
    have := hM 1 le_rfl; rw [Real.one_rpow, mul_one] at this; exact (abs_nonneg _).trans this
  have hRb : ∀ Y, 0 < Y → |R h A Y| ≤ K1 / Y := fun Y hY => G_trap hs hA0 hA hY
  have hR'b : ∀ Y, 0 < Y → |R' h A Y| ≤ K2 / Y ^ 2 := fun Y hY => deriv_R_bound hs hA0 hA hY
  refine ⟨C * K1 * (A + 1) ^ r + C * (K1 + K2) * (A + 1) ^ r / r, fun X hX => ?_⟩
  have hX0 : 0 < X := by linarith
  set B := (A + 1) * X with hBdef
  have hB1 : 1 ≤ B := by rw [hBdef]; nlinarith
  set F : ℝ → ℝ := fun t => R h A (X / t) / t with hF
  set F' : ℝ → ℝ := fun t => (R' h A (X / t) * (-X / t ^ 2) * t - R h A (X / t) * 1) / t ^ 2
    with hF'
  have hFd : ∀ t, 0 < t → HasDerivAt F (F' t) t := fun t ht => hasDerivAt_F hs hA0.le hA hX0 ht
  have hderiv : ∀ t ∈ Icc (1:ℝ) B, deriv F t = F' t := fun t ht => (hFd t (by linarith [ht.1])).deriv
  have hF'c : ContinuousOn F' (Icc 1 B) := by
    have hXt : ContinuousOn (fun t : ℝ => X / t) (Icc 1 B) :=
      continuousOn_const.div continuousOn_id (fun t ht => by linarith [ht.1])
    have hmaps : MapsTo (fun t : ℝ => X / t) (Icc 1 B) (Ioi 0) :=
      fun t ht => div_pos hX0 (by linarith [ht.1])
    have hRc := (continuousOn_R hs hA0.le hA).comp hXt hmaps
    have hR'c := (continuousOn_R' hs hA0.le hA).comp hXt hmaps
    have hpow : ∀ t ∈ Icc (1:ℝ) B, t ^ 2 ≠ 0 := fun t ht =>
      pow_ne_zero 2 (show (0:ℝ) < t by linarith [ht.1]).ne'
    refine ContinuousOn.div ?_ (continuousOn_id.pow 2) hpow
    refine ContinuousOn.sub (ContinuousOn.mul (ContinuousOn.mul hR'c ?_) continuousOn_id)
      (hRc.mul continuousOn_const)
    exact continuousOn_const.div (continuousOn_id.pow 2) hpow
  have hint : IntegrableOn (deriv F) (Icc 1 B) :=
    (hF'c.integrableOn_Icc).congr_fun (fun t ht => (hderiv t ht).symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_integral_mul₀ muR muR_zero B (f := F)
    (fun t ht => (hFd t (by linarith [ht.1])).differentiableAt) hint
  simp only [hF] at habel
  rw [habel]
  -- boundary term
  have hbd : |R h A (X / B) / B * ∑ k ∈ Finset.Icc 0 ⌊B⌋₊, muR k| ≤ C * K1 * (A + 1) ^ r * X ^ (r - 1) := by
    have hMB : |∑ k ∈ Finset.Icc 0 ⌊B⌋₊, muR k| ≤ C * B ^ r := hM B hB1
    have hRB : |R h A (X / B) / B| ≤ K1 / X := by
      rw [abs_div, abs_of_pos (show (0:ℝ) < B by linarith)]
      rw [div_le_div_iff₀ (show (0:ℝ) < B by linarith) hX0]
      have := hRb (X / B) (div_pos hX0 (by linarith))
      rw [le_div_iff₀ (div_pos hX0 (by linarith))] at this
      calc |R h A (X / B)| * X = |R h A (X / B)| * (X / B) * B := by field_simp
        _ ≤ K1 * B := by gcongr
    rw [abs_mul]
    calc |R h A (X / B) / B| * |∑ k ∈ Finset.Icc 0 ⌊B⌋₊, muR k| ≤ K1 / X * (C * B ^ r) := by
          gcongr
      _ = C * K1 * (A + 1) ^ r * X ^ (r - 1) := by
          rw [hBdef, Real.mul_rpow (by linarith) hX0.le, Real.rpow_sub hX0, Real.rpow_one]
          field_simp
  -- integral term
  have hpt : ∀ t ∈ Ioc (1:ℝ) B, ‖deriv F t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, muR k‖ ≤
      C * (K1 + K2) / X * t ^ (r - 1) := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    rw [hderiv t ⟨ht.1.le, ht.2⟩, norm_mul]
    change ‖F' t‖ * ‖Mert t‖ ≤ _
    have hYt : 0 < X / t := div_pos hX0 ht0
    have hFb : ‖F' t‖ ≤ (K1 + K2) / (X * t) := by
      rw [Real.norm_eq_abs, hF']
      simp only
      rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < t ^ 2), div_le_div_iff₀ (by positivity)
        (by positivity)]
      have e1 := hRb _ hYt
      have e2 := hR'b _ hYt
      rw [div_div_eq_mul_div] at e1
      rw [div_pow, div_div_eq_mul_div] at e2
      have e1' : |R h A (X / t)| * X ≤ K1 * t := by rwa [le_div_iff₀ hX0] at e1
      have e2' : |R' h A (X / t)| * X ^ 2 ≤ K2 * t ^ 2 := by rwa [le_div_iff₀ (by positivity)] at e2
      calc |R' h A (X / t) * (-X / t ^ 2) * t - R h A (X / t) * 1| * (X * t)
          ≤ (|R' h A (X / t)| * (X / t ^ 2) * t + |R h A (X / t)|) * (X * t) := by
            gcongr
            calc _ ≤ |R' h A (X / t) * (-X / t ^ 2) * t| + |R h A (X / t) * 1| := abs_sub _ _
              _ = _ := by
                rw [abs_mul, abs_mul, abs_div, abs_neg, abs_of_pos hX0, abs_of_pos ht0,
                  abs_of_pos (by positivity : (0:ℝ) < t ^ 2), mul_one]
        _ = (|R' h A (X / t)| * X ^ 2) + (|R h A (X / t)| * X) * t := by field_simp
        _ ≤ K2 * t ^ 2 + K1 * t * t := by gcongr
        _ = (K1 + K2) * t ^ 2 := by ring
    have hMt : ‖Mert t‖ ≤ C * t ^ r := by rw [Real.norm_eq_abs]; exact hM t ht.1.le
    calc ‖F' t‖ * ‖Mert t‖ ≤ (K1 + K2) / (X * t) * (C * t ^ r) := by
          gcongr
      _ = C * (K1 + K2) / X * t ^ (r - 1) := by
          rw [Real.rpow_sub ht0, Real.rpow_one]; field_simp
  have hgi : IntegrableOn (fun t : ℝ => C * (K1 + K2) / X * t ^ (r - 1)) (Ioc 1 B) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
    exact continuousOn_const.mul (continuousOn_id.rpow_const (fun t ht => Or.inl (by
      have := ht.1; simp only [id] at *; linarith)))
  have hI := norm_integral_le_of_norm_le hgi (ae_restrict_of_forall_mem measurableSet_Ioc hpt)
  rw [Real.norm_eq_abs] at hI
  have hIval : ∫ t in Ioc (1:ℝ) B, C * (K1 + K2) / X * t ^ (r - 1) ≤
      C * (K1 + K2) * (A + 1) ^ r / r * X ^ (r - 1) := by
    rw [← intervalIntegral.integral_of_le hB1, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith))]
    simp only [sub_add_cancel, Real.one_rpow]
    have hCK : 0 ≤ C * (K1 + K2) / X := by positivity
    calc C * (K1 + K2) / X * ((B ^ r - 1) / r) ≤ C * (K1 + K2) / X * (B ^ r / r) := by
          gcongr; linarith
      _ = _ := by
          rw [hBdef, Real.mul_rpow (by linarith) hX0.le, Real.rpow_sub hX0, Real.rpow_one]
          field_simp
  calc |R h A (X / B) / B * ∑ k ∈ Finset.Icc 0 ⌊B⌋₊, muR k -
        ∫ t in Ioc 1 B, deriv F t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, muR k|
      ≤ |R h A (X / B) / B * ∑ k ∈ Finset.Icc 0 ⌊B⌋₊, muR k| +
        |∫ t in Ioc 1 B, deriv F t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, muR k| := abs_sub _ _
    _ ≤ C * K1 * (A + 1) ^ r * X ^ (r - 1) + C * (K1 + K2) * (A + 1) ^ r / r * X ^ (r - 1) :=
        add_le_add hbd (hI.trans hIval)
    _ = _ := by ring

end abel

section tail

lemma measurable_Mert : Measurable Mert := by
  have : Mert = (fun n : ℕ => ∑ k ∈ Finset.Icc 0 n, muR k) ∘ (fun t : ℝ => ⌊t⌋₊) := rfl
  rw [this]
  exact measurable_from_nat.comp Nat.measurable_floor

/-- The value `∑ μ(k) k^{-s} = s ∫₁^∞ M(t) t^{-s-1} dt` (as an integral; no Euler product used). -/
def Ldir (s : ℝ) : ℝ := ∫ t in Ioi (1:ℝ), s * t ^ (-s - 1) * Mert t

/-- **P5.** Under `|M(t)| ≤ C t^r` and `r < s`, `∑_{k ≤ x} μ(k) k^{-s} = L_s + O(x^{r-s})`. -/
lemma dirichlet_tail {C r s : ℝ} (hrs : r < s) (hs0 : 0 < s)
    (hM : ∀ t, 1 ≤ t → |Mert t| ≤ C * t ^ r) :
    ∃ K : ℝ, ∀ x, 1 ≤ x →
      |∑ k ∈ Finset.Icc 0 ⌊x⌋₊, (k : ℝ) ^ (-s) * muR k - Ldir s| ≤ K * x ^ (r - s) := by
  have hC0 : 0 ≤ C := by
    have := hM 1 le_rfl; rw [Real.one_rpow, mul_one] at this; exact (abs_nonneg _).trans this
  set φ : ℝ → ℝ := fun t => -s * t ^ (-s - 1) * Mert t with hφ
  have hexp : r + (-s - 1) < -1 := by linarith
  have hbd : ∀ t ∈ Ioi (1:ℝ), ‖φ t‖ ≤ s * C * t ^ (r + (-s - 1)) := by
    intro t ht
    have ht0 : 0 < t := by linarith [mem_Ioi.mp ht]
    rw [hφ, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos hs0,
      abs_of_pos (Real.rpow_pos_of_pos ht0 _), Real.rpow_add ht0]
    have := hM t (le_of_lt ht)
    calc s * t ^ (-s - 1) * |Mert t| ≤ s * t ^ (-s - 1) * (C * t ^ r) := by gcongr
      _ = _ := by ring
  have hφm : AEStronglyMeasurable φ (volume.restrict (Ioi (1:ℝ))) := by
    refine (Measurable.aestronglyMeasurable ?_)
    exact (measurable_const.mul (measurable_id.pow_const _)).mul measurable_Mert
  have hint : ∀ c, 1 ≤ c → IntegrableOn φ (Ioi c) := by
    intro c hc
    refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt hexp (by linarith)).const_mul (s * C))
      (hφm.mono_set (Ioi_subset_Ioi hc)) ?_
    exact ae_restrict_of_forall_mem measurableSet_Ioi
      (fun t ht => hbd t (lt_of_le_of_lt hc ht))
  have hL : Ldir s = -∫ t in Ioi (1:ℝ), φ t := by
    rw [← integral_neg]; unfold Ldir; congr 1; funext t; simp only [hφ]; ring
  rw [hL]
  refine ⟨C + s * C / (s - r), fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hfd : ∀ t ∈ Icc (1:ℝ) x, HasDerivAt (fun t : ℝ => t ^ (-s)) (-s * t ^ (-s - 1)) t :=
    fun t ht => Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1]))
  have hderiv : ∀ t ∈ Icc (1:ℝ) x, deriv (fun t : ℝ => t ^ (-s)) t = -s * t ^ (-s - 1) :=
    fun t ht => (hfd t ht).deriv
  have hdc : ContinuousOn (fun t : ℝ => -s * t ^ (-s - 1)) (Icc 1 x) :=
    continuousOn_const.mul (continuousOn_id.rpow_const (fun t ht => Or.inl (by
      have := ht.1; simp only [id] at *; linarith)))
  have habel := sum_mul_eq_sub_integral_mul₀ muR muR_zero x (f := fun t : ℝ => t ^ (-s))
    (fun t ht => (hfd t ht).differentiableAt)
    ((hdc.integrableOn_Icc).congr_fun (fun t ht => (hderiv t ht).symm) measurableSet_Icc)
  rw [habel]
  have hsplit : ∫ t in Ioi (1:ℝ), φ t = (∫ t in Ioc (1:ℝ) x, φ t) + ∫ t in Ioi x, φ t := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((hint 1 le_rfl).mono_set Ioc_subset_Ioi_self) (hint x hx), Ioc_union_Ioi_eq_Ioi hx]
  have hcongr : ∫ t in Ioc (1:ℝ) x, deriv (fun t : ℝ => t ^ (-s)) t *
      ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, muR k = ∫ t in Ioc (1:ℝ) x, φ t := by
    refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
    rw [hderiv t ⟨ht.1.le, ht.2⟩]; rfl
  rw [hcongr, hsplit]
  have heq : (x ^ (-s) * ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, muR k - (∫ t in Ioc (1:ℝ) x, φ t)) -
      -((∫ t in Ioc (1:ℝ) x, φ t) + ∫ t in Ioi x, φ t) =
      x ^ (-s) * Mert x + ∫ t in Ioi x, φ t := by unfold Mert; ring
  rw [heq]
  have h1 : |x ^ (-s) * Mert x| ≤ C * x ^ (r - s) := by
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
    calc x ^ (-s) * |Mert x| ≤ x ^ (-s) * (C * x ^ r) := by gcongr; exact hM x hx
      _ = C * x ^ (r - s) := by rw [sub_eq_add_neg, Real.rpow_add hx0]; ring
  have h2 : |∫ t in Ioi x, φ t| ≤ s * C / (s - r) * x ^ (r - s) := by
    have hI := norm_integral_le_of_norm_le
      ((integrableOn_Ioi_rpow_of_lt hexp hx0).const_mul (s * C))
      (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => hbd t (lt_of_le_of_lt hx ht)))
    rw [Real.norm_eq_abs] at hI
    refine hI.trans (le_of_eq ?_)
    rw [integral_const_mul, integral_Ioi_rpow_of_lt hexp hx0]
    have : r + (-s - 1) + 1 = r - s := by ring
    rw [this]
    have hsr : r - s ≠ 0 := by linarith
    field_simp
    ring
  calc |x ^ (-s) * Mert x + ∫ t in Ioi x, φ t| ≤ |x ^ (-s) * Mert x| + |∫ t in Ioi x, φ t| :=
        abs_add_le _ _
    _ ≤ C * x ^ (r - s) + s * C / (s - r) * x ^ (r - s) := add_le_add h1 h2
    _ = _ := by ring

end tail

section assemble

/-- **P6.** Under `|M(t)| ≤ C t^r` with `0 < r < 1`:
`T_g(X) = I L₂ X − (g(0)/2) L₁ + O(X^{r−1})`, `I = ∫₀^A g`. -/
lemma T_bound {g : ℝ → ℝ} (hs : ContDiff ℝ ∞ g) (hA0 : 0 < A) (hA : ∀ x, A < x → g x = 0)
    {C r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hM : ∀ t, 1 ≤ t → |Mert t| ≤ C * t ^ r) :
    ∃ K, ∀ X, 1 ≤ X →
      |T g X - (∫ x in (0:ℝ)..A, g x) * Ldir 2 * X - (-(g 0 / 2) * Ldir 1)| ≤ K * X ^ (r - 1) := by
  obtain ⟨K4, hK4⟩ := abel_R_bound hs hA0 hA hr0 hM
  obtain ⟨K1, hK1⟩ := dirichlet_tail (s := 1) hr1 one_pos hM
  obtain ⟨K2, hK2⟩ := dirichlet_tail (s := 2) (by linarith) two_pos hM
  set I := ∫ x in (0:ℝ)..A, g x
  refine ⟨K4 + |g 0| / 2 * K1 * (A + 1) ^ (r - 1) + |I| * K2 * (A + 1) ^ (r - 2), fun X hX => ?_⟩
  have hX0 : 0 < X := by linarith
  set B := (A + 1) * X with hBdef
  have hB1 : 1 ≤ B := by rw [hBdef]; nlinarith
  have hrange : Finset.range (⌊B⌋₊ + 1) = Finset.Icc 0 ⌊B⌋₊ := by
    ext k; simp [Nat.lt_succ_iff]
  have hN : A * X < ((⌊B⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast
    have := Nat.lt_floor_add_one B
    rw [hBdef] at this ⊢; nlinarith
  rw [T_eq_sum_G hA0.le hA hX0 hN, hrange]
  set S1 := ∑ k ∈ Finset.Icc 0 ⌊B⌋₊, (k : ℝ) ^ (-(1:ℝ)) * muR k
  set S2 := ∑ k ∈ Finset.Icc 0 ⌊B⌋₊, (k : ℝ) ^ (-(2:ℝ)) * muR k
  set P := ∑ k ∈ Finset.Icc 0 ⌊B⌋₊, R g A (X / k) / k * muR k
  have hsplit : ∑ d ∈ Finset.Icc 0 ⌊B⌋₊, muR d / d * (G g (X / d) - g 0) =
      P - g 0 / 2 * S1 + X * I * S2 := by
    simp only [P, S1, S2, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Real.rpow_neg (Nat.cast_nonneg k), Real.rpow_neg (Nat.cast_nonneg k), Real.rpow_one,
      Real.rpow_two]
    simp only [R]
    ring
  rw [hsplit]
  have e1 := hK1 B hB1
  have e2 := hK2 B hB1
  have e4 := hK4 X hX
  have hpow1 : B ^ (r - 1) = (A + 1) ^ (r - 1) * X ^ (r - 1) := by
    rw [hBdef, Real.mul_rpow (by linarith) hX0.le]
  have hpow2 : X * B ^ (r - 2) = (A + 1) ^ (r - 2) * X ^ (r - 1) := by
    rw [hBdef, Real.mul_rpow (by linarith) hX0.le]
    have : X ^ (r - 1) = X * X ^ (r - 2) := by
      rw [show r - 1 = 1 + (r - 2) by ring, Real.rpow_add hX0, Real.rpow_one]
    rw [this]; ring
  have heq : P - g 0 / 2 * S1 + X * I * S2 - I * Ldir 2 * X - -(g 0 / 2) * Ldir 1 =
      P - g 0 / 2 * (S1 - Ldir 1) + X * I * (S2 - Ldir 2) := by ring
  rw [heq]
  have t2 : |g 0 / 2 * (S1 - Ldir 1)| ≤ |g 0| / 2 * K1 * (A + 1) ^ (r - 1) * X ^ (r - 1) := by
    rw [abs_mul, abs_div, abs_two]
    calc |g 0| / 2 * |S1 - Ldir 1| ≤ |g 0| / 2 * (K1 * B ^ (r - 1)) := by gcongr
      _ = _ := by rw [hpow1]; ring
  have t3 : |X * I * (S2 - Ldir 2)| ≤ |I| * K2 * (A + 1) ^ (r - 2) * X ^ (r - 1) := by
    rw [abs_mul, abs_mul, abs_of_pos hX0]
    calc X * |I| * |S2 - Ldir 2| ≤ X * |I| * (K2 * B ^ (r - 2)) := by gcongr
      _ = |I| * K2 * (X * B ^ (r - 2)) := by ring
      _ = _ := by rw [hpow2]; ring
  calc |P - g 0 / 2 * (S1 - Ldir 1) + X * I * (S2 - Ldir 2)|
      ≤ |P - g 0 / 2 * (S1 - Ldir 1)| + |X * I * (S2 - Ldir 2)| := abs_add_le _ _
    _ ≤ |P| + |g 0 / 2 * (S1 - Ldir 1)| + |X * I * (S2 - Ldir 2)| := by
        gcongr; exact abs_sub _ _
    _ ≤ K4 * X ^ (r - 1) + |g 0| / 2 * K1 * (A + 1) ^ (r - 1) * X ^ (r - 1) +
        |I| * K2 * (A + 1) ^ (r - 2) * X ^ (r - 1) := by gcongr
    _ = _ := by ring

end assemble

section bridge

variable {b : ℝ}

lemma exists_bound_of_compact {g : ℝ → ℝ} (hc : HasCompactSupport g) :
    ∃ A : ℝ, 0 < A ∧ ∀ x, A < x → g x = 0 := by
  obtain ⟨A0, hA0⟩ := hc.isCompact.bddAbove
  refine ⟨max A0 1, by positivity, fun x hx => ?_⟩
  apply image_eq_zero_of_notMem_tsupport
  intro hx'
  have := hA0 hx'
  linarith [le_max_left A0 1]

/-- The `φ(c)/c` rate at `b`: for every smooth compactly supported `g` there are constants with
`∑ (φ(c)/c) g(c/X) = c₁ X + c₀ + O(X^{b−1+ε})` for every `ε > 0`. -/
def PhiRate (b : ℝ) : Prop := ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
  ∃ c₁ c₀ : ℝ, ∀ ε > 0, (fun X => T g X - c₁ * X - c₀) =O[atTop] fun X : ℝ => X ^ (b - 1 + ε)

/-- **H4 (forward).** No zero of ζ right of `b < 1` gives the `φ(c)/c` rate at `b`. -/
theorem phiRate_of_zeroFreeRight (h : ZeroFreeRight b) (hb1 : b < 1) : PhiRate b := by
  have h' : LeanClassics.SBMGen.ZeroFreeRight b := h
  have hb : 1 / 2 ≤ b := LeanClassics.Abscissa.half_le_of_zeroFreeRight h'
  have hM := (LeanClassics.Unify.zeroFreeRight_iff_mertens_bound b).mp h'
  intro g hs hc
  obtain ⟨A, hA0, hA⟩ := exists_bound_of_compact hc
  refine ⟨(∫ x in (0:ℝ)..A, g x) * Ldir 2, -(g 0 / 2) * Ldir 1, fun ε hε => ?_⟩
  set r0 := b + (1 - b) / 2 with hr0def
  set r := min (b + ε) r0 with hr
  have hr0 : 0 < r := lt_min (by linarith) (by linarith)
  have hr1 : r < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hMr : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℂ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ r := by
    rcases le_total (b + ε) r0 with hle | hle
    · rw [hr, min_eq_left hle]; exact hM ε hε
    · rw [hr, min_eq_right hle]; exact hM ((1 - b) / 2) (by linarith)
  obtain ⟨C, hC⟩ := mert_bound_of_isBigO hr0.le hMr
  obtain ⟨K, hK⟩ := T_bound hs hA0 hA hr0 hr1 hC
  refine Asymptotics.IsBigO.of_bound |K| ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with X hX
  have hX0 : 0 < X := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hX0 _)]
  have hle : X ^ (r - 1) ≤ X ^ (b - 1 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hX (by linarith [min_le_left (b + ε) r0])
  calc |T g X - (∫ x in (0:ℝ)..A, g x) * Ldir 2 * X - -(g 0 / 2) * Ldir 1| ≤ K * X ^ (r - 1) :=
        hK X hX
    _ ≤ |K| * X ^ (r - 1) := by gcongr; exact le_abs_self K
    _ ≤ |K| * X ^ (b - 1 + ε) := by gcongr

end bridge

end LeanClassics.HorocycleRate
