/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/VonKoch.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
von Koch (1901): under the Riemann hypothesis, ψ(x) = x + O(x^{1/2+ε}) for every ε > 0. With
`LeanClassics.Psi.riemannHypothesis_of_psi_bound` this makes the ψ criterion an equivalence.

Proof. For X = log x and η = x^{-1/2} take k(u) = e^{u/2} s(2u)(1 − s((u − a)/η)), s =
`Real.smoothTransition`, a = X (upper) or a = X − η (lower). Then ∑ Λ(n) n^{-1/2} k(log n) brackets ψ(x),
and zeta23's Weil explicit formula (`EF_lit_zeta`, C² compactly supported test functions) gives
  ∑ Λ(n) n^{-1/2} k(log n) = h(i/2) + h(−i/2) + (1/2π)∫ h(r)(Re ψ(1/4 + ir/2) − log π) dr − ∑_ρ m_ρ h(γ_ρ),
h = ∫ k(u)e^{izu}du. Here h(−i/2) = ∫ k(u)e^{u/2}du = x + O(xη), h(i/2) = O(log x). Under RH every γ_ρ is
real, and |h(γ)| ≤ min(‖k′‖₁/|γ|, ‖k″‖₁/γ²) ≤ ‖k′‖₁^{1−θ}‖k″‖₁^θ/|γ|^{1+θ} with ‖k′‖₁ ≪ x^{1/2} log x and
‖k″‖₁ ≪ x^{1/2}(log x + 1/η), so the zero sum is O(x^{1/2+θ/2} log x) because ∑ m_ρ/|γ|^{1+θ} < ∞
(`summable_mult_div_im_rpow`). The Γ-integral is bounded the same way using |ψ(1/4 + ir/2)| ≪ log(2 + |r|).
-/
import LeanClassics.ZeroExponent
import LeanClassics.PsiCriterion
import LeanClassics.RealZeros
import LeanClassics.Hadamard

open Complex Filter Topology MeasureTheory Set

noncomputable section

namespace LeanClassics.VonKoch

/-! ### The ramp `s = Real.smoothTransition` and its derivatives -/

local notation "sT" => Real.smoothTransition

lemma sT_contDiff : ContDiff ℝ (2 + 1) sT := by
  have := Real.smoothTransition.contDiff (n := 3); exact_mod_cast this

lemma s1_contDiff : ContDiff ℝ (1 + 1) (deriv sT) := sT_contDiff.deriv'

lemma s2_contDiff : ContDiff ℝ 1 (deriv (deriv sT)) := s1_contDiff.deriv'

lemma sT_eventually_const {u : ℝ} (hu : u ∉ Icc (0 : ℝ) 1) :
    ∃ c : ℝ, sT =ᶠ[𝓝 u] fun _ => c := by
  rcases not_and_or.mp hu with h | h
  · refine ⟨0, ?_⟩
    filter_upwards [Iio_mem_nhds (lt_of_not_ge h)] with v hv
    exact Real.smoothTransition.zero_of_nonpos hv.le
  · refine ⟨1, ?_⟩
    filter_upwards [Ioi_mem_nhds (lt_of_not_ge h)] with v hv
    exact Real.smoothTransition.one_of_one_le hv.le

lemma s1_eq_zero {u : ℝ} (hu : u ∉ Icc (0 : ℝ) 1) : deriv sT u = 0 := by
  obtain ⟨c, hc⟩ := sT_eventually_const hu
  rw [hc.deriv_eq, deriv_const]

lemma s2_eq_zero {u : ℝ} (hu : u ∉ Icc (0 : ℝ) 1) : deriv (deriv sT) u = 0 := by
  have hopen : IsOpen (Icc (0 : ℝ) 1)ᶜ := isClosed_Icc.isOpen_compl
  have : deriv sT =ᶠ[𝓝 u] fun _ => 0 := by
    filter_upwards [hopen.mem_nhds hu] with v hv using s1_eq_zero hv
  rw [this.deriv_eq, deriv_const]

/-- One constant bounding s′ and s″ everywhere. -/
lemma exists_ramp_bound : ∃ c : ℝ, 1 ≤ c ∧ ∀ u, |deriv sT u| ≤ c ∧ |deriv (deriv sT) u| ≤ c := by
  obtain ⟨c₁, hc₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    s1_contDiff.continuous.continuousOn
  obtain ⟨c₂, hc₂⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    s2_contDiff.continuous.continuousOn
  refine ⟨max 1 (max c₁ c₂), le_max_left _ _, fun u => ?_⟩
  by_cases hu : u ∈ Icc (0 : ℝ) 1
  · have h1 := hc₁ u hu; have h2 := hc₂ u hu
    rw [Real.norm_eq_abs] at h1 h2
    exact ⟨h1.trans ((le_max_left _ _).trans (le_max_right _ _)),
      h2.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  · rw [s1_eq_zero hu, s2_eq_zero hu, abs_zero]
    exact ⟨by positivity, by positivity⟩

lemma sT_differentiable : Differentiable ℝ sT := sT_contDiff.differentiable (by norm_num)
lemma s1_differentiable : Differentiable ℝ (deriv sT) := s1_contDiff.differentiable (by norm_num)

lemma s1_zero_of_neg {u : ℝ} (hu : u < 0) : deriv sT u = 0 :=
  s1_eq_zero fun h => absurd h.1 (not_le.mpr hu)
lemma s2_zero_of_neg {u : ℝ} (hu : u < 0) : deriv (deriv sT) u = 0 :=
  s2_eq_zero fun h => absurd h.1 (not_le.mpr hu)
lemma s1_zero_of_gt {u : ℝ} (hu : 1 < u) : deriv sT u = 0 :=
  s1_eq_zero fun h => absurd h.2 (not_le.mpr hu)
lemma s2_zero_of_gt {u : ℝ} (hu : 1 < u) : deriv (deriv sT) u = 0 :=
  s2_eq_zero fun h => absurd h.2 (not_le.mpr hu)

/-! ### The test function F(u) = e^{u/2} s(2u) (1 − s((u − a)/η)) and its derivatives -/

variable (a η : ℝ)

def E (u : ℝ) : ℝ := Real.exp (u / 2)
def P (u : ℝ) : ℝ := sT (2 * u)
def P1 (u : ℝ) : ℝ := 2 * deriv sT (2 * u)
def P2 (u : ℝ) : ℝ := 4 * deriv (deriv sT) (2 * u)
def Q (u : ℝ) : ℝ := 1 - sT ((u - a) / η)
def Q1 (u : ℝ) : ℝ := -(deriv sT ((u - a) / η) / η)
def Q2 (u : ℝ) : ℝ := -(deriv (deriv sT) ((u - a) / η) / η ^ 2)

def F (u : ℝ) : ℝ := E u * P u * Q a η u
def F1 (u : ℝ) : ℝ := E u / 2 * P u * Q a η u + E u * P1 u * Q a η u + E u * P u * Q1 a η u
def F2 (u : ℝ) : ℝ :=
  E u / 4 * P u * Q a η u + 2 * (E u / 2) * P1 u * Q a η u + 2 * (E u / 2) * P u * Q1 a η u
    + E u * P2 u * Q a η u + 2 * E u * P1 u * Q1 a η u + E u * P u * Q2 a η u

lemma hasDerivAt_lin (u c : ℝ) : HasDerivAt (fun v : ℝ => (v - c) / η) (1 / η) u := by
  have := ((hasDerivAt_id u).sub_const c).div_const η
  simpa using this

lemma hasDerivAt_E (u : ℝ) : HasDerivAt E (E u / 2) u := by
  have h : HasDerivAt (fun v : ℝ => v / 2) (1 / 2) u := by
    simpa using (hasDerivAt_id u).div_const (2 : ℝ)
  have := h.exp
  show HasDerivAt (fun v => Real.exp (v / 2)) _ u
  exact this.congr_deriv (by simp [E]; ring)

lemma hasDerivAt_E2 (u : ℝ) : HasDerivAt (fun u => E u / 2) (E u / 4) u :=
  ((hasDerivAt_E u).div_const 2).congr_deriv (by ring)

lemma hasDerivAt_P (u : ℝ) : HasDerivAt P (P1 u) u := by
  have h2 : HasDerivAt (fun v : ℝ => 2 * v) 2 u := by simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
  have h := (sT_differentiable (2 * u)).hasDerivAt.comp u h2
  show HasDerivAt (fun v => sT (2 * v)) _ u
  exact h.congr_deriv (by simp [P1]; ring)

lemma hasDerivAt_P1 (u : ℝ) : HasDerivAt P1 (P2 u) u := by
  have h2 : HasDerivAt (fun v : ℝ => 2 * v) 2 u := by simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
  have h := ((s1_differentiable (2 * u)).hasDerivAt.comp u h2).const_mul 2
  show HasDerivAt (fun v => 2 * deriv sT (2 * v)) _ u
  exact h.congr_deriv (by simp [P2]; ring)

lemma hasDerivAt_Q (u : ℝ) : HasDerivAt (Q a η) (Q1 a η u) u := by
  have h := ((sT_differentiable ((u - a) / η)).hasDerivAt.comp u (hasDerivAt_lin η u a)).const_sub 1
  show HasDerivAt (fun v => 1 - sT ((v - a) / η)) _ u
  exact h.congr_deriv (by simp [Q1]; ring)

lemma hasDerivAt_Q1 (u : ℝ) : HasDerivAt (Q1 a η) (Q2 a η u) u := by
  have h := (((s1_differentiable ((u - a) / η)).hasDerivAt.comp u (hasDerivAt_lin η u a)).div_const
    η).neg
  show HasDerivAt (fun v => -(deriv sT ((v - a) / η) / η)) _ u
  exact h.congr_deriv (by simp [Q2]; ring)

lemma hasDerivAt_F (u : ℝ) : HasDerivAt (F a η) (F1 a η u) u := by
  have := ((hasDerivAt_E u).mul (hasDerivAt_P u)).mul (hasDerivAt_Q a η u)
  exact this.congr_deriv (by unfold F1; simp only [Pi.mul_apply]; ring)

lemma hasDerivAt_F1 (u : ℝ) : HasDerivAt (F1 a η) (F2 a η u) u := by
  have h1 := ((hasDerivAt_E2 u).mul (hasDerivAt_P u)).mul (hasDerivAt_Q a η u)
  have h2 := ((hasDerivAt_E u).mul (hasDerivAt_P1 u)).mul (hasDerivAt_Q a η u)
  have h3 := ((hasDerivAt_E u).mul (hasDerivAt_P u)).mul (hasDerivAt_Q1 a η u)
  have := (h1.add h2).add h3
  exact this.congr_deriv (by unfold F2; simp only [Pi.mul_apply]; ring)

lemma deriv_F : deriv (F a η) = F1 a η := funext fun u => (hasDerivAt_F a η u).deriv
lemma deriv_deriv_F : deriv (deriv (F a η)) = F2 a η := by
  rw [deriv_F]; exact funext fun u => (hasDerivAt_F1 a η u).deriv

lemma contDiff_F : ContDiff ℝ 2 (F a η) := by
  have hE : ContDiff ℝ 2 E := Real.contDiff_exp.comp (contDiff_id.div_const 2)
  have hP : ContDiff ℝ 2 P := (sT_contDiff.of_le (by norm_num)).comp (contDiff_const.mul contDiff_id)
  have hQ : ContDiff ℝ 2 (Q a η) :=
    contDiff_const.sub ((sT_contDiff.of_le (by norm_num)).comp
      ((contDiff_id.sub contDiff_const).div_const η))
  exact (hE.mul hP).mul hQ

/-! ### Pointwise bounds -/

lemma abs_mul3_le {x y z X Y Z : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) (hz : |z| ≤ Z) :
    |x * y * z| ≤ X * Y * Z := by
  rw [abs_mul, abs_mul]
  have hX : 0 ≤ X := (abs_nonneg _).trans hx
  have hY : 0 ≤ Y := (abs_nonneg _).trans hy
  exact mul_le_mul (mul_le_mul hx hy (abs_nonneg _) hX) hz (abs_nonneg _) (mul_nonneg hX hY)

lemma E_pos (u : ℝ) : 0 < E u := Real.exp_pos _

lemma abs_P_le (u : ℝ) : |P u| ≤ 1 := by
  unfold P
  rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
lemma abs_Q_le (u : ℝ) : |Q a η u| ≤ 1 := by
  unfold Q
  rw [abs_le]
  constructor <;> linarith [Real.smoothTransition.nonneg ((u - a) / η),
    Real.smoothTransition.le_one ((u - a) / η)]

lemma P_eq_zero {u : ℝ} (hu : u ≤ 0) : P u = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
lemma P1_eq_zero {u : ℝ} (hu : u < 0) : P1 u = 0 := by
  unfold P1; rw [s1_zero_of_neg (by linarith), mul_zero]
lemma P2_eq_zero {u : ℝ} (hu : u < 0) : P2 u = 0 := by
  unfold P2; rw [s2_zero_of_neg (by linarith), mul_zero]
lemma P_eq_one {u : ℝ} (hu : 1 / 2 ≤ u) : P u = 1 := Real.smoothTransition.one_of_one_le (by linarith)

variable {a η}

lemma Q_eq_zero (hη : 0 < η) {u : ℝ} (hu : a + η ≤ u) : Q a η u = 0 := by
  unfold Q
  rw [Real.smoothTransition.one_of_one_le, sub_self]
  rw [le_div_iff₀ hη]; linarith
lemma Q_eq_one (hη : 0 < η) {u : ℝ} (hu : u ≤ a) : Q a η u = 1 := by
  unfold Q
  rw [Real.smoothTransition.zero_of_nonpos, sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
lemma Q1_eq_zero (hη : 0 < η) {u : ℝ} (hu : u ∉ Icc a (a + η)) : Q1 a η u = 0 := by
  unfold Q1
  rw [s1_eq_zero, zero_div, neg_zero]
  intro h; apply hu
  rw [mem_Icc, le_div_iff₀ hη, div_le_iff₀ hη] at h
  constructor <;> linarith [h.1, h.2]
lemma Q2_eq_zero (hη : 0 < η) {u : ℝ} (hu : u ∉ Icc a (a + η)) : Q2 a η u = 0 := by
  unfold Q2
  rw [s2_eq_zero, zero_div, neg_zero]
  intro h; apply hu
  rw [mem_Icc, le_div_iff₀ hη, div_le_iff₀ hη] at h
  constructor <;> linarith [h.1, h.2]

lemma abs_Q1_le (hη : 0 < η) {c : ℝ} (hc : ∀ u, |deriv sT u| ≤ c ∧ |deriv (deriv sT) u| ≤ c)
    (u : ℝ) : |Q1 a η u| ≤ c / η := by
  unfold Q1; rw [abs_neg, abs_div, abs_of_pos hη]; gcongr; exact (hc _).1
lemma abs_Q2_le (hη : 0 < η) {c : ℝ} (hc : ∀ u, |deriv sT u| ≤ c ∧ |deriv (deriv sT) u| ≤ c)
    (u : ℝ) : |Q2 a η u| ≤ c / η ^ 2 := by
  unfold Q2; rw [abs_neg, abs_div, abs_of_pos (pow_pos hη 2)]
  exact div_le_div_of_nonneg_right (hc _).2 (pow_pos hη 2).le
lemma abs_P1_le {c : ℝ} (hc : ∀ u, |deriv sT u| ≤ c ∧ |deriv (deriv sT) u| ≤ c) (u : ℝ) :
    |P1 u| ≤ 2 * c := by
  unfold P1; rw [abs_mul, abs_two]; gcongr; exact (hc _).1
lemma abs_P2_le {c : ℝ} (hc : ∀ u, |deriv sT u| ≤ c ∧ |deriv (deriv sT) u| ≤ c) (u : ℝ) :
    |P2 u| ≤ 4 * c := by
  unfold P2; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; gcongr; exact (hc _).2

section bounds

variable (hη : 0 < η) (hη1 : η ≤ 1) {c : ℝ} (hc1 : 1 ≤ c)
  (hc : ∀ u, |deriv sT u| ≤ c ∧ |deriv (deriv sT) u| ≤ c)
include hη

/-- M = e^{(a+η)/2}. -/
def M (a η : ℝ) : ℝ := Real.exp ((a + η) / 2)

omit hη in
lemma abs_E_le {u : ℝ} (hu : u ≤ a + η) : |E u| ≤ M a η := by
  rw [abs_of_pos (E_pos u)]; unfold E M; gcongr

lemma F_eq_zero_of_not_mem {u : ℝ} (hu : u ∉ Icc 0 (a + η)) :
    F a η u = 0 ∧ F1 a η u = 0 ∧ F2 a η u = 0 := by
  rcases not_and_or.mp hu with h | h
  · have h' : u < 0 := lt_of_not_ge h
    simp [F, F1, F2, P_eq_zero h'.le, P1_eq_zero h', P2_eq_zero h']
  · have h' : a + η < u := lt_of_not_ge h
    have hJ : u ∉ Icc a (a + η) := fun hJ => absurd hJ.2 (not_le.mpr h')
    simp [F, F1, F2, Q_eq_zero hη h'.le, Q1_eq_zero hη hJ, Q2_eq_zero hη hJ]

lemma abs_F_le (u : ℝ) : |F a η u| ≤ (Icc 0 (a + η)).indicator (fun _ => M a η) u := by
  by_cases hu : u ∈ Icc 0 (a + η)
  · rw [indicator_of_mem hu]
    have := abs_mul3_le (abs_E_le hu.2) (abs_P_le u) (abs_Q_le a η u)
    simpa [F] using this
  · rw [indicator_of_notMem hu, (F_eq_zero_of_not_mem hη hu).1, abs_zero]

include hc1 hc in
lemma abs_F1_le (u : ℝ) : |F1 a η u| ≤ (Icc 0 (a + η)).indicator (fun _ => 3 * c * M a η) u
    + (Icc a (a + η)).indicator (fun _ => c * M a η / η) u := by
  by_cases hu : u ∈ Icc 0 (a + η)
  · rw [indicator_of_mem hu]
    have hM : 0 ≤ M a η := (Real.exp_pos _).le
    have hE := abs_E_le hu.2
    have hE2 : |E u / 2| ≤ M a η / 2 := by rw [abs_div, abs_two]; linarith
    have t1 := abs_mul3_le hE2 (abs_P_le u) (abs_Q_le a η u)
    have t2 := abs_mul3_le hE (abs_P1_le hc u) (abs_Q_le a η u)
    unfold F1
    by_cases hJ : u ∈ Icc a (a + η)
    · rw [indicator_of_mem hJ]
      have t3 := abs_mul3_le hE (abs_P_le u) (abs_Q1_le (a := a) hη hc u)
      have := abs_add_three (E u / 2 * P u * Q a η u) (E u * P1 u * Q a η u) (E u * P u * Q1 a η u)
      have e : M a η * 1 * (c / η) = c * M a η / η := by ring
      nlinarith
    · rw [indicator_of_notMem hJ, Q1_eq_zero hη hJ]
      have := abs_add_le (E u / 2 * P u * Q a η u) (E u * P1 u * Q a η u)
      simp only [mul_zero, add_zero]
      nlinarith
  · rw [indicator_of_notMem hu, (F_eq_zero_of_not_mem hη hu).2.1, abs_zero, zero_add]
    exact indicator_nonneg (fun _ _ => by have := (Real.exp_pos ((a + η) / 2)).le; unfold M
                                          positivity) _

include hη1 hc1 hc in
lemma abs_F2_le (u : ℝ) : |F2 a η u| ≤ (Icc 0 (a + η)).indicator (fun _ => 7 * c * M a η) u
    + (Icc a (a + η)).indicator (fun _ => 6 * c ^ 2 * M a η / η ^ 2) u := by
  have hM : 0 ≤ M a η := (Real.exp_pos _).le
  by_cases hu : u ∈ Icc 0 (a + η)
  · rw [indicator_of_mem hu]
    have hE := abs_E_le hu.2
    have hE4 : |E u / 4| ≤ M a η / 4 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
    have hE2 : |2 * (E u / 2)| ≤ M a η := by
      rw [show 2 * (E u / 2) = E u by ring]; exact hE
    have hE2' : |2 * E u| ≤ 2 * M a η := by rw [abs_mul, abs_two]; linarith
    have t1 := abs_mul3_le hE4 (abs_P_le u) (abs_Q_le a η u)
    have t2 := abs_mul3_le hE2 (abs_P1_le hc u) (abs_Q_le a η u)
    have t4 := abs_mul3_le hE (abs_P2_le hc u) (abs_Q_le a η u)
    unfold F2
    by_cases hJ : u ∈ Icc a (a + η)
    · rw [indicator_of_mem hJ]
      have t3 := abs_mul3_le hE2 (abs_P_le u) (abs_Q1_le (a := a) hη hc u)
      have t5 := abs_mul3_le hE2' (abs_P1_le hc u) (abs_Q1_le (a := a) hη hc u)
      have t6 := abs_mul3_le hE (abs_P_le u) (abs_Q2_le (a := a) hη hc u)
      have s1 := abs_add_three (E u / 4 * P u * Q a η u) (2 * (E u / 2) * P1 u * Q a η u)
        (2 * (E u / 2) * P u * Q1 a η u)
      have s2 := abs_add_three (E u * P2 u * Q a η u) (2 * E u * P1 u * Q1 a η u)
        (E u * P u * Q2 a η u)
      have s3 := abs_add_le (E u / 4 * P u * Q a η u + 2 * (E u / 2) * P1 u * Q a η u
        + 2 * (E u / 2) * P u * Q1 a η u)
        (E u * P2 u * Q a η u + 2 * E u * P1 u * Q1 a η u + E u * P u * Q2 a η u)
      have hη2 : 0 < η ^ 2 := pow_pos hη 2
      have k1 : c / η ≤ c / η ^ 2 := by
        apply div_le_div_of_nonneg_left (by linarith) hη2
        nlinarith
      have k2 : c ≤ c ^ 2 := by nlinarith
      have k3 : c / η ^ 2 ≤ c ^ 2 / η ^ 2 := div_le_div_of_nonneg_right k2 hη2.le
      have e : 6 * c ^ 2 * M a η / η ^ 2 = 6 * M a η * (c ^ 2 / η ^ 2) := by ring
      have e' : E u / 4 * P u * Q a η u + 2 * (E u / 2) * P1 u * Q a η u
          + 2 * (E u / 2) * P u * Q1 a η u + E u * P2 u * Q a η u + 2 * E u * P1 u * Q1 a η u
          + E u * P u * Q2 a η u
          = E u / 4 * P u * Q a η u + 2 * (E u / 2) * P1 u * Q a η u
            + 2 * (E u / 2) * P u * Q1 a η u
            + (E u * P2 u * Q a η u + 2 * E u * P1 u * Q1 a η u + E u * P u * Q2 a η u) := by ring
      rw [e, e']
      have b3 : M a η * 1 * (c / η) ≤ M a η * (c ^ 2 / η ^ 2) := by
        rw [mul_one]; exact mul_le_mul_of_nonneg_left (k1.trans k3) hM
      have b5 : 2 * M a η * (2 * c) * (c / η) ≤ 4 * M a η * (c ^ 2 / η ^ 2) := by
        have : c * (c / η) ≤ c ^ 2 / η ^ 2 := by
          rw [show c * (c / η) = c ^ 2 / η by ring]
          exact div_le_div_of_nonneg_left (by positivity) hη2 (by nlinarith)
        nlinarith
      have b6 : M a η * 1 * (c / η ^ 2) ≤ M a η * (c ^ 2 / η ^ 2) := by
        rw [mul_one]; exact mul_le_mul_of_nonneg_left k3 hM
      have : 0 ≤ M a η * c := by positivity
      linarith [show M a η / 4 * 1 * 1 ≤ M a η * c by nlinarith,
        show M a η * (2 * c) * 1 = 2 * (M a η * c) by ring,
        show M a η * (4 * c) * 1 = 4 * (M a η * c) by ring,
        show 7 * c * M a η = 7 * (M a η * c) by ring]
    · rw [indicator_of_notMem hJ, Q1_eq_zero hη hJ, Q2_eq_zero hη hJ]
      have s1 := abs_add_three (E u / 4 * P u * Q a η u) (2 * (E u / 2) * P1 u * Q a η u)
        (E u * P2 u * Q a η u)
      simp only [mul_zero, add_zero]
      have : 0 ≤ M a η * c := by positivity
      linarith [show M a η / 4 * 1 * 1 ≤ M a η * c by nlinarith,
        show M a η * (2 * c) * 1 = 2 * (M a η * c) by ring,
        show M a η * (4 * c) * 1 = 4 * (M a η * c) by ring,
        show 7 * c * M a η = 7 * (M a η * c) by ring]
  · rw [indicator_of_notMem hu, (F_eq_zero_of_not_mem hη hu).2.2, abs_zero, zero_add]
    exact indicator_nonneg (fun _ _ => by positivity) _

end bounds

/-! ### The complex test function k = F and its L¹ norms -/

variable (a η) in
/-- k(u) = F(u) as a complex function. -/
def k (u : ℝ) : ℂ := (F a η u : ℂ)

lemma integral_indicator_Icc (p q C : ℝ) (hpq : p ≤ q) :
    ∫ u, (Icc p q).indicator (fun _ => C) u = C * (q - p) := by
  rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le hpq, smul_eq_mul,
    mul_comm]

lemma integrable_indicator_Icc (p q C : ℝ) :
    Integrable ((Icc p q).indicator (fun _ : ℝ => C)) :=
  (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc

section k

variable (hη : 0 < η) (ha : 0 ≤ a)
include hη

omit hη in
lemma contDiff_k : ContDiff ℝ 2 (k a η) := ofRealCLM.contDiff.comp (contDiff_F a η)

lemma k_supp (u : ℝ) (hu : k a η u ≠ 0) : |u| ≤ a + η := by
  by_contra h
  have hu' : u ∉ Icc 0 (a + η) := by
    intro hm; apply h; rw [abs_of_nonneg hm.1]; exact hm.2
  apply hu; simp [k, (F_eq_zero_of_not_mem hη hu').1]

omit hη in
lemma deriv_k : deriv (k a η) = fun u => (F1 a η u : ℂ) :=
  funext fun u => ((hasDerivAt_F a η u).ofReal_comp).deriv

omit hη in
lemma deriv_deriv_k : deriv (deriv (k a η)) = fun u => (F2 a η u : ℂ) := by
  rw [deriv_k]; exact funext fun u => ((hasDerivAt_F1 a η u).ofReal_comp).deriv

include ha in
lemma integral_norm_k_le : ∫ u, ‖k a η u‖ ≤ M a η * (a + η) := by
  have := integral_mono_of_nonneg (f := fun u => ‖k a η u‖)
    (g := (Icc 0 (a + η)).indicator (fun _ => M a η)) (Eventually.of_forall fun _ => norm_nonneg _)
    (integrable_indicator_Icc _ _ _) (Eventually.of_forall fun u => by
      simp only [k, Complex.norm_real, Real.norm_eq_abs]; exact abs_F_le hη u)
  rwa [integral_indicator_Icc _ _ _ (by linarith), sub_zero] at this

variable {c : ℝ} (hc1 : 1 ≤ c) (hc : ∀ u, |deriv sT u| ≤ c ∧ |deriv (deriv sT) u| ≤ c)
include hc1 hc

include ha in
lemma integral_norm_deriv_k_le :
    ∫ u, ‖deriv (k a η) u‖ ≤ 3 * c * M a η * (a + η) + c * M a η := by
  have := integral_mono_of_nonneg (f := fun u => ‖deriv (k a η) u‖)
    (g := fun u => (Icc 0 (a + η)).indicator (fun _ => 3 * c * M a η) u
      + (Icc a (a + η)).indicator (fun _ => c * M a η / η) u)
    (Eventually.of_forall fun _ => norm_nonneg _)
    ((integrable_indicator_Icc _ _ _).add (integrable_indicator_Icc _ _ _))
    (Eventually.of_forall fun u => by
      simp only [deriv_k, Complex.norm_real, Real.norm_eq_abs]; exact abs_F1_le hη hc1 hc u)
  rw [integral_add (integrable_indicator_Icc _ _ _) (integrable_indicator_Icc _ _ _),
    integral_indicator_Icc _ _ _ (by linarith), integral_indicator_Icc _ _ _ (by linarith)] at this
  have e : c * M a η / η * (a + η - a) = c * M a η := by field_simp; ring
  linarith

include ha in
lemma integral_norm_deriv_deriv_k_le (hη1 : η ≤ 1) :
    ∫ u, ‖deriv (deriv (k a η)) u‖ ≤ 7 * c * M a η * (a + η) + 6 * c ^ 2 * M a η / η := by
  have := integral_mono_of_nonneg (f := fun u => ‖deriv (deriv (k a η)) u‖)
    (g := fun u => (Icc 0 (a + η)).indicator (fun _ => 7 * c * M a η) u
      + (Icc a (a + η)).indicator (fun _ => 6 * c ^ 2 * M a η / η ^ 2) u)
    (Eventually.of_forall fun _ => norm_nonneg _)
    ((integrable_indicator_Icc _ _ _).add (integrable_indicator_Icc _ _ _))
    (Eventually.of_forall fun u => by
      simp only [deriv_deriv_k, Complex.norm_real, Real.norm_eq_abs]
      exact abs_F2_le hη hη1 hc1 hc u)
  rw [integral_add (integrable_indicator_Icc _ _ _) (integrable_indicator_Icc _ _ _),
    integral_indicator_Icc _ _ _ (by linarith), integral_indicator_Icc _ _ _ (by linarith)] at this
  have e : 6 * c ^ 2 * M a η / η ^ 2 * (a + η - a) = 6 * c ^ 2 * M a η / η := by
    field_simp; ring
  linarith

end k

/-! ### The prime side -/

open ArithmeticFunction in
lemma two_le_of_vonMangoldt_ne_zero {n : ℕ} (h : Λ n ≠ 0) : 2 ≤ n :=
  (vonMangoldt_eq_zero_iff.not.mp h |> not_not.mp).two_le

lemma half_le_log {n : ℕ} (hn : 2 ≤ n) : 1 / 2 ≤ Real.log n := by
  have h2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have := Real.log_two_gt_d9
  linarith

lemma E_log {n : ℕ} (hn : 1 ≤ n) : E (Real.log n) = Real.sqrt n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold E
  rw [← Real.sqrt_sq (Real.exp_pos _).le, ← Real.exp_nat_mul]
  congr 1
  rw [show ((2 : ℕ) : ℝ) * (Real.log n / 2) = Real.log n by push_cast; ring, Real.exp_log hn']

variable (a η) in
/-- The bracketing prime sum ∑ Λ(n) Q(log n). -/
def primeSum : ℝ := ∑' n : ℕ, ArithmeticFunction.vonMangoldt n * Q a η (Real.log n)

open ArithmeticFunction in
lemma prime_term (n : ℕ) :
    (((Λ n / Real.sqrt n : ℝ)) : ℂ) * (k a η (Real.log n) + k a η (-Real.log n))
      = ((Λ n * Q a η (Real.log n) : ℝ) : ℂ) := by
  by_cases h : Λ n = 0
  · simp [h]
  have hn := two_le_of_vonMangoldt_ne_zero h
  have hlog := half_le_log hn
  have hk1 : k a η (Real.log n) = ((Real.sqrt n * Q a η (Real.log n) : ℝ) : ℂ) := by
    simp only [k, F, E_log (by omega : 1 ≤ n), P_eq_one hlog, mul_one]
  have hk2 : k a η (-Real.log n) = 0 := by
    simp only [k, F, P_eq_zero (by linarith : -Real.log n ≤ 0), mul_zero, zero_mul,
      Complex.ofReal_zero]
  rw [hk1, hk2, add_zero, ← Complex.ofReal_mul]
  congr 1
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  field_simp

lemma Q_eq_zero_of_large (hη : 0 < η) {n : ℕ} (hn : Real.exp (a + η) ≤ n) :
    Q a η (Real.log n) = 0 := by
  apply Q_eq_zero hη
  have hpos : 0 < (n : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hn
  rw [← Real.exp_le_exp, Real.exp_log hpos]; exact hn

open ArithmeticFunction in
lemma primeSum_finite (hη : 0 < η) :
    ∀ n ∉ Finset.range (⌈Real.exp (a + η)⌉₊ + 1), Λ n * Q a η (Real.log n) = 0 := by
  intro n hn
  rw [Finset.mem_range, not_lt] at hn
  rw [Q_eq_zero_of_large hη, mul_zero]
  have := Nat.le_ceil (Real.exp (a + η))
  have : (⌈Real.exp (a + η)⌉₊ : ℝ) + 1 ≤ n := by exact_mod_cast hn
  linarith

lemma Q_nonneg (u : ℝ) : 0 ≤ Q a η u := by
  unfold Q; linarith [Real.smoothTransition.le_one ((u - a) / η)]
lemma Q_le_one (u : ℝ) : Q a η u ≤ 1 := by
  unfold Q; linarith [Real.smoothTransition.nonneg ((u - a) / η)]

open ArithmeticFunction in
/-- Upper bracket: with a = log x, ψ(x) ≤ ∑ Λ(n) Q(log n). -/
lemma psi_le_primeSum (hη : 0 < η) {x : ℝ} (hx : 1 ≤ x) :
    Chebyshev.psi x ≤ primeSum (Real.log x) η := by
  have hsum : Summable (fun n : ℕ => Λ n * Q (Real.log x) η (Real.log n)) :=
    summable_of_ne_finset_zero (primeSum_finite hη)
  unfold Chebyshev.psi primeSum
  calc ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n
      = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n * Q (Real.log x) η (Real.log n) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [Finset.mem_Ioc] at hn
        have hn1 : (0 : ℝ) < n := by exact_mod_cast hn.1
        have hnx : (n : ℝ) ≤ x := (Nat.cast_le.mpr hn.2).trans (Nat.floor_le (by linarith))
        rw [Q_eq_one hη (Real.log_le_log hn1 hnx), mul_one]
    _ ≤ _ := hsum.sum_le_tsum _ (fun n _ => mul_nonneg vonMangoldt_nonneg (Q_nonneg (Real.log n)))

open ArithmeticFunction in
/-- Lower bracket: with a = log x − η, ∑ Λ(n) Q(log n) ≤ ψ(x). -/
lemma primeSum_le_psi (hη : 0 < η) {x : ℝ} (hx : 1 ≤ x) :
    primeSum (Real.log x - η) η ≤ Chebyshev.psi x := by
  unfold Chebyshev.psi primeSum
  rw [tsum_eq_sum (s := Finset.Ioc 0 ⌊x⌋₊)]
  · refine Finset.sum_le_sum fun n _ => ?_
    have := Q_le_one (a := Real.log x - η) (η := η) (Real.log n)
    nlinarith [vonMangoldt_nonneg (n := n)]
  · intro n hn
    rw [Finset.mem_Ioc, not_and_or] at hn
    rcases hn with h | h
    · have : n = 0 := by omega
      simp [this]
    · have hxn : x < n := Nat.lt_of_floor_lt (not_le.mp h)
      have hn0 : (0 : ℝ) < n := by linarith
      rw [Q_eq_zero hη, mul_zero]
      rw [sub_add_cancel]
      exact Real.log_le_log (by linarith) hxn.le

/-! ### The main terms h(±i/2) -/

lemma F_mul_exp (u : ℝ) : F a η u * Real.exp (u / 2) = Real.exp u * P u * Q a η u := by
  unfold F E
  rw [show Real.exp u = Real.exp (u / 2) * Real.exp (u / 2) by rw [← Real.exp_add]; ring_nf]
  ring

lemma P_nonneg (u : ℝ) : 0 ≤ P u := Real.smoothTransition.nonneg _
lemma P_le_one (u : ℝ) : P u ≤ 1 := Real.smoothTransition.le_one _

lemma hasCompactSupport_F (hη : 0 < η) : HasCompactSupport (F a η) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := 0) (b := a + η))
    (fun _ hu => by_contra fun h => hu (F_eq_zero_of_not_mem hη h).1)

lemma integrable_F_mul_exp (hη : 0 < η) : Integrable (fun u => F a η u * Real.exp (u / 2)) :=
  ((contDiff_F a η).continuous.mul (by fun_prop)).integrable_of_hasCompactSupport
    ((hasCompactSupport_F hη).mul_right)

lemma integral_indicator_exp {p q : ℝ} (hpq : p ≤ q) :
    ∫ u, (Icc p q).indicator Real.exp u = Real.exp q - Real.exp p := by
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hpq, integral_exp]

lemma paperFT_neg_I_half :
    Zeta23.paperFT (k a η) (-I / 2) = ((∫ u, F a η u * Real.exp (u / 2) : ℝ) : ℂ) := by
  rw [Zeta23.paperFT_def, ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [k]
  rw [show I * (-I / 2) * (u : ℂ) = ((u / 2 : ℝ) : ℂ) by
    push_cast; ring_nf; rw [I_sq]; ring, ← Complex.ofReal_exp]
  push_cast; ring

lemma main_upper (hη : 0 < η) (ha : 0 ≤ a) :
    ∫ u, F a η u * Real.exp (u / 2) ≤ Real.exp (a + η) - 1 := by
  have hint : Integrable ((Icc 0 (a + η)).indicator Real.exp) :=
    (Real.continuous_exp.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have := integral_mono (integrable_F_mul_exp hη) hint (fun u => by
    by_cases hu : u ∈ Icc 0 (a + η)
    · rw [indicator_of_mem hu, F_mul_exp]
      have := mul_le_mul (P_le_one u) (Q_le_one (a := a) (η := η) u) (Q_nonneg u) zero_le_one
      have he := Real.exp_pos u
      nlinarith [P_nonneg u, Q_nonneg (a := a) (η := η) u]
    · rw [indicator_of_notMem hu, (F_eq_zero_of_not_mem hη hu).1, zero_mul])
  rwa [integral_indicator_exp (by linarith), Real.exp_zero] at this

lemma main_lower (hη : 0 < η) (ha : 1 / 2 ≤ a) :
    Real.exp a - Real.exp (1 / 2) ≤ ∫ u, F a η u * Real.exp (u / 2) := by
  have hint : Integrable ((Icc (1 / 2) a).indicator Real.exp) :=
    (Real.continuous_exp.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have := integral_mono hint (integrable_F_mul_exp hη) (fun u => by
    rw [F_mul_exp]
    by_cases hu : u ∈ Icc (1 / 2) a
    · rw [indicator_of_mem hu, P_eq_one hu.1, Q_eq_one hη hu.2, mul_one, mul_one]
    · rw [indicator_of_notMem hu]
      exact mul_nonneg (mul_nonneg (Real.exp_pos u).le (P_nonneg u)) (Q_nonneg u))
  rwa [integral_indicator_exp ha] at this

lemma norm_paperFT_I_half (hη : 0 < η) (ha : 0 ≤ a) :
    ‖Zeta23.paperFT (k a η) (I / 2)‖ ≤ a + η := by
  rw [Zeta23.paperFT_def]
  have hint : Integrable ((Icc 0 (a + η)).indicator (fun _ : ℝ => (1 : ℝ))) :=
    integrable_indicator_Icc _ _ _
  refine (norm_integral_le_of_norm_le hint (Eventually.of_forall fun u => ?_)).trans
    (by rw [integral_indicator_Icc _ _ _ (by linarith)]; linarith)
  rw [norm_mul, show I * (I / 2) * (u : ℂ) = ((-(u / 2) : ℝ) : ℂ) by
    push_cast; ring_nf; rw [I_sq]; ring, ← Complex.ofReal_exp, Complex.norm_real,
    Real.norm_eq_abs, Real.abs_exp]
  simp only [k, Complex.norm_real, Real.norm_eq_abs]
  by_cases hu : u ∈ Icc 0 (a + η)
  · rw [indicator_of_mem hu]
    have h1 : |F a η u| * Real.exp (-(u / 2)) = |P u * Q a η u| := by
      unfold F E
      rw [mul_assoc, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm, ← mul_assoc,
        ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rw [h1, abs_mul]
    exact mul_le_one₀ (abs_P_le u) (abs_nonneg _) (abs_Q_le a η u)
  · rw [indicator_of_notMem hu, (F_eq_zero_of_not_mem hη hu).1, abs_zero, zero_mul]

/-! ### Decay of h on the real line -/

lemma interp {h B₁ B₂ r θ : ℝ} (h0 : 0 ≤ h) (hr : 0 < r) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (h1 : h * r ≤ B₁) (h2 : h * r ^ 2 ≤ B₂) : h ≤ B₁ ^ (1 - θ) * B₂ ^ θ / r ^ (1 + θ) := by
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hr _)]
  have e : h * r ^ (1 + θ) = (h * r) ^ (1 - θ) * (h * r ^ 2) ^ θ := by
    rw [Real.mul_rpow h0 hr.le, Real.mul_rpow h0 (by positivity), mul_mul_mul_comm,
      ← Real.rpow_add' h0 (by norm_num), ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le,
      ← Real.rpow_add hr]
    norm_num
    ring_nf
    simp
  rw [e]
  exact mul_le_mul (Real.rpow_le_rpow (by positivity) h1 (by linarith))
    (Real.rpow_le_rpow (by positivity) h2 hθ0) (by positivity)
    (Real.rpow_nonneg ((mul_nonneg h0 hr.le).trans h1) _)

section decay

variable (hη : 0 < η)
include hη

lemma norm_h_le (z : ℂ) (hz : z.im = 0) :
    ‖Zeta23.paperFT (k a η) z‖ ≤ ∫ u, ‖k a η u‖ := by
  have := Zeta23.norm_paperFT_le ((contDiff_k (a := a) (η := η)).continuous.integrable_of_hasCompactSupport
    ((hasCompactSupport_F hη).comp_left Complex.ofReal_zero)) (k_supp hη) z
  rwa [hz, abs_zero, zero_mul, Real.exp_zero, one_mul] at this

lemma norm_h_mul_le (z : ℂ) (hz : z.im = 0) :
    ‖Zeta23.paperFT (k a η) z‖ * ‖z‖ ≤ ∫ u, ‖deriv (k a η) u‖ := by
  have := Zeta23.Taper.norm_paperFT_mul_le ((contDiff_k (a := a) (η := η)).of_le (by norm_num)) (k_supp hη) z
  rwa [hz, abs_zero, zero_mul, Real.exp_zero, one_mul] at this

lemma norm_h_mul_sq_le (z : ℂ) (hz : z.im = 0) :
    ‖Zeta23.paperFT (k a η) z‖ * ‖z‖ ^ 2 ≤ ∫ u, ‖deriv (deriv (k a η)) u‖ := by
  have := Zeta23.norm_paperFT_mul_sq_le (contDiff_k (a := a) (η := η)) (k_supp hη) z
  rwa [hz, abs_zero, zero_mul, Real.exp_zero, one_mul] at this

lemma norm_h_le_interp {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (z : ℂ) (hz : z.im = 0)
    (hz0 : z ≠ 0) :
    ‖Zeta23.paperFT (k a η) z‖ ≤ (∫ u, ‖deriv (k a η) u‖) ^ (1 - θ)
      * (∫ u, ‖deriv (deriv (k a η)) u‖) ^ θ / ‖z‖ ^ (1 + θ) :=
  interp (norm_nonneg _) (norm_pos_iff.mpr hz0) hθ0 hθ1 (norm_h_mul_le hη z hz)
    (norm_h_mul_sq_le hη z hz)

end decay

/-! ### The zero sum under RH -/

open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree
open scoped ComplexConjugate

local notation "C" => zetaZeroConfig.carrier

lemma im_ne_zero (ρ : C) : (ρ : ℂ).im ≠ 0 := by
  intro h
  have hρ : IsNontrivialZero (ρ : ℂ) := ρ.2
  have e : (ρ : ℂ) = (((ρ : ℂ).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h])
  apply LeanClassics.RealZeros.riemannZeta_ne_zero_of_mem_Ioo hρ.2.1 hρ.2.2
  rw [← e]; exact hρ.1

lemma summable_carrier_rpow {s : ℝ} (hs : 1 < s) :
    Summable (fun ρ : C => (zeroMult (ρ : ℂ) : ℝ) / |(ρ : ℂ).im| ^ s) := by
  set g : LeanClassics.RvM.UpperZero → ℝ :=
    fun ρ => ((analyticOrderAt riemannZeta ρ.1).toNat : ℝ) / ρ.1.im ^ s with hg
  have hgs : Summable g := LeanClassics.RvM.summable_mult_div_im_rpow hs
  set S : Set C := {ρ | 0 < (ρ : ℂ).im}
  let φp : S → LeanClassics.RvM.UpperZero := fun ρ =>
    ⟨ρ.1.1, ρ.1.2.1, ρ.1.2.2.1, ρ.1.2.2.2, ρ.2⟩
  have hφp : Function.Injective φp := fun x y h => by
    apply Subtype.ext; apply Subtype.ext
    have := congrArg Subtype.val h
    exact this
  have hne1 : ∀ ρ : C, (ρ : ℂ) ≠ 1 := fun ρ h => by
    have := ρ.2.2.2; rw [h, Complex.one_re] at this; exact lt_irrefl _ this
  let φm : (Sᶜ : Set C) → LeanClassics.RvM.UpperZero := fun ρ =>
    ⟨conj (ρ.1 : ℂ), by
      rw [riemannZeta_conj (hne1 ρ.1), ρ.1.2.1, map_zero], by
      rw [Complex.conj_re]; exact ρ.1.2.2.1, by
      rw [Complex.conj_re]; exact ρ.1.2.2.2, by
      rw [Complex.conj_im]
      have h1 : ¬ 0 < (ρ.1 : ℂ).im := ρ.2
      have h2 := im_ne_zero ρ.1
      have : (ρ.1 : ℂ).im < 0 := lt_of_le_of_ne (not_lt.mp h1) h2
      linarith⟩
  have hφm : Function.Injective φm := fun x y h => by
    apply Subtype.ext; apply Subtype.ext
    have := congrArg (fun z => conj (Subtype.val z)) h
    simpa [φm] using this
  refine (summable_subtype_and_compl (s := S)).mp ⟨?_, ?_⟩
  · refine (hgs.comp_injective hφp).congr fun ρ => ?_
    have : 0 < (ρ.1 : ℂ).im := ρ.2
    simp only [Function.comp_apply, hg, φp, abs_of_pos this]
    rfl
  · refine (hgs.comp_injective hφm).congr fun ρ => ?_
    have h1 : ¬ 0 < (ρ.1 : ℂ).im := ρ.2
    simp only [Function.comp_apply, hg, φm, Complex.conj_im]
    rw [abs_of_nonpos (not_lt.mp h1), analyticOrderAt_zeta_conj (hne1 ρ.1)]
    rfl

lemma gammaOf_eq_of_rh (hRH : RiemannHypothesis) (ρ : C) :
    gammaOf (ρ : ℂ) = (((ρ : ℂ).im : ℝ) : ℂ) := by
  have hρ : IsNontrivialZero (ρ : ℂ) := ρ.2
  have hre : (ρ : ℂ).re = 1 / 2 := by
    refine hRH _ hρ.1 ?_ ?_
    · rintro ⟨n, hn⟩
      have := hρ.2.1
      rw [hn] at this
      simp at this
      linarith
    · intro h; have := hρ.2.2; rw [h, Complex.one_re] at this; exact lt_irrefl _ this
  unfold gammaOf
  rw [Complex.div_I]
  apply Complex.ext <;> simp [hre]

lemma zero_sum_bound (hRH : RiemannHypothesis) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hη : 0 < η) :
    ‖∑' ρ : C, (zeroMult (ρ : ℂ) : ℂ) * paperFT (k a η) (gammaOf ρ)‖ ≤
      (∫ u, ‖deriv (k a η) u‖) ^ (1 - θ) * (∫ u, ‖deriv (deriv (k a η)) u‖) ^ θ
        * ∑' ρ : C, (zeroMult (ρ : ℂ) : ℝ) / |(ρ : ℂ).im| ^ (1 + θ) := by
  set B := (∫ u, ‖deriv (k a η) u‖) ^ (1 - θ) * (∫ u, ‖deriv (deriv (k a η)) u‖) ^ θ
  have hsum := (summable_carrier_rpow (by linarith : (1 : ℝ) < 1 + θ)).mul_left B
  have hb : ∀ ρ : C, ‖(zeroMult (ρ : ℂ) : ℂ) * paperFT (k a η) (gammaOf ρ)‖ ≤
      B * ((zeroMult (ρ : ℂ) : ℝ) / |(ρ : ℂ).im| ^ (1 + θ)) := fun ρ => by
    rw [norm_mul, Complex.norm_natCast, gammaOf_eq_of_rh hRH ρ]
    have h := norm_h_le_interp (a := a) hη hθ0.le hθ1 (((ρ : ℂ).im : ℝ) : ℂ) (Complex.ofReal_im _)
      (Complex.ofReal_ne_zero.mpr (im_ne_zero ρ))
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    calc (zeroMult (ρ : ℂ) : ℝ) * ‖paperFT (k a η) (((ρ : ℂ).im : ℝ) : ℂ)‖
        ≤ (zeroMult (ρ : ℂ) : ℝ) * (B / |(ρ : ℂ).im| ^ (1 + θ)) :=
          mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
      _ = B * ((zeroMult (ρ : ℂ) : ℝ) / |(ρ : ℂ).im| ^ (1 + θ)) := by ring
  have hns : Summable fun ρ : C => ‖(zeroMult (ρ : ℂ) : ℂ) * paperFT (k a η) (gammaOf ρ)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hsum
  refine (norm_tsum_le_tsum_norm hns).trans ?_
  rw [← tsum_mul_left]
  exact hns.tsum_le_tsum hb hsum

/-! ### The Γ-integral -/

lemma gammaBracket_bound : ∃ Cd : ℝ, 0 < Cd ∧ ∀ r : ℝ,
    |Zeta23.EF.gammaBracket r| ≤ Cd * Real.log (2 + |r|) := by
  obtain ⟨Cd, hC, h⟩ := Zeta23.WeilEF.digamma_growth_strip
  refine ⟨Cd + 2, by linarith, fun r => ?_⟩
  have hs := h (1 / 4 + I * r / 2) (by simp) (by simp; norm_num)
  have him : (1 / 4 + I * (r : ℂ) / 2).im = r / 2 := by simp
  rw [him] at hs
  have hl0 : 0 ≤ Real.log (2 + |r|) := Real.log_nonneg (by linarith [abs_nonneg r])
  have hl1 : Real.log (2 + |r / 2|) ≤ Real.log (2 + |r|) :=
    Real.log_le_log (by positivity) (by rw [abs_div, abs_two]; linarith [abs_nonneg r])
  have hpi : Real.log Real.pi ≤ 2 * Real.log (2 + |r|) := by
    have h4 : Real.log Real.pi ≤ Real.log 4 := Real.log_le_log Real.pi_pos Real.pi_le_four
    have h4' : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have h2 : Real.log 2 ≤ Real.log (2 + |r|) := Real.log_le_log (by norm_num)
      (by linarith [abs_nonneg r])
    linarith
  have hpi0 : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
  unfold Zeta23.EF.gammaBracket
  have hre := Complex.abs_re_le_norm (Complex.digamma (1 / 4 + I * r / 2))
  rw [abs_le]
  constructor <;> nlinarith [abs_le.mp hre]

lemma log_le_rpow_one_add {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (r : ℝ) :
    Real.log (2 + |r|) ≤ 2 / δ * (1 + |r|) ^ δ := by
  have h := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ 2 + |r|) hδ0
  have h2 : (2 + |r|) ^ δ ≤ 2 * (1 + |r|) ^ δ := by
    calc (2 + |r|) ^ δ ≤ (2 * (1 + |r|)) ^ δ :=
          Real.rpow_le_rpow (by positivity) (by linarith [abs_nonneg r]) hδ0.le
      _ = 2 ^ δ * (1 + |r|) ^ δ := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 2 * (1 + |r|) ^ δ := by
          gcongr
          calc (2 : ℝ) ^ δ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ1
            _ = 2 := Real.rpow_one 2
  calc Real.log (2 + |r|) ≤ (2 + |r|) ^ δ / δ := h
    _ ≤ 2 * (1 + |r|) ^ δ / δ := by gcongr
    _ = 2 / δ * (1 + |r|) ^ δ := by ring

/-- ‖h(r)‖ ≤ 4 (A + B)/(1 + |r|)^{1+θ} on the real line. -/
lemma norm_h_le_decay (hη : 0 < η) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (r : ℝ) :
    ‖paperFT (k a η) r‖ ≤ 4 * ((∫ u, ‖k a η u‖) + (∫ u, ‖deriv (k a η) u‖) ^ (1 - θ)
      * (∫ u, ‖deriv (deriv (k a η)) u‖) ^ θ) / (1 + |r|) ^ (1 + θ) := by
  set A := ∫ u, ‖k a η u‖
  set B := (∫ u, ‖deriv (k a η) u‖) ^ (1 - θ) * (∫ u, ‖deriv (deriv (k a η)) u‖) ^ θ
  have hA : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  have hB : 0 ≤ B := mul_nonneg (Real.rpow_nonneg (integral_nonneg fun _ => norm_nonneg _) _)
    (Real.rpow_nonneg (integral_nonneg fun _ => norm_nonneg _) _)
  have hpos : 0 < (1 + |r|) ^ (1 + θ) := Real.rpow_pos_of_pos (by positivity) _
  rw [le_div_iff₀ hpos]
  rcases le_or_gt |r| 1 with hr | hr
  · have h1 := norm_h_le (a := a) hη (r : ℂ) (Complex.ofReal_im r)
    have h2 : (1 + |r|) ^ (1 + θ) ≤ 4 := by
      calc (1 + |r|) ^ (1 + θ) ≤ 2 ^ (1 + θ) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
        _ ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 4 := by norm_num
    have := norm_nonneg (paperFT (k a η) r)
    nlinarith
  · have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by rintro rfl; norm_num at hr)
    have h1 := norm_h_le_interp (a := a) hη hθ0 hθ1 (r : ℂ) (Complex.ofReal_im r) hr0
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    have hrp : 0 < |r| ^ (1 + θ) := Real.rpow_pos_of_pos (by linarith) _
    have h2 : (1 + |r|) ^ (1 + θ) ≤ 4 * |r| ^ (1 + θ) := by
      calc (1 + |r|) ^ (1 + θ) ≤ (2 * |r|) ^ (1 + θ) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
        _ = 2 ^ (1 + θ) * |r| ^ (1 + θ) := Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 4 * |r| ^ (1 + θ) := by
            gcongr
            calc (2 : ℝ) ^ (1 + θ) ≤ 2 ^ (2 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              _ = 4 := by norm_num
    rw [le_div_iff₀ hrp] at h1
    have := norm_nonneg (paperFT (k a η) r)
    nlinarith

lemma gamma_term_bound {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) : ∃ K : ℝ, 0 ≤ K ∧ ∀ a η : ℝ, 0 < η →
    ‖(1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, paperFT (k a η) r * (Zeta23.EF.gammaBracket r : ℂ)‖ ≤
      K * ((∫ u, ‖k a η u‖) + (∫ u, ‖deriv (k a η) u‖) ^ (1 - θ)
        * (∫ u, ‖deriv (deriv (k a η)) u‖) ^ θ) := by
  obtain ⟨Cd, hCd, hG⟩ := gammaBracket_bound
  set δ := θ / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by linarith
  have hint : Integrable (fun r : ℝ => (1 + ‖r‖) ^ (-(1 + δ))) :=
    integrable_one_add_norm (by simp; linarith)
  set I := ∫ r : ℝ, (1 + ‖r‖) ^ (-(1 + δ))
  have hI : 0 ≤ I := integral_nonneg fun _ => by positivity
  refine ⟨4 * Cd * (2 / δ) * I, by positivity, fun a η hη => ?_⟩
  set A := ∫ u, ‖k a η u‖
  set B := (∫ u, ‖deriv (k a η) u‖) ^ (1 - θ) * (∫ u, ‖deriv (deriv (k a η)) u‖) ^ θ
  have hA : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  have hB : 0 ≤ B := mul_nonneg (Real.rpow_nonneg (integral_nonneg fun _ => norm_nonneg _) _)
    (Real.rpow_nonneg (integral_nonneg fun _ => norm_nonneg _) _)
  have hpt : ∀ r : ℝ, ‖paperFT (k a η) r * (Zeta23.EF.gammaBracket r : ℂ)‖ ≤
      (4 * Cd * (2 / δ) * (A + B)) * (1 + ‖r‖) ^ (-(1 + δ)) := fun r => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := norm_h_le_decay (a := a) hη hθ0.le hθ1 r
    have h2 := (hG r).trans (mul_le_mul_of_nonneg_left (log_le_rpow_one_add hδ0 hδ1 r) hCd.le)
    have hp : 0 < 1 + |r| := by positivity
    have e : (1 + |r|) ^ δ / (1 + |r|) ^ (1 + θ) = (1 + |r|) ^ (-(1 + δ)) := by
      rw [← Real.rpow_sub hp]; congr 1; rw [hδ]; ring
    calc ‖paperFT (k a η) r‖ * |Zeta23.EF.gammaBracket r|
        ≤ (4 * (A + B) / (1 + |r|) ^ (1 + θ)) * (Cd * (2 / δ * (1 + |r|) ^ δ)) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = (4 * Cd * (2 / δ) * (A + B)) * ((1 + |r|) ^ δ / (1 + |r|) ^ (1 + θ)) := by ring
      _ = _ := by rw [e]
  have hnorm := norm_integral_le_of_norm_le (hint.const_mul (4 * Cd * (2 / δ) * (A + B)))
    (Eventually.of_forall hpt)
  rw [integral_const_mul] at hnorm
  have hc : ‖(1 / (2 * Real.pi) : ℂ)‖ ≤ 1 := by
    rw [show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [div_le_one (by positivity)]; linarith [Real.pi_gt_three]
  rw [norm_mul]
  calc ‖(1 / (2 * Real.pi) : ℂ)‖ * ‖∫ r : ℝ, paperFT (k a η) r * (Zeta23.EF.gammaBracket r : ℂ)‖
      ≤ 1 * (4 * Cd * (2 / δ) * (A + B) * I) :=
        mul_le_mul hc hnorm (norm_nonneg _) zero_le_one
    _ = 4 * Cd * (2 / δ) * I * (A + B) := by ring

/-! ### The explicit formula for k, and the error bound -/

lemma hasCompactSupport_k (hη : 0 < η) : HasCompactSupport (k a η) :=
  (hasCompactSupport_F hη).comp_left Complex.ofReal_zero

lemma ef_identity (hη : 0 < η) :
    ((primeSum a η : ℝ) : ℂ) = paperFT (k a η) (I / 2) + paperFT (k a η) (-I / 2)
      + ((1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, paperFT (k a η) r * (Zeta23.EF.gammaBracket r : ℂ))
      - ∑' ρ : C, (zeroMult (ρ : ℂ) : ℂ) * paperFT (k a η) (gammaOf ρ) := by
  have hEF := (Zeta23.WeilEF.EF_lit_zeta zetaSeam (k a η) (contDiff_k (a := a) (η := η))
    (hasCompactSupport_k hη)).2
  have hP : ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ)
      * (k a η (Real.log n) + k a η (-Real.log n)) = ((primeSum a η : ℝ) : ℂ) := by
    rw [tsum_congr prime_term, primeSum, Complex.ofReal_tsum]
  have e : ∑' ρ : C, (zeroMult (ρ : ℂ) : ℂ) * paperFT (k a η) (gammaOf ρ)
      = Zeta23.EF.literatureRHS (k a η) := hEF
  rw [Zeta23.EF.literatureRHS, hP] at e
  generalize (∫ r : ℝ, paperFT (k a η) r * (Zeta23.EF.gammaBracket r : ℂ)) = G at e ⊢
  generalize (∑' ρ : C, (zeroMult (ρ : ℂ) : ℂ) * paperFT (k a η) (gammaOf ρ)) = Z at e ⊢
  linear_combination e

lemma err_bound (hRH : RiemannHypothesis) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ a η : ℝ, 0 < η → 0 ≤ a →
      |primeSum a η - ∫ u, F a η u * Real.exp (u / 2)| ≤ (a + η) + D * ((∫ u, ‖k a η u‖)
        + (∫ u, ‖deriv (k a η) u‖) ^ (1 - θ) * (∫ u, ‖deriv (deriv (k a η)) u‖) ^ θ) := by
  obtain ⟨K, hK, hΓ⟩ := gamma_term_bound hθ0 hθ1
  set S := ∑' ρ : C, (zeroMult (ρ : ℂ) : ℝ) / |(ρ : ℂ).im| ^ (1 + θ)
  have hS : 0 ≤ S := tsum_nonneg fun _ => by positivity
  refine ⟨K + S, by positivity, fun a η hη ha => ?_⟩
  set A := ∫ u, ‖k a η u‖
  set B := (∫ u, ‖deriv (k a η) u‖) ^ (1 - θ) * (∫ u, ‖deriv (deriv (k a η)) u‖) ^ θ
  have hA : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  have hB : 0 ≤ B := mul_nonneg (Real.rpow_nonneg (integral_nonneg fun _ => norm_nonneg _) _)
    (Real.rpow_nonneg (integral_nonneg fun _ => norm_nonneg _) _)
  have hid := ef_identity (a := a) hη
  rw [paperFT_neg_I_half] at hid
  have hw := norm_paperFT_I_half (a := a) hη ha
  have hZ := zero_sum_bound (a := a) hRH hθ0 hθ1 hη
  have hG := hΓ a η hη
  have hdiff : ((primeSum a η - ∫ u, F a η u * Real.exp (u / 2) : ℝ) : ℂ)
      = paperFT (k a η) (I / 2)
        + ((1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, paperFT (k a η) r * (Zeta23.EF.gammaBracket r : ℂ))
        - ∑' ρ : C, (zeroMult (ρ : ℂ) : ℂ) * paperFT (k a η) (gammaOf ρ) := by
    rw [Complex.ofReal_sub, hid]
    generalize (∫ r : ℝ, paperFT (k a η) r * (Zeta23.EF.gammaBracket r : ℂ)) = G
    generalize (∑' ρ : C, (zeroMult (ρ : ℂ) : ℂ) * paperFT (k a η) (gammaOf ρ)) = Z
    ring
  have hn : |primeSum a η - ∫ u, F a η u * Real.exp (u / 2)|
      = ‖((primeSum a η - ∫ u, F a η u * Real.exp (u / 2) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hn, hdiff]
  have h1 := norm_sub_le (paperFT (k a η) (I / 2)
        + ((1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, paperFT (k a η) r * (Zeta23.EF.gammaBracket r : ℂ)))
      (∑' ρ : C, (zeroMult (ρ : ℂ) : ℂ) * paperFT (k a η) (gammaOf ρ))
  have h2 := norm_add_le (paperFT (k a η) (I / 2))
      ((1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, paperFT (k a η) r * (Zeta23.EF.gammaBracket r : ℂ))
  have hBS : B * S ≤ S * (A + B) := by nlinarith
  nlinarith [hw, hG, hZ]

lemma rpow_mix {I1 I2 L η θ : ℝ} (hI1 : 0 ≤ I1) (hI2 : 0 ≤ I2) (h1 : I1 ≤ L) (h2 : I2 ≤ L / η)
    (hη : 0 < η) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) : I1 ^ (1 - θ) * I2 ^ θ ≤ L * η ^ (-θ) := by
  have hL : 0 ≤ L := hI1.trans h1
  calc I1 ^ (1 - θ) * I2 ^ θ ≤ L ^ (1 - θ) * (L / η) ^ θ :=
        mul_le_mul (Real.rpow_le_rpow hI1 h1 (by linarith)) (Real.rpow_le_rpow hI2 h2 hθ0)
          (Real.rpow_nonneg hI2 _) (Real.rpow_nonneg hL _)
    _ = L * η ^ (-θ) := by
        rw [Real.div_rpow hL hη.le, Real.rpow_neg hη.le, mul_div_assoc', ← Real.rpow_add' hL
          (by norm_num), sub_add_cancel, Real.rpow_one, div_eq_mul_inv]

lemma AB_le {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {c : ℝ} (hc1 : 1 ≤ c)
    (hc : ∀ u, |deriv sT u| ≤ c ∧ |deriv (deriv sT) u| ≤ c) {a η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (ha : 0 ≤ a) :
    (∫ u, ‖k a η u‖) + (∫ u, ‖deriv (k a η) u‖) ^ (1 - θ) * (∫ u, ‖deriv (deriv (k a η)) u‖) ^ θ
      ≤ 2 * (13 * c ^ 2 * M a η * (a + η + 1)) * η ^ (-θ) := by
  set L := 13 * c ^ 2 * M a η * (a + η + 1)
  have hM : 0 < M a η := Real.exp_pos _
  have hA := integral_norm_k_le hη ha (a := a)
  have h1 := integral_norm_deriv_k_le hη ha hc1 hc (a := a)
  have h2 := integral_norm_deriv_deriv_k_le hη ha hc1 hc hη1 (a := a)
  have hw : 1 ≤ η ^ (-θ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hη hη1 (by linarith)
  have hcM : 0 ≤ c * M a η := by positivity
  have hc2 : c ≤ c ^ 2 := by nlinarith
  have hI1 : (∫ u, ‖deriv (k a η) u‖) ≤ L := by
    have : c * M a η ≤ c ^ 2 * M a η := by gcongr
    nlinarith
  have hLd : L = 13 * c ^ 2 * M a η * (a + η + 1) := rfl
  have hI2 : (∫ u, ‖deriv (deriv (k a η)) u‖) ≤ L / η := by
    rw [le_div_iff₀ hη]
    have e : (7 * c * M a η * (a + η) + 6 * c ^ 2 * M a η / η) * η
        = 7 * c * M a η * (a + η) * η + 6 * c ^ 2 * M a η := by field_simp
    have h3 : 7 * c * M a η * (a + η) * η ≤ 7 * c ^ 2 * M a η * (a + η + 1) := by
      have : c * M a η * (a + η) ≤ c ^ 2 * M a η * (a + η + 1) := by gcongr; linarith
      nlinarith [mul_nonneg hcM (by linarith : 0 ≤ a + η)]
    have h4 : 6 * c ^ 2 * M a η ≤ 6 * c ^ 2 * M a η * (a + η + 1) := by
      have : 0 ≤ c ^ 2 * M a η := by positivity
      nlinarith
    have h5 := mul_le_mul_of_nonneg_right h2 hη.le
    rw [e] at h5
    rw [hLd]; linarith
  have hB := rpow_mix (integral_nonneg fun _ => norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)
    hI1 hI2 hη hθ0 hθ1
  have hAL : (∫ u, ‖k a η u‖) ≤ L * η ^ (-θ) := by
    have hML : M a η * (a + η) ≤ L := by
      rw [hLd]
      have : 0 ≤ M a η * (a + η + 1) := by positivity
      have : 1 ≤ c ^ 2 := by nlinarith
      nlinarith [mul_nonneg hM.le (by linarith : 0 ≤ a + η + 1)]
    have hL0 : 0 ≤ L := (mul_nonneg hM.le (by linarith)).trans hML
    nlinarith [mul_le_mul_of_nonneg_left hw hL0]
  linarith

lemma exp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
  have h := Real.exp_one_lt_d9
  have e : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (1 / 2)]

lemma three_halves_le_log {x : ℝ} (hx : 16 ≤ x) : 3 / 2 ≤ Real.log x := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h := Real.exp_one_lt_d9
  have e : Real.exp (3 / 2) ≤ Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by norm_num)
  nlinarith [Real.exp_pos 1]

/-- Explicit form: under RH, `|ψ(x) - x| ≤ C x^{1/2+ε}` for `x ≥ 16`, for each `0 < ε ≤ 1`. -/
lemma psi_explicit (hRH : RiemannHypothesis) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ Cψ : ℝ, ∀ x : ℝ, 16 ≤ x → |Chebyshev.psi x - x| ≤ Cψ * x ^ ((1 : ℝ) / 2 + ε) := by
  obtain ⟨c, hc1, hc⟩ := exists_ramp_bound
  obtain ⟨D, hD, herr⟩ := err_bound hRH hε0 hε1
  set K := 52 * D * c ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  set q := 2 / ε with hq
  have hq0 : 0 ≤ q := by positivity
  refine ⟨5 + q + K * (q + 2), fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  set s := x ^ ((1 : ℝ) / 2) with hs
  set η := x ^ (-(1 : ℝ) / 2) with hηd
  set w := x ^ (ε / 2) with hw
  set ℓ := Real.log x with hℓ
  have hss : s * s = x := by rw [hs, ← Real.rpow_add hx0]; norm_num
  have hsη : s * η = 1 := by rw [hs, hηd, ← Real.rpow_add hx0]; norm_num
  have hs1 : 1 ≤ s := Real.one_le_rpow hx1 (by norm_num)
  have hη0 : 0 < η := Real.rpow_pos_of_pos hx0 _
  have hη1 : η ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
  have hw1 : 1 ≤ w := Real.one_le_rpow hx1 (by positivity)
  have hηw : η ^ (-ε) = w := by rw [hηd, ← Real.rpow_mul hx0.le]; congr 1; ring
  have hmain : x ^ ((1 : ℝ) / 2 + ε) = s * w * w := by
    rw [hs, hw, ← Real.rpow_add hx0, ← Real.rpow_add hx0]; congr 1; ring
  have hℓw : ℓ ≤ q * w := by
    have := Real.log_le_rpow_div hx0.le (by positivity : 0 < ε / 2)
    rw [hq]; rw [← hℓ, ← hw] at this
    calc ℓ ≤ w / (ε / 2) := this
      _ = 2 / ε * w := by field_simp
  have hℓ32 := three_halves_le_log hx
  rw [← hℓ] at hℓ32
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hsexp : Real.exp (ℓ / 2) = s := by rw [hs, Real.rpow_def_of_pos hx0]; congr 1; ring
  have hxη : x * η = s := by rw [← hss]; linear_combination s * hsη
  have hE := exp_half_le_two
  -- upper bound
  have hup : Chebyshev.psi x - x ≤ 2 * s + ℓ + 1 + K * s * (ℓ + 2) * w := by
    have h1 := psi_le_primeSum hη0 hx1
    rw [← hℓ] at h1
    have h2 := (abs_le.mp (herr ℓ η hη0 hℓ0)).2
    have h3 := main_upper hη0 hℓ0
    have hAB := AB_le hε0.le hε1 hc1 hc hη0 hη1 hℓ0
    rw [hηw] at hAB
    have hM : M ℓ η ≤ 2 * s := by
      rw [M, show (ℓ + η) / 2 = ℓ / 2 + η / 2 by ring, Real.exp_add, hsexp]
      have : Real.exp (η / 2) ≤ 2 :=
        (Real.exp_le_exp.mpr (by linarith)).trans hE
      nlinarith [Real.exp_pos (η / 2)]
    have hM0 : 0 ≤ M ℓ η := (Real.exp_pos _).le
    have hX : 13 * c ^ 2 * M ℓ η * (ℓ + η + 1) ≤ 13 * c ^ 2 * (2 * s) * (ℓ + 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hM (by positivity)) (by linarith) (by positivity)
        (by positivity)
    have hAB' : 2 * (13 * c ^ 2 * M ℓ η * (ℓ + η + 1)) * w ≤ 2 * (13 * c ^ 2 * (2 * s) * (ℓ + 2)) * w :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX (by norm_num)) (by linarith)
    have hDAB := mul_le_mul_of_nonneg_left (hAB.trans hAB') hD
    have hexp : Real.exp (ℓ + η) ≤ x + 2 * s := by
      rw [Real.exp_add, hℓ, Real.exp_log hx0]
      have := Real.abs_exp_sub_one_le (x := η) (by rw [abs_of_pos hη0]; exact hη1)
      rw [abs_of_pos hη0] at this
      have h := mul_le_mul_of_nonneg_left (abs_le.mp this).2 hx0.le
      linarith
    have : D * (2 * (13 * c ^ 2 * (2 * s) * (ℓ + 2)) * w) = K * s * (ℓ + 2) * w := by rw [hK]; ring
    linarith
  -- lower bound
  have hlo : x - Chebyshev.psi x ≤ s + 2 + ℓ + K * s * (ℓ + 2) * w := by
    have ha0 : 0 ≤ ℓ - η := by linarith
    have h1 := primeSum_le_psi hη0 hx1
    have h2 := (abs_le.mp (herr (ℓ - η) η hη0 ha0)).1
    have h3 := main_lower hη0 (by linarith : 1 / 2 ≤ ℓ - η)
    have hAB := AB_le hε0.le hε1 hc1 hc hη0 hη1 ha0
    rw [hηw] at hAB
    have hM : M (ℓ - η) η = s := by rw [M, sub_add_cancel, hsexp]
    rw [hM, sub_add_cancel] at hAB
    have hX : 13 * c ^ 2 * s * (ℓ + 1) ≤ 13 * c ^ 2 * (2 * s) * (ℓ + 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by linarith)
        (by positivity) (by positivity)
    have hAB' : 2 * (13 * c ^ 2 * s * (ℓ + 1)) * w ≤ 2 * (13 * c ^ 2 * (2 * s) * (ℓ + 2)) * w :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX (by norm_num)) (by linarith)
    have hDAB := mul_le_mul_of_nonneg_left (hAB.trans hAB') hD
    have hexp : x - s ≤ Real.exp (ℓ - η) := by
      rw [Real.exp_sub, hℓ, Real.exp_log hx0, le_div_iff₀ (Real.exp_pos _)]
      have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-η)) (Real.exp_pos η).le
      have e : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
      rw [e] at h
      have hxs : x - s = x * (1 - η) := by rw [← hxη]; ring
      rw [hxs]
      have h' := mul_le_mul_of_nonneg_left h hx0.le
      linarith
    have : D * (2 * (13 * c ^ 2 * (2 * s) * (ℓ + 2)) * w) = K * s * (ℓ + 2) * w := by rw [hK]; ring
    rw [sub_add_cancel] at h2
    linarith
  -- combine
  rw [hmain, abs_le]
  have hww : 1 ≤ w * w := one_le_mul_of_one_le_of_one_le hw1 hw1
  have hsww : s ≤ s * w * w := by
    rw [mul_assoc]; exact le_mul_of_one_le_right (by linarith) hww
  have h1 : 1 ≤ s * w * w := hs1.trans hsww
  have hw' : w ≤ s * w * w := by
    rw [mul_assoc]
    exact (le_mul_of_one_le_right (by linarith) hw1).trans
      (le_mul_of_one_le_left (by positivity) hs1)
  have h3 : ℓ ≤ q * (s * w * w) := hℓw.trans (by gcongr)
  have h4 : K * s * (ℓ + 2) * w ≤ K * (q + 2) * (s * w * w) := by
    have : ℓ + 2 ≤ (q + 2) * w := by
      have e : (q + 2) * w = q * w + 2 * w := by ring
      rw [e]; linarith
    have hKs : 0 ≤ K * s := by positivity
    calc K * s * (ℓ + 2) * w ≤ K * s * ((q + 2) * w) * w := by gcongr
      _ = K * (q + 2) * (s * w * w) := by ring
  have e : (5 + q + K * (q + 2)) * (s * w * w)
      = 5 * (s * w * w) + q * (s * w * w) + K * (q + 2) * (s * w * w) := by ring
  rw [e]
  constructor <;> linarith

/-- **von Koch (1901): the Riemann hypothesis implies `ψ(x) = x + O(x^{1/2+ε})` for every `ε > 0`.** -/
theorem psi_bound_of_riemannHypothesis (hRH : RiemannHypothesis) :
    ∀ ε > 0, (fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => x ^ ((1 : ℝ) / 2 + ε) := by
  intro ε hε
  obtain ⟨Cψ, hC⟩ := psi_explicit hRH (lt_min hε one_pos) (min_le_right ε 1)
  refine Asymptotics.IsBigO.of_bound |Cψ| ?_
  filter_upwards [eventually_ge_atTop 16] with x hx
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  refine (hC x hx).trans ?_
  have hle : x ^ ((1 : ℝ) / 2 + min ε 1) ≤ x ^ ((1 : ℝ) / 2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [min_le_left ε 1])
  have h0 : 0 ≤ x ^ ((1 : ℝ) / 2 + min ε 1) := Real.rpow_nonneg (by linarith) _
  calc Cψ * x ^ ((1 : ℝ) / 2 + min ε 1) ≤ |Cψ| * x ^ ((1 : ℝ) / 2 + min ε 1) :=
        mul_le_mul_of_nonneg_right (le_abs_self Cψ) h0
    _ ≤ |Cψ| * x ^ ((1 : ℝ) / 2 + ε) := mul_le_mul_of_nonneg_left hle (abs_nonneg Cψ)

/-- **The ψ criterion, both directions:** RH holds iff `ψ(x) = x + O(x^{1/2+ε})` for every `ε > 0`. -/
theorem riemannHypothesis_iff_psi_bound :
    RiemannHypothesis ↔ ∀ ε > 0, (fun x : ℝ => Chebyshev.psi x - x) =O[atTop]
      fun x : ℝ => x ^ ((1 : ℝ) / 2 + ε) :=
  ⟨psi_bound_of_riemannHypothesis, fun h => LeanClassics.Psi.riemannHypothesis_of_psi_bound h⟩

end LeanClassics.VonKoch
