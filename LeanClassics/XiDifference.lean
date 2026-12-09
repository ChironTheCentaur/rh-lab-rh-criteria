/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/XiDifference.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
Differenced ξ (Lagarias, "Zero spacing distributions for differenced L-functions", Acta Arith. 120 (2005)
159-184, arXiv:math/0601653): for real h ≠ 0, A_h(s) = ½(ξ(s + h) + ξ(s − h)) and
B_h(s) = (1/2i)(ξ(s + h) − ξ(s − h)). Lagarias shows that under RH all zeros of A_h and B_h lie on the critical
line for every h ≠ 0 (and unconditionally for |h| ≥ 1/2, which is NOT formalized here). The engine is the
de Branges / Hermite–Biehler inequality |ξ(s − h)| < |ξ(s + h)| for Re s > 1/2, h > 0.

Here, as equivalences (the converses are elementary and ours; Lagarias states only the RH ⇒ direction):

* `riemannHypothesis_iff_norm_xi_sub_lt`: RH ⟺ for every h > 0 and Re s > 1/2, |ξ(s − h)| < |ξ(s + h)|.
* `riemannHypothesis_iff_hermiteBiehler`: RH ⟺ for every h > 0, E_h(z) = ξ(1/2 + h − iz) is a de Branges
  (Hermite–Biehler) function: |E_h^#(z)| < |E_h(z)| for Im z > 0, E^#(z) = conj E(conj z).
* `riemannHypothesis_iff_differenced_zeros`: RH ⟺ for every h > 0 and every unimodular c, every zero of
  ξ(s + h) − c ξ(s − h) lies on Re s = 1/2. c = −1 and c = 1 are Lagarias's A_h and B_h
  (`re_eq_half_of_A_eq_zero`, `re_eq_half_of_B_eq_zero`).

The converses need only arbitrarily small h (`rh_of_norm_xi_sub_lt`, `rh_of_differenced_zeros`).
`norm_xi_sub_eq_norm_xi_add_of_re_eq_half` shows the strict inequality fails on Re s = 1/2 (equality there),
so the open half-plane is sharp.

Route. (⇒) Under RH, Sondow–Dumitrescu (`strictMonoOn_norm_xi_Ici`) makes σ ↦ |ξ(σ + it)| strictly increasing
on σ ≥ 1/2, and |ξ(σ + it)| = |ξ(1 − σ + it)|; with σ > 1/2, h > 0 both σ − h and 1 − σ + h are below σ + h.
A zero of ξ(s + h) − c ξ(s − h) with |c| = 1 gives |ξ(s + h)| = |ξ(s − h)|, impossible off the line (use
s ↦ 1 − s on the left). (⇐) A zero ρ with Re ρ > 1/2 and 0 < h < Re ρ − 1/2: s = ρ − h breaks the inequality;
for the zeros form, x ↦ |ξ(ρ + x)| − |ξ(ρ + x − 2h)| is ≤ 0 at 0 and ≥ 0 at 2h, so by the intermediate value
theorem some s = ρ − h + x, Re s ≥ Re ρ − h > 1/2, has |ξ(s + h)| = |ξ(s − h)|, a zero for a unimodular c.
-/
import LeanClassics.XiMonotoneFull

open Complex ComplexConjugate

noncomputable section

namespace LeanClassics.XiDifference

open LeanClassics.Lagarias LeanClassics.SondowDumitrescu

/-- No zero of ξ in Re s > 1/2 implies RH. -/
lemma rh_of_xi_ne_zero (h : ∀ s : ℂ, 1 / 2 < s.re → ξ s ≠ 0) : RiemannHypothesis := by
  refine LeanClassics.Psi.rh_of_no_zeros fun s hs _ hz => ?_
  rcases le_or_gt 1 s.re with h1 | h1
  · exact riemannZeta_ne_zero_of_one_le_re h1 hz
  have hnt : Zeta23.IsNontrivialZero s := ⟨hz, by linarith, h1⟩
  exact h s hs ((Zeta23.XiPrime.ZeroFree.xi_eq_zero_iff s).mpr hnt)

lemma xi_one_sub' (s : ℂ) : ξ (1 - s) = ξ s := by
  rw [ξ_eq, Zeta23.XiPrime.xi_one_sub]

lemma norm_xi_one_sub_conj (s : ℂ) : ‖ξ (1 - conj s)‖ = ‖ξ s‖ := by
  rw [xi_one_sub', ξ_eq, Zeta23.XiPrime.xi_conj, Complex.norm_conj]

lemma eq_re_add_im (s : ℂ) (a : ℝ) : s + a = ((s.re + a : ℝ) : ℂ) + s.im * I := by
  apply Complex.ext <;> simp

lemma eq_re_sub_im (s : ℂ) (a : ℝ) : s - a = ((s.re - a : ℝ) : ℂ) + s.im * I := by
  apply Complex.ext <;> simp

/-- On the critical line the two sides are equal, so the strict inequality needs Re s > 1/2. -/
theorem norm_xi_sub_eq_norm_xi_add_of_re_eq_half {s : ℂ} (hs : s.re = 1 / 2) (h : ℝ) :
    ‖ξ (s - h)‖ = ‖ξ (s + h)‖ := by
  rw [← norm_xi_one_sub_conj (s + h)]
  congr 2
  apply Complex.ext
  · simp; linarith
  · simp

/-- **Lagarias (2005), the de Branges inequality.** RH ⇒ |ξ(s − h)| < |ξ(s + h)| for h > 0, Re s > 1/2. -/
theorem norm_xi_sub_lt_norm_xi_add (hRH : RiemannHypothesis) {h : ℝ} (hh : 0 < h) {s : ℂ}
    (hs : 1 / 2 < s.re) : ‖ξ (s - h)‖ < ‖ξ (s + h)‖ := by
  have hmono := strictMonoOn_norm_xi_Ici (fun ρ hρ => (re_eq_half_of_rh hRH hρ).le) s.im
  rw [eq_re_add_im s h]
  rcases le_or_gt (1 / 2) (s.re - h) with h1 | h1
  · rw [eq_re_sub_im s h]
    exact hmono (Set.mem_Ici.mpr h1) (Set.mem_Ici.mpr (by linarith)) (by linarith)
  · rw [eq_re_sub_im s h, norm_xi_reflect]
    exact hmono (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) (by linarith)

/-- The converse, from arbitrarily small h only. -/
theorem rh_of_norm_xi_sub_lt
    (H : ∀ ε : ℝ, 0 < ε → ∃ h : ℝ, 0 < h ∧ h < ε ∧
      ∀ s : ℂ, 1 / 2 < s.re → ‖ξ (s - h)‖ < ‖ξ (s + h)‖) :
    RiemannHypothesis := by
  refine rh_of_xi_ne_zero fun ρ hρ h0 => ?_
  obtain ⟨h, hh, hlt, hH⟩ := H (ρ.re - 1 / 2) (by linarith)
  have := hH (ρ - h) (by simp; linarith)
  rw [sub_add_cancel, h0, norm_zero] at this
  exact (norm_nonneg _).not_gt this

/-- **RH ⟺ |ξ(s − h)| < |ξ(s + h)| for every h > 0 and Re s > 1/2.** -/
theorem riemannHypothesis_iff_norm_xi_sub_lt :
    RiemannHypothesis ↔
      ∀ h : ℝ, 0 < h → ∀ s : ℂ, 1 / 2 < s.re → ‖ξ (s - h)‖ < ‖ξ (s + h)‖ :=
  ⟨fun hRH _ hh _ hs => norm_xi_sub_lt_norm_xi_add hRH hh hs,
   fun H => rh_of_norm_xi_sub_lt fun ε hε => ⟨ε / 2, by linarith, by linarith, H _ (by linarith)⟩⟩

/-! ### The Hermite–Biehler (de Branges) form -/

/-- E_h(z) = ξ(1/2 + h − iz). -/
def E (h : ℝ) (z : ℂ) : ℂ := ξ (1 / 2 + h - I * z)

lemma E_eq (h : ℝ) (z : ℂ) : E h z = ξ ((1 / 2 - I * z) + h) := by
  unfold E; congr 1; ring

lemma conj_E_conj (h : ℝ) (z : ℂ) : conj (E h (conj z)) = ξ ((1 / 2 - I * z) - h) := by
  unfold E
  rw [ξ_eq, ← Zeta23.XiPrime.xi_conj, ← ξ_eq, ← xi_one_sub']
  congr 1
  apply Complex.ext <;> simp; ring

/-- **RH ⟺ every E_h (h > 0) is Hermite–Biehler:** |E_h^#(z)| < |E_h(z)| on Im z > 0. -/
theorem riemannHypothesis_iff_hermiteBiehler :
    RiemannHypothesis ↔
      ∀ h : ℝ, 0 < h → ∀ z : ℂ, 0 < z.im → ‖conj (E h (conj z))‖ < ‖E h z‖ := by
  rw [riemannHypothesis_iff_norm_xi_sub_lt]
  refine ⟨fun H h hh z hz => ?_, fun H h hh s hs => ?_⟩
  · rw [conj_E_conj, E_eq]
    exact H h hh _ (by simp; linarith)
  · have := H h hh (I * (s - 1 / 2)) (by simp; linarith)
    rw [conj_E_conj, E_eq] at this
    have e : (1 / 2 : ℂ) - I * (I * (s - 1 / 2)) = s := by
      rw [← mul_assoc, I_mul_I]; ring
    rwa [e] at this

/-! ### Zeros of the differenced functions -/

/-- RH ⇒ every zero of ξ(s + h) − c ξ(s − h), h > 0, |c| = 1, lies on Re s = 1/2. -/
theorem re_eq_half_of_xi_add_eq (hRH : RiemannHypothesis) {h : ℝ} (hh : 0 < h) {c : ℂ}
    (hc : ‖c‖ = 1) {s : ℂ} (hs : ξ (s + h) = c * ξ (s - h)) : s.re = 1 / 2 := by
  have hn : ‖ξ (s + h)‖ = ‖ξ (s - h)‖ := by rw [hs, norm_mul, hc, one_mul]
  rcases lt_trichotomy s.re (1 / 2) with hlt | heq | hgt
  · exfalso
    have := norm_xi_sub_lt_norm_xi_add hRH hh (s := 1 - s) (by simp; linarith)
    rw [show (1 : ℂ) - s - h = 1 - (s + h) by ring, show (1 : ℂ) - s + h = 1 - (s - h) by ring,
      xi_one_sub', xi_one_sub', hn] at this
    exact lt_irrefl _ this
  · exact heq
  · exfalso
    have := norm_xi_sub_lt_norm_xi_add hRH hh hgt
    rw [hn] at this
    exact lt_irrefl _ this

/-- **Lagarias (2005), A_h.** RH ⇒ the zeros of ξ(s + h) + ξ(s − h) (h > 0) lie on Re s = 1/2. -/
theorem re_eq_half_of_A_eq_zero (hRH : RiemannHypothesis) {h : ℝ} (hh : 0 < h) {s : ℂ}
    (hs : ξ (s + h) + ξ (s - h) = 0) : s.re = 1 / 2 :=
  re_eq_half_of_xi_add_eq hRH hh (c := -1) (by simp) (by linear_combination hs)

/-- **Lagarias (2005), B_h.** RH ⇒ the zeros of ξ(s + h) − ξ(s − h) (h > 0) lie on Re s = 1/2. -/
theorem re_eq_half_of_B_eq_zero (hRH : RiemannHypothesis) {h : ℝ} (hh : 0 < h) {s : ℂ}
    (hs : ξ (s + h) - ξ (s - h) = 0) : s.re = 1 / 2 :=
  re_eq_half_of_xi_add_eq hRH hh (c := 1) (by simp) (by linear_combination hs)

/-- The converse, from arbitrarily small h only. -/
theorem rh_of_differenced_zeros
    (H : ∀ ε : ℝ, 0 < ε → ∃ h : ℝ, 0 < h ∧ h < ε ∧
      ∀ c : ℂ, ‖c‖ = 1 → ∀ s : ℂ, ξ (s + h) = c * ξ (s - h) → s.re = 1 / 2) :
    RiemannHypothesis := by
  refine rh_of_xi_ne_zero fun ρ hρ h0 => ?_
  obtain ⟨h, hh, hlt, hH⟩ := H (ρ.re - 1 / 2) (by linarith)
  have hd : Continuous ξ := Zeta23.XiPrime.xi_differentiable.continuous
  let f : ℝ → ℝ := fun x => ‖ξ (ρ + x)‖ - ‖ξ (ρ + x - 2 * h)‖
  have hcont : Continuous f := by
    have h1 : Continuous fun x : ℝ => ξ (ρ + x) :=
      hd.comp (continuous_const.add Complex.continuous_ofReal)
    have h2 : Continuous fun x : ℝ => ξ (ρ + x - 2 * h) :=
      hd.comp ((continuous_const.add Complex.continuous_ofReal).sub continuous_const)
    exact h1.norm.sub h2.norm
  have hf0 : f 0 ≤ 0 := by simp [f, h0]
  have hf1 : 0 ≤ f (2 * h) := by
    have : ρ + ((2 * h : ℝ) : ℂ) - 2 * h = ρ := by push_cast; ring
    simp only [f, this, h0, norm_zero, sub_zero]
    exact norm_nonneg _
  obtain ⟨x, hx, hfx⟩ :=
    intermediate_value_Icc (by linarith : (0 : ℝ) ≤ 2 * h) hcont.continuousOn ⟨hf0, hf1⟩
  set s : ℂ := ρ - h + x with hs_def
  have es1 : s + h = ρ + x := by rw [hs_def]; ring
  have es2 : s - h = ρ + x - 2 * h := by rw [hs_def]; ring
  have hn : ‖ξ (s + h)‖ = ‖ξ (s - h)‖ := by
    rw [es1, es2]; simp only [f] at hfx; linarith
  have hre : s.re ≠ 1 / 2 := by
    rw [hs_def]; simp; linarith [hx.1]
  by_cases hz : ξ (s - h) = 0
  · refine hre (hH 1 (by simp) s ?_)
    rw [hz, mul_zero]
    exact norm_eq_zero.mp (by rw [hn, hz, norm_zero])
  · refine hre (hH (ξ (s + h) / ξ (s - h)) ?_ s ?_)
    · rw [norm_div, hn, div_self (norm_ne_zero_iff.mpr hz)]
    · rw [div_mul_cancel₀ _ hz]

/-- **RH ⟺ for every h > 0 and every unimodular c, the zeros of ξ(s + h) − c ξ(s − h) lie on Re s = 1/2.** -/
theorem riemannHypothesis_iff_differenced_zeros :
    RiemannHypothesis ↔
      ∀ h : ℝ, 0 < h → ∀ c : ℂ, ‖c‖ = 1 → ∀ s : ℂ, ξ (s + h) = c * ξ (s - h) → s.re = 1 / 2 :=
  ⟨fun hRH _ hh _ hc _ hs => re_eq_half_of_xi_add_eq hRH hh hc hs,
   fun H => rh_of_differenced_zeros fun ε hε => ⟨ε / 2, by linarith, by linarith, H _ (by linarith)⟩⟩

end LeanClassics.XiDifference
