/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/HorocycleUnfold.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import Mathlib

/-!
# Horocycle tangent, rung H3: unfolding the horocycle average of an incomplete Eisenstein series

For `ψ` continuous with `ψ(v) ≠ 0 → v ≥ a > 0`, the incomplete Eisenstein series on `SL₂(ℤ)\ℍ` is
`E(z | ψ) = ∑_{γ ∈ Γ_∞\Γ} ψ(Im γz)`. Here it is written over coset representatives (`Eh`): the identity coset gives
`ψ(y)`, and every other coset is listed once by its bottom row `(c, d)`, `c > 0`, `gcd(c, d) = 1` (`term`). That each
such term is `ψ(Im γz)` for some `γ ∈ SL(2, ℤ)` with that bottom row is `term_eq_psi_im` (Mathlib's
`ModularGroup.bottom_row_surj`, `im_smul_eq_div_normSq`); that the bottom rows `±(c, d)` index `Γ_∞\Γ` exactly is
the standard coset description and is NOT formalised here.

* **H3a** `integral_Eh`: `∫₀¹ E(x + iy | ψ) dx = ψ(y) + ∑_{c ≥ 1} (φ(c)/c) ∫_ℝ ψ(y / (u² + c²y²)) du`.
  All sums are finite for `y > 0` (`exists_finset_term`); for fixed `c` the sum over `d` coprime to `c` is split as
  `d = kc + r` (`Int.divModEquiv`) and periodised (`Integrable.hasSum_intervalIntegral_comp_add_int`), `unfold_c`.
* **H3b** `integral_Eh_X`: at `y = X⁻²`, the average is `ψ(X⁻²) + X⁻¹ ∑_{c ≥ 1} (φ(c)/c) g_ψ(c/X)` with
  `g_ψ(v) = ∫_ℝ ψ(1/(s² + v²)) ds` (`gW`).

So the horocycle equidistribution rate is a smoothed sum of `φ(c)/c` (Dirichlet series `ζ(s)/ζ(s + 1)`) with a weight
`g_ψ` that is even and in general NOT zero at `0`. It is not the `TestWeight` sum of `HorocycleTotient` (H1/H2); the
matching criterion for this sum is rung H4 (`problems/horocycle/attack.md`). Nothing here is claimed new: this is
the classical unfolding (Zagier 1981; statement from memory, not re-read).
-/

open Real Set Filter Topology MeasureTheory
open scoped MatrixGroups

noncomputable section

namespace LeanClassics.HorocycleUnfold


lemma card_coprime_fin (c : ℕ) (v : ℝ) :
    ∑ r : Fin c, (if Nat.Coprime c r then v else 0) = c.totient * v := by
  rw [Fin.sum_univ_eq_sum_range (fun r => if Nat.Coprime c r then v else 0) c, Finset.sum_ite,
    Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, Nat.totient_eq_card_coprime]

/-- Unfolding at one modulus `c`: summing `∫₀¹ h(cx + d) dx` over `d` coprime to `c` gives `φ(c)/c ∫ h`. -/
lemma unfold_c {h : ℝ → ℝ} (hint : Integrable h) {c : ℕ} (hc : 0 < c) :
    HasSum (fun d : ℤ => if Int.gcd c d = 1 then ∫ x in (0:ℝ)..1, h (c * x + d) else 0)
      ((c.totient : ℝ) * ((c : ℝ)⁻¹ * ∫ u, h u)) := by
  have : NeZero c := ⟨hc.ne'⟩
  have hc' : (0:ℝ) < c := Nat.cast_pos.mpr hc
  have hscale : ∀ r : ℝ, ∫ x, h (c * x + r) = (c:ℝ)⁻¹ * ∫ u, h u := by
    intro r
    have := MeasureTheory.Measure.integral_comp_mul_left (fun y => h (y + r)) (c:ℝ)
    rw [this, integral_add_right_eq_self, abs_of_pos (inv_pos.mpr hc'), smul_eq_mul]
  have hk : ∀ r : ℝ, HasSum (fun k : ℤ => ∫ x in (0:ℝ)..1, h (c * (x + k) + r))
      ((c:ℝ)⁻¹ * ∫ u, h u) := by
    intro r
    rw [← hscale r]
    exact Integrable.hasSum_intervalIntegral_comp_add_int (f := fun x => h (c * x + r))
      ((hint.comp_add_right r).comp_mul_left' hc'.ne')
  set e := Int.divModEquiv c
  rw [← e.symm.hasSum_iff]
  -- the function on ℤ × Fin c
  have hG : (fun d : ℤ => if Int.gcd c d = 1 then ∫ x in (0:ℝ)..1, h (c * x + d) else 0) ∘ e.symm =
      fun p : ℤ × Fin c => ∑ r : Fin c, if p.2 = r then
        (if Nat.Coprime c r then ∫ x in (0:ℝ)..1, h (c * (x + p.1) + (r : ℕ)) else 0) else 0 := by
    funext p
    rw [Finset.sum_ite_eq]
    simp only [Function.comp_apply, Finset.mem_univ, if_true, e, Int.divModEquiv_symm_apply]
    have hg : Int.gcd (c : ℤ) (p.1 * c + ((p.2 : ℕ) : ℤ)) = Nat.gcd c p.2 := by
      rw [Int.gcd_mul_right_add_right]; exact Int.gcd_natCast_natCast _ _
    rw [hg]
    by_cases hcop : Nat.Coprime c p.2
    · rw [if_pos (show Nat.gcd c p.2 = 1 from hcop), if_pos hcop]
      congr 1; funext x; congr 1; push_cast; ring
    · rw [if_neg (show ¬ Nat.gcd c p.2 = 1 from hcop), if_neg hcop]
  rw [hG, ← card_coprime_fin]
  refine hasSum_sum (s := Finset.univ) (f := fun (r : Fin c) (p : ℤ × Fin c) => if p.2 = r then
    (if Nat.Coprime c r then ∫ x in (0:ℝ)..1, h (c * (x + p.1) + (r : ℕ)) else 0) else 0)
    (a := fun r => if Nat.Coprime c r then (c:ℝ)⁻¹ * ∫ u, h u else 0) (fun r _ => ?_)
  have hinj : Function.Injective (fun k : ℤ => (k, r)) := fun a b h => (Prod.mk.inj h).1
  rw [← hinj.hasSum_iff]
  · by_cases hcop : Nat.Coprime c r
    · simp only [Function.comp_def, if_pos hcop]
      exact hk _
    · simp only [Function.comp_def, hcop, if_false, ite_self]
      exact hasSum_zero
  · intro p hp
    have : p.2 ≠ r := fun h => hp ⟨p.1, by ext <;> simp [h]⟩
    simp [this]


/-- One term of the incomplete Eisenstein series at `z = x + iy`: the coset of the bottom row `(c, d)`,
`c > 0`, `gcd(c, d) = 1`, contributes `ψ(Im γz) = ψ(y / ((cx + d)² + (cy)²))`. -/
def term (ψ : ℝ → ℝ) (x y : ℝ) (p : ℕ × ℤ) : ℝ :=
  if 0 < p.1 ∧ Int.gcd p.1 p.2 = 1 then ψ (y / ((p.1 * x + p.2) ^ 2 + (p.1 * y) ^ 2)) else 0

/-- The incomplete Eisenstein series `E(x + iy | ψ) = ∑_{Γ_∞\Γ} ψ(Im γz)`: the identity coset gives `ψ(y)`, the
others are the bottom rows `(c, d)` with `c > 0`, `gcd(c, d) = 1`. -/
def Eh (ψ : ℝ → ℝ) (x y : ℝ) : ℝ := ψ y + ∑' p : ℕ × ℤ, term ψ x y p

lemma exists_finset_term {ψ : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (hb : ∀ v, ψ v ≠ 0 → a ≤ v) {y : ℝ}
    (hy : 0 < y) : ∃ S : Finset (ℕ × ℤ), ∀ x ∈ Icc (0:ℝ) 1, ∀ p ∉ S, term ψ x y p = 0 := by
  set N0 := ⌈1 / (a * y)⌉₊
  set D := ⌈(N0 : ℝ) + 1 + y / a⌉₊
  refine ⟨Finset.Icc 0 N0 ×ˢ Finset.Icc (-(D:ℤ)) D, fun x hx p hp => ?_⟩
  unfold term
  split_ifs with hc
  · by_contra hψ
    have hv := hb _ hψ
    obtain ⟨hc0, -⟩ := hc
    have hc1 : (1:ℝ) ≤ p.1 := by exact_mod_cast hc0
    set u : ℝ := p.1 * x + p.2
    have hQ : 0 < u ^ 2 + (p.1 * y) ^ 2 := by positivity
    rw [le_div_iff₀ hQ] at hv
    have hu2 : a * u ^ 2 ≤ y := by nlinarith [sq_nonneg (p.1 * y), ha]
    have hcy : a * (p.1 * y) ^ 2 ≤ y := by nlinarith [sq_nonneg u]
    -- c ≤ N0
    have hcN : (p.1 : ℝ) ≤ N0 := by
      have h1 : (p.1 : ℝ) * (a * y) ≤ 1 := by
        have : a * (p.1 * y) ^ 2 = (p.1 * (a * y)) * (p.1 * y) := by ring
        nlinarith [mul_pos ha hy]
      have h2 : (p.1 : ℝ) ≤ 1 / (a * y) := by rw [le_div_iff₀ (mul_pos ha hy)]; exact h1
      exact h2.trans (Nat.le_ceil _)
    -- |d| ≤ D
    have hu : |u| ≤ 1 + y / a := by
      have : u ^ 2 ≤ y / a := by rw [le_div_iff₀ ha]; linarith
      rcases le_or_gt (|u|) 1 with h | h
      · have : 0 ≤ y / a := by positivity
        linarith
      · have : |u| ≤ u ^ 2 := by rw [← sq_abs]; nlinarith
        linarith
    have hd : |(p.2 : ℝ)| ≤ D := by
      have e : (p.2 : ℝ) = u - p.1 * x := by simp only [u]; ring
      rw [e]
      have hx0 : 0 ≤ x := hx.1
      have hx1 : x ≤ 1 := hx.2
      have hcx : |(p.1 : ℝ) * x| ≤ N0 := by
        rw [abs_of_nonneg (by positivity)]; nlinarith
      calc |u - p.1 * x| ≤ |u| + |(p.1 : ℝ) * x| := abs_sub _ _
        _ ≤ 1 + y / a + N0 := by linarith
        _ ≤ D := by linarith [Nat.le_ceil ((N0 : ℝ) + 1 + y / a)]
    apply hp
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    refine ⟨⟨Nat.zero_le _, by exact_mod_cast hcN⟩, ?_, ?_⟩
    · have := (abs_le.mp hd).1
      exact_mod_cast this
    · have := (abs_le.mp hd).2
      exact_mod_cast this
  · rfl

lemma continuous_term {ψ : ℝ → ℝ} (hψ : Continuous ψ) {y : ℝ} (hy : 0 < y) (p : ℕ × ℤ) :
    Continuous (fun x => term ψ x y p) := by
  unfold term
  split_ifs with h
  · have hc : (0:ℝ) < p.1 := by exact_mod_cast h.1
    exact hψ.comp (continuous_const.div (by fun_prop) (fun x => by positivity))
  · exact continuous_const

lemma integrable_hc {ψ : ℝ → ℝ} (hψ : Continuous ψ) {a : ℝ} (ha : 0 < a)
    (hb : ∀ v, ψ v ≠ 0 → a ≤ v) {y : ℝ} (hy : 0 < y) (c : ℕ) (hc : 0 < c) :
    Integrable (fun u : ℝ => ψ (y / (u ^ 2 + (c * y) ^ 2))) := by
  have hc' : (0:ℝ) < c := by exact_mod_cast hc
  have hcont : Continuous (fun u : ℝ => ψ (y / (u ^ 2 + (c * y) ^ 2))) :=
    hψ.comp (continuous_const.div (by fun_prop) (fun u => by positivity))
  refine hcont.integrable_of_hasCompactSupport (HasCompactSupport.intro
    (isCompact_Icc (a := -(1 + y / a)) (b := 1 + y / a)) (fun u hu => ?_))
  by_contra hψu
  have hv := hb _ hψu
  have hQ : 0 < u ^ 2 + (c * y) ^ 2 := by positivity
  rw [le_div_iff₀ hQ] at hv
  have hu2 : u ^ 2 ≤ y / a := by
    rw [le_div_iff₀ ha]; nlinarith [sq_nonneg ((c:ℝ) * y)]
  apply hu
  rw [mem_Icc, ← abs_le]
  rcases le_or_gt (|u|) 1 with h | h
  · have : 0 ≤ y / a := by positivity
    linarith
  · have : |u| ≤ u ^ 2 := by rw [← sq_abs]; nlinarith
    linarith

/-- **H3a, the unfolding.** The average of `E(· + iy | ψ)` over the closed horocycle of height `y` is
`ψ(y) + ∑_{c ≥ 1} φ(c)/c ∫_ℝ ψ(y / (u² + c² y²)) du`. -/
theorem integral_Eh {ψ : ℝ → ℝ} (hψ : Continuous ψ) {a : ℝ} (ha : 0 < a)
    (hb : ∀ v, ψ v ≠ 0 → a ≤ v) {y : ℝ} (hy : 0 < y) :
    ∫ x in (0:ℝ)..1, Eh ψ x y =
      ψ y + ∑' c : ℕ, (c.totient : ℝ) * ((c : ℝ)⁻¹ * ∫ u, ψ (y / (u ^ 2 + (c * y) ^ 2))) := by
  obtain ⟨S, hS⟩ := exists_finset_term ha hb hy
  have hEq : EqOn (fun x => Eh ψ x y) (fun x => ψ y + ∑ p ∈ S, term ψ x y p) (uIcc 0 1) := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    simp only [Eh]
    rw [tsum_eq_sum (fun p hp => hS x hx p hp)]
  rw [intervalIntegral.integral_congr hEq, intervalIntegral.integral_add intervalIntegrable_const
    (by exact (continuous_finset_sum _ (fun p _ => continuous_term hψ hy p)).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_finsetSum
      (fun p _ => (continuous_term hψ hy p).intervalIntegrable _ _)]
  simp only [sub_zero, one_smul]
  congr 1
  set I : ℕ × ℤ → ℝ := fun p => ∫ x in (0:ℝ)..1, term ψ x y p with hI
  have hI0 : ∀ p ∉ S, I p = 0 := by
    intro p hp
    simp only [hI]
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (fun x hx => by
      rw [uIcc_of_le zero_le_one] at hx; exact hS x hx p hp), intervalIntegral.integral_zero]
  have hsum : Summable I := summable_of_ne_finset_zero hI0
  rw [← tsum_eq_sum (L := SummationFilter.unconditional (ℕ × ℤ)) hI0, hsum.tsum_prod]
  congr 1
  funext c
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp [hI, term]
  · rw [← (unfold_c (integrable_hc hψ ha hb hy c hc) hc).tsum_eq]
    congr 1
    funext d
    simp only [hI, term, hc, true_and]
    split_ifs <;> simp

/-- The weight of the unfolded sum: `g_ψ(v) = ∫_ℝ ψ(1 / (s² + v²)) ds`. -/
def gW (ψ : ℝ → ℝ) (v : ℝ) : ℝ := ∫ s, ψ (1 / (s ^ 2 + v ^ 2))

lemma integral_rescale (ψ : ℝ → ℝ) {y : ℝ} (hy : 0 < y) (c : ℕ) :
    ∫ u, ψ (y / (u ^ 2 + (c * y) ^ 2)) = √y * gW ψ (c * √y) := by
  have hs : 0 < √y := Real.sqrt_pos.mpr hy
  have h := MeasureTheory.Measure.integral_comp_mul_left
    (fun u : ℝ => ψ (y / (u ^ 2 + (c * y) ^ 2))) (√y)
  rw [abs_of_pos (inv_pos.mpr hs), smul_eq_mul] at h
  have e : ∀ s : ℝ, ψ (y / ((√y * s) ^ 2 + (c * y) ^ 2)) = ψ (1 / (s ^ 2 + (c * √y) ^ 2)) := by
    intro s
    congr 1
    have hy2 : (√y) ^ 2 = y := Real.sq_sqrt hy.le
    have : (√y * s) ^ 2 + (c * y) ^ 2 = y * (s ^ 2 + (c * √y) ^ 2) := by
      rw [mul_pow, mul_pow, mul_pow, hy2]; ring
    rw [this, div_mul_cancel_left₀ hy.ne', one_div]
  simp only [e] at h
  unfold gW
  rw [h]; field_simp

/-- **H3b.** At height `y = X⁻²` the horocycle average is `ψ(X⁻²) + X⁻¹ ∑_{c ≥ 1} (φ(c)/c) g_ψ(c/X)`. -/
theorem integral_Eh_X {ψ : ℝ → ℝ} (hψ : Continuous ψ) {a : ℝ} (ha : 0 < a)
    (hb : ∀ v, ψ v ≠ 0 → a ≤ v) {X : ℝ} (hX : 0 < X) :
    ∫ x in (0:ℝ)..1, Eh ψ x (1 / X ^ 2) =
      ψ (1 / X ^ 2) + X⁻¹ * ∑' c : ℕ, ((c.totient : ℝ) / c) * gW ψ (c / X) := by
  have hy : (0:ℝ) < 1 / X ^ 2 := by positivity
  have hsq : √(1 / X ^ 2) = X⁻¹ := by
    rw [one_div, Real.sqrt_inv, Real.sqrt_sq hX.le]
  rw [integral_Eh hψ ha hb hy, ← tsum_mul_left]
  congr 1
  congr 1
  funext c
  rw [integral_rescale ψ hy c, hsq, div_eq_mul_inv (c : ℝ) X, mul_comm (c:ℝ) X⁻¹]
  ring

open UpperHalfPlane in
/-- **H3c.** Each term of `Eh` is `ψ(Im γz)` for an element `γ ∈ SL(2, ℤ)` with that bottom row. -/
lemma im_smul_eq_term_arg (g : SL(2, ℤ)) (z : ℍ) :
    (g • z).im = z.im / (((g 1 0 : ℝ) * z.re + (g 1 1 : ℝ)) ^ 2 + ((g 1 0 : ℝ) * z.im) ^ 2) := by
  rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply, Complex.normSq_apply]
  congr 1
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    Complex.add_im, Complex.mul_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  ring

open UpperHalfPlane in
/-- For every bottom row `(c, d)` with `c > 0` and `gcd(c, d) = 1` there is `γ ∈ SL(2, ℤ)` with that bottom row,
and then `term ψ x y (c, d) = ψ(Im(γ(x + iy)))`. -/
lemma term_eq_psi_im (ψ : ℝ → ℝ) (z : ℍ) (c : ℕ) (d : ℤ) (hc : 0 < c) (hcd : Int.gcd c d = 1) :
    ∃ g : SL(2, ℤ), g 1 0 = c ∧ g 1 1 = d ∧ term ψ z.re z.im (c, d) = ψ ((g • z).im) := by
  have hcop : IsCoprime ((c : ℤ)) d := Int.isCoprime_iff_gcd_eq_one.mpr hcd
  obtain ⟨g, -, hg⟩ := ModularGroup.bottom_row_surj (R := ℤ) (show ![(c:ℤ), d] ∈
    {cd : Fin 2 → ℤ | IsCoprime (cd 0) (cd 1)} from hcop)
  have h0 : g 1 0 = c := by simpa using congrFun hg 0
  have h1 : g 1 1 = d := by simpa using congrFun hg 1
  refine ⟨g, h0, h1, ?_⟩
  rw [im_smul_eq_term_arg, h0, h1]
  simp only [term, hc, hcd, and_self, if_true]
  push_cast; rfl

end LeanClassics.HorocycleUnfold
