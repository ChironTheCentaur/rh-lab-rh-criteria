/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/Farey.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
Landau's and Franel's criteria (1924), sufficient directions. Let F_N be the Farey fractions of
order N in (0, 1], r_1 < … < r_Φ (Φ = |F_N|), and δ_ν = r_ν − ν/Φ.
* Landau: if ∑_ν |δ_ν| = O(N^{1/2+ε}) for every ε > 0, then RH.
* Franel: if ∑_ν δ_ν² = O(N^{−1+ε}) for every ε > 0, then RH.

Proof. The map a/q ↦ e(a/q) = exp(2πi a/q) is a bijection from the Farey fractions with
denominator q onto the primitive q-th roots of unity, whose sum is μ(q) (the q-th roots of unity sum
to [q = 1], and Möbius inversion over the decomposition into primitive d-th roots, d ∣ q). Hence
∑_ν e(r_ν) = M(N). Since ∑_ν e(ν/Φ) = 0 for Φ ≥ 2 and |e(x) − e(y)| ≤ 2π|x − y|,
|M(N)| ≤ 2π ∑_ν |δ_ν|, and Littlewood's criterion (`Mertens.littlewood_criterion`) gives RH.
Franel's form follows by Cauchy–Schwarz with Φ ≤ N². The converses (RH ⇒ these bounds, via
Franel's identity) are not proved here.
-/
import LeanClassics.MertensCriterion
import Mathlib.RingTheory.RootsOfUnity.Complex

open Complex Filter Asymptotics Finset
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace LeanClassics.Farey

/-- The Farey fractions of order `N` in `(0, 1]`: `a/q` with `1 ≤ a ≤ q ≤ N`, `gcd(a, q) = 1`. -/
def farey (N : ℕ) : Finset ℚ :=
  (Icc 1 N).biUnion fun q => ((Icc 1 q).filter fun a => Nat.Coprime a q).image
    fun a : ℕ => (a : ℚ) / q

/-- `e(x) = exp(2πix)`. -/
def e (x : ℚ) : ℂ := Complex.exp (2 * Real.pi * I * (x : ℂ))

lemma mem_farey {N : ℕ} {x : ℚ} :
    x ∈ farey N ↔ ∃ q, (1 ≤ q ∧ q ≤ N) ∧ ∃ a, ((1 ≤ a ∧ a ≤ q) ∧ Nat.Coprime a q) ∧
      (a : ℚ) / q = x := by
  simp [farey]

/-- The `q`-th roots of unity sum to `0` for `q > 1`. -/
lemma sum_nthRoots {q : ℕ} (hq : 1 < q) : ∑ z ∈ Polynomial.nthRootsFinset q (1 : ℂ), z = 0 := by
  have hζ := Complex.isPrimitiveRoot_exp q (by omega)
  set ζ := Complex.exp (2 * Real.pi * I / q)
  have hne : ζ ≠ 1 := hζ.ne_one hq
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  have hq0 : 0 < q := by omega
  have hS : ∑ z ∈ Polynomial.nthRootsFinset q (1 : ℂ), z =
      ζ * ∑ z ∈ Polynomial.nthRootsFinset q (1 : ℂ), z := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (fun z => ζ⁻¹ * z) (fun z => ζ * z) ?_ ?_ ?_ ?_ ?_
    · intro z hz
      rw [Polynomial.mem_nthRootsFinset hq0] at hz ⊢
      rw [mul_pow, inv_pow, hζ.pow_eq_one, hz, inv_one, one_mul]
    · intro z hz
      rw [Polynomial.mem_nthRootsFinset hq0] at hz ⊢
      rw [mul_pow, hζ.pow_eq_one, hz, one_mul]
    · intro z _; field_simp
    · intro z _; field_simp
    · intro z _; field_simp
  have : (1 - ζ) * ∑ z ∈ Polynomial.nthRootsFinset q (1 : ℂ), z = 0 := by
    rw [sub_mul, one_mul, ← hS, sub_self]
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h).symm hne
  · exact h

/-- Sum of the primitive `q`-th roots of unity. -/
def c (q : ℕ) : ℂ := ∑ z ∈ primitiveRoots q ℂ, z

lemma sum_divisors_c {q : ℕ} (hq : 0 < q) :
    ∑ d ∈ q.divisors, c d = if q = 1 then 1 else 0 := by
  have hd : (q.divisors : Set ℕ).PairwiseDisjoint fun k => primitiveRoots k ℂ :=
    fun x _ y _ hne => IsPrimitiveRoot.disjoint hne
  simp only [c]
  rw [← Finset.sum_biUnion hd, ← IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots]
  split_ifs with h1
  · subst h1
    have : Polynomial.nthRootsFinset 1 (1 : ℂ) = {1} := by
      ext z; rw [Polynomial.mem_nthRootsFinset one_pos]; simp
    rw [this, Finset.sum_singleton]
  · exact sum_nthRoots (by omega)

/-- The sum of the primitive `q`-th roots of unity is `μ(q)`. -/
lemma c_eq_moebius {q : ℕ} (hq : 0 < q) : c q = μ q := by
  have key := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℂ) (f := c)
    (g := fun n => if n = 1 then 1 else 0)).1 (fun n hn => sum_divisors_c hn) q hq
  rw [← key, Nat.sum_divisorsAntidiagonal (fun a b => (μ a : ℂ) * if b = 1 then 1 else 0)]
  rw [Finset.sum_eq_single q]
  · simp [Nat.div_self hq]
  · intro b hb hbq
    have hb' : q / b ≠ 1 := by
      intro h
      have hbd := Nat.dvd_of_mem_divisors hb
      have := Nat.div_mul_cancel hbd
      rw [h, one_mul] at this
      exact hbq this
    simp [hb']
  · intro h; exact absurd (Nat.mem_divisors_self q hq.ne') h

/-! ### The Farey sum ∑_{x ∈ F_N} e(x) = M(N) -/

lemma farey_pos {N : ℕ} {x : ℚ} (hx : x ∈ farey N) : 0 < x ∧ x ≤ 1 := by
  obtain ⟨q, ⟨hq1, -⟩, a, ⟨⟨ha1, haq⟩, -⟩, rfl⟩ := mem_farey.1 hx
  have hq : (0 : ℚ) < q := by exact_mod_cast hq1
  refine ⟨div_pos (by exact_mod_cast ha1) hq, ?_⟩
  rw [div_le_one hq]; exact_mod_cast haq

lemma e_injOn (N : ℕ) : Set.InjOn e (farey N) := by
  intro x hx y hy hxy
  obtain ⟨hx0, hx1⟩ := farey_pos hx
  obtain ⟨hy0, hy1⟩ := farey_pos hy
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hxy
  have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hxy' : (x : ℂ) = (y : ℂ) + n := by
    apply mul_left_cancel₀ h2; rw [hn]; ring
  have hxyq : x = y + n := by exact_mod_cast hxy'
  have hn0 : n = 0 := by
    have h1 : (n : ℚ) < 1 := by linarith
    have h2 : (-1 : ℚ) < n := by linarith
    have : n < 1 := by exact_mod_cast h1
    have : -1 < n := by exact_mod_cast h2
    omega
  rw [hxyq, hn0]; simp

lemma image_e (N : ℕ) : (farey N).image e = (Icc 1 N).biUnion fun q => primitiveRoots q ℂ := by
  ext z
  simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_Icc]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨q, hq, a, ⟨-, hcop⟩, rfl⟩ := mem_farey.1 hx
    refine ⟨q, hq, (mem_primitiveRoots (by omega)).2 ?_⟩
    have := Complex.isPrimitiveRoot_exp_of_coprime a q (by omega) hcop
    convert this using 2
    simp [e]
  · rintro ⟨q, hq, hz⟩
    rw [mem_primitiveRoots (by omega)] at hz
    obtain ⟨i, hiq, hcop, rfl⟩ := (Complex.isPrimitiveRoot_iff _ q (by omega)).1 hz
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · have hq1 : q = 1 := by simpa using hcop
      subst hq1
      refine ⟨1, mem_farey.2 ⟨1, ⟨le_rfl, hq.2⟩, 1, ⟨⟨le_rfl, le_rfl⟩, Nat.coprime_one_left 1⟩,
        by norm_num⟩, ?_⟩
      simp [e]
    · exact ⟨(i : ℚ) / q, mem_farey.2 ⟨q, hq, i, ⟨⟨hi, hiq.le⟩, hcop⟩, rfl⟩, by simp [e]⟩

/-- `∑_{x ∈ F_N} e(x) = M(N)`. -/
lemma sum_farey (N : ℕ) : ∑ x ∈ farey N, e x = ∑ q ∈ Icc 1 N, (μ q : ℂ) := by
  have hi := Finset.sum_image (f := fun z : ℂ => z) (s := farey N) (g := e)
    (fun x hx y hy h => e_injOn N hx hy h)
  have hd : ((Icc 1 N : Finset ℕ) : Set ℕ).PairwiseDisjoint fun k => primitiveRoots k ℂ :=
    fun x _ y _ hne => IsPrimitiveRoot.disjoint hne
  rw [← hi, image_e, Finset.sum_biUnion hd]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.mem_Icc] at hq
  exact c_eq_moebius (by omega)

/-! ### Ordering, discrepancies and the criteria -/

/-- `Φ(N) = |F_N|`. -/
abbrev Φ (N : ℕ) : ℕ := (farey N).card

/-- The Farey fractions in increasing order, `r N 0 < r N 1 < …` (0-indexed). -/
def r (N : ℕ) (ν : Fin (Φ N)) : ℚ := (farey N).orderEmbOfFin rfl ν

/-- Landau's discrepancy `∑_ν |r_ν − ν/Φ|` (ν = 1, …, Φ). -/
def D (N : ℕ) : ℝ := ∑ ν : Fin (Φ N), |((r N ν : ℚ) : ℝ) - ((ν : ℕ) + 1 : ℝ) / Φ N|

/-- Franel's sum `∑_ν (r_ν − ν/Φ)²` (ν = 1, …, Φ). -/
def D2 (N : ℕ) : ℝ := ∑ ν : Fin (Φ N), (((r N ν : ℚ) : ℝ) - ((ν : ℕ) + 1 : ℝ) / Φ N) ^ 2

lemma sum_r (N : ℕ) (f : ℚ → ℂ) : ∑ ν : Fin (Φ N), f (r N ν) = ∑ x ∈ farey N, f x := by
  rw [← Finset.sum_coe_sort (farey N)]
  exact Fintype.sum_equiv ((farey N).orderIsoOfFin rfl).toEquiv _ _
    (fun ν => by simp [r, Finset.coe_orderIsoOfFin_apply])

lemma sum_e_uniform {n : ℕ} (hn : 1 < n) : ∑ ν : Fin n, e (((ν : ℕ) + 1 : ℚ) / n) = 0 := by
  have hζ := Complex.isPrimitiveRoot_exp n (by omega)
  have h : ∀ k : ℕ, e (((k : ℚ) + 1) / n) = Complex.exp (2 * Real.pi * I / n) ^ (k + 1) := by
    intro k
    rw [← Complex.exp_nat_mul, e]; congr 1; push_cast; ring
  simp only [h]
  rw [Fin.sum_univ_eq_sum_range (fun k => Complex.exp (2 * Real.pi * I / n) ^ (k + 1)) n]
  simp only [pow_succ]
  rw [← Finset.sum_mul, hζ.geom_sum_eq_zero hn, zero_mul]

lemma norm_e_sub_le (x y : ℚ) : ‖e x - e y‖ ≤ 2 * Real.pi * |(x : ℝ) - y| := by
  have h1 : e x = Complex.exp (I * ((2 * Real.pi * ((x : ℝ) - y) : ℝ) : ℂ)) * e y := by
    rw [e, e, ← Complex.exp_add]; congr 1; push_cast; ring
  have h2 : ‖e y‖ = 1 := by
    rw [e, show (2 * Real.pi * I * (y : ℂ)) = ((2 * Real.pi * (y : ℝ) : ℝ) : ℂ) * I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [h1, ← sub_one_mul, norm_mul, h2, mul_one]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]

/-- `|M(N)| ≤ 2π ∑_ν |r_ν − ν/Φ|` for `N ≥ 2`. -/
lemma mertens_le_D {N : ℕ} (hN : 2 ≤ N) :
    ‖∑ k ∈ Finset.Icc 1 N, (μ k : ℂ)‖ ≤ 2 * Real.pi * D N := by
  have hΦ : 1 < Φ N := by
    refine Finset.one_lt_card.2 ⟨1, ?_, 1 / 2, ?_, by norm_num⟩
    · exact mem_farey.2 ⟨1, ⟨le_rfl, by omega⟩, 1, ⟨⟨le_rfl, le_rfl⟩, Nat.coprime_one_left 1⟩,
        by norm_num⟩
    · exact mem_farey.2 ⟨2, ⟨by norm_num, hN⟩, 1, ⟨⟨le_rfl, by norm_num⟩, by norm_num⟩,
        by norm_num⟩
  have h0 := sum_e_uniform hΦ
  rw [← sum_farey, ← sum_r N e, D, Finset.mul_sum]
  calc ‖∑ ν : Fin (Φ N), e (r N ν)‖
      = ‖∑ ν : Fin (Φ N), (e (r N ν) - e (((ν : ℕ) + 1 : ℚ) / Φ N))‖ := by
        rw [Finset.sum_sub_distrib, h0, sub_zero]
    _ ≤ ∑ ν : Fin (Φ N), ‖e (r N ν) - e (((ν : ℕ) + 1 : ℚ) / Φ N)‖ := norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum fun ν _ => by
        have := norm_e_sub_le (r N ν) (((ν : ℕ) + 1 : ℚ) / Φ N)
        push_cast at this
        exact this

/-- **Landau (1924).** If `∑_ν |r_ν − ν/Φ(N)| = O(N^{1/2+ε})` for every `ε > 0`, then RH. -/
theorem riemannHypothesis_of_landau_bound
    (h : ∀ ε > 0, (fun N : ℕ => D N) =O[atTop] fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 2 + ε)) :
    RiemannHypothesis := by
  refine LeanClassics.Mertens.littlewood_criterion fun ε hε => ?_
  refine IsBigO.trans ?_ (h ε hε)
  refine IsBigO.of_bound (2 * Real.pi) ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hD0 : 0 ≤ D N := by unfold D; positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hD0]
  exact mertens_le_D hN

lemma card_farey_le (N : ℕ) : Φ N ≤ N * N := by
  unfold Φ farey
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ q ∈ Icc 1 N, (((Icc 1 q).filter fun a => Nat.Coprime a q).image
          fun a : ℕ => (a : ℚ) / q).card
      ≤ ∑ q ∈ Icc 1 N, N := Finset.sum_le_sum fun q hq => by
        refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
        rw [Nat.card_Icc]; rw [Finset.mem_Icc] at hq; omega
    _ = N * N := by simp [Finset.sum_const]

lemma D_sq_le (N : ℕ) : D N ^ 2 ≤ (N : ℝ) ^ 2 * D2 N := by
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (Φ N))))
    (f := fun ν => |((r N ν : ℚ) : ℝ) - ((ν : ℕ) + 1 : ℝ) / Φ N|)
  simp only [sq_abs, Finset.card_univ, Fintype.card_fin] at h
  have hΦ : ((Φ N : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by
    rw [sq]; exact_mod_cast card_farey_le N
  have hD2 : 0 ≤ D2 N := by unfold D2; positivity
  calc D N ^ 2 ≤ (Φ N : ℝ) * D2 N := h
    _ ≤ (N : ℝ) ^ 2 * D2 N := mul_le_mul_of_nonneg_right hΦ hD2

/-- **Franel (1924).** If `∑_ν (r_ν − ν/Φ(N))² = O(N^{−1+ε})` for every `ε > 0`, then RH. -/
theorem riemannHypothesis_of_franel_bound
    (h : ∀ ε : ℝ, 0 < ε → (fun N : ℕ => D2 N) =O[atTop] fun N : ℕ => (N : ℝ) ^ (-1 + ε)) :
    RiemannHypothesis := by
  refine riemannHypothesis_of_landau_bound fun ε hε => ?_
  obtain ⟨C, hC, hO⟩ := (h (2 * ε) (by positivity)).exists_pos
  refine IsBigO.of_bound (Real.sqrt C) ?_
  filter_upwards [hO.bound, eventually_ge_atTop 1] with N hN hN1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hD0 : 0 ≤ D N := by unfold D; positivity
  have hP : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 2 + ε) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hD0, Real.norm_of_nonneg hP]
  rw [Real.norm_of_nonneg (by unfold D2; positivity), Real.norm_of_nonneg (by positivity)] at hN
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  have e1 : (N : ℝ) ^ 2 * (C * (N : ℝ) ^ (-1 + 2 * ε)) = C * (N : ℝ) ^ ((2 : ℝ) + (-1 + 2 * ε)) := by
    have h3 : (N : ℝ) ^ ((2 : ℝ) + (-1 + 2 * ε)) = (N : ℝ) ^ (2 : ℝ) * (N : ℝ) ^ (-1 + 2 * ε) :=
      Real.rpow_add hN0 _ _
    rw [h3, Real.rpow_two]; ring
  have e2 : ((N : ℝ) ^ ((1 : ℝ) / 2 + ε)) ^ 2 = (N : ℝ) ^ (((1 : ℝ) / 2 + ε) * 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
  calc D N ^ 2 ≤ (N : ℝ) ^ 2 * D2 N := D_sq_le N
    _ ≤ (N : ℝ) ^ 2 * (C * (N : ℝ) ^ (-1 + 2 * ε)) := mul_le_mul_of_nonneg_left hN (by positivity)
    _ = (Real.sqrt C * (N : ℝ) ^ ((1 : ℝ) / 2 + ε)) ^ 2 := by
        rw [e1, mul_pow, Real.sq_sqrt hC.le, e2]; congr 2; ring

end LeanClassics.Farey
