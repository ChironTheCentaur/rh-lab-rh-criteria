import LeanClassics.LiGeneral
-- Control for LiGeneral.lean: the near misses numbered 1-8 below MUST each fail (at the line of their
-- proof term, listed in controls/plant_li_general.sh); the positive controls after them MUST NOT.
open Complex Filter LeanClassics.ZeroSum LeanClassics.Li LeanClassics.LiGeneral

-- 1. The criterion at the excluded point a = 1/2 (there k_{n,1/2} = 0 for every n)
example : RiemannHypothesis ↔ ∀ n : ℕ, 1 ≤ n → 0 ≤ liCoeffGen (1 / 2) n :=
  riemannHypothesis_iff_liCoeffGen_nonneg (by norm_num)

-- 2. The coefficient with ρ + a in the denominator
example (a : ℝ) (n : ℕ) : liCoeffGen a n = ∑' ρ : StripZero, mult ρ * (1 - ((ρ.1 - a) / (ρ.1 + a)) ^ n).re :=
  rfl

-- 3. a = 0 is not Li's coefficient
example (n : ℕ) : liCoeffGen 0 n = liCoeff n := liCoeffGen_one n

-- 4. The Cayley factor inverted
example {a : ℝ} (ha : a ≠ 1 / 2) (ρ : StripZero) : 1 - 1 / zs a ρ = (ρ.1 + a - 1) / (ρ.1 - a) :=
  one_sub_inv_zs ha ρ

-- 5. The rescaling with 2a + 1
example {a : ℝ} (ha : a ≠ 1 / 2) (ρ : StripZero) : (zs a ρ).re - 1 / 2 = (ρ.1.re - 1 / 2) / (2 * a + 1) :=
  re_zs_sub_half ha ρ

-- 6. Off RH, k_{n,a} > 0 infinitely often (the sign is wrong)
example {a : ℝ} (ha : a ≠ 1 / 2) (hRH : ¬RiemannHypothesis) : ∃ᶠ n in atTop, 0 < liCoeffGen a n :=
  frequently_liCoeffGen_neg ha hRH

-- 7. Bombieri–Lagarias nonnegativity with Re z ≤ 1/2 instead of = 1/2
example {ι : Type} (m : ι → ℝ) (z : ι → ℂ) (hm : ∀ i, 0 ≤ m i) (hz : ∀ i, z i ≠ 0) (hre : ∀ i, (z i).re ≤ 1 / 2)
    (n : ℕ) : 0 ≤ blSum m z n := blSum_nonneg hm hz hre n

-- 8. The strict form including n = 0 (k_{0,a} = 0)
example {a : ℝ} (ha : a ≠ 1 / 2) : RiemannHypothesis ↔ ∀ n : ℕ, 0 < liCoeffGen a n :=
  riemannHypothesis_iff_liCoeffGen_pos ha

-- Positive controls: the true statements, retyped, are accepted.
example {a : ℝ} (ha : a ≠ 1 / 2) : RiemannHypothesis ↔ ∀ n : ℕ, 1 ≤ n → 0 ≤ liCoeffGen a n :=
  riemannHypothesis_iff_liCoeffGen_nonneg ha
example {a : ℝ} (ha : a ≠ 1 / 2) : RiemannHypothesis ↔ ∀ n : ℕ, 1 ≤ n → 0 < liCoeffGen a n :=
  riemannHypothesis_iff_liCoeffGen_pos ha
example (a : ℝ) (n : ℕ) : liCoeffGen a n =
    ∑' ρ : StripZero, mult ρ * (1 - ((ρ.1 - a) / (ρ.1 + a - 1)) ^ n).re := rfl
example (n : ℕ) : liCoeffGen 1 n = liCoeff n := liCoeffGen_one n
example {a : ℝ} (ha : a ≠ 1 / 2) (ρ : StripZero) : 1 - 1 / zs a ρ = (ρ.1 - a) / (ρ.1 + a - 1) :=
  one_sub_inv_zs ha ρ
example {a : ℝ} (ha : a ≠ 1 / 2) (hRH : ¬RiemannHypothesis) : ∃ᶠ n in atTop, liCoeffGen a n < 0 :=
  frequently_liCoeffGen_neg ha hRH
-- k_{1,1} = λ_1 = 1 + γ/2 − ½ log 4π, through Li's file
example : liCoeffGen 1 1 = 1 + Real.eulerMascheroniConstant / 2 - Real.log (4 * Real.pi) / 2 := by
  rw [liCoeffGen_one, liCoeff_one]
-- Independent check of why a = 1/2 is excluded: every k_{n,1/2} vanishes.
example (n : ℕ) : liCoeffGen (1 / 2) n = 0 := by
  rw [liCoeffGen]
  refine (tsum_congr fun ρ => ?_).trans tsum_zero
  have h := shift_ne_zero (1 / 2) ρ
  have e : ρ.1 - ((1 / 2 : ℝ) : ℂ) = ρ.1 + ((1 / 2 : ℝ) : ℂ) - 1 := by push_cast; ring
  rw [e, div_self h]
  simp
