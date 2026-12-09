import LeanClassics.VolConverse
-- Control for VolConvBound/VolConverse: every example before "Positive controls" MUST fail (lines are pinned in
-- controls/plant_volconverse.sh); the positive controls after it MUST NOT. Each failing example is a near miss.
open Complex Real Set MeasureTheory LeanClassics.Volchkov LeanClassics.Volchkov.Weight
  LeanClassics.Volchkov.Converse

-- 1. the converse with π(3 − γ)/16 (the value of V(1/2), not of the integral)
example (h : volchkovIntegral = Real.pi * (3 - Real.eulerMascheroniConstant) / 16) : RiemannHypothesis :=
  riemannHypothesis_of_volchkovIntegral h
-- 2. the converse with + γ
example (h : volchkovIntegral = Real.pi * (3 + Real.eulerMascheroniConstant) / 32) : RiemannHypothesis :=
  riemannHypothesis_of_volchkovIntegral h
-- 3. the converse from an inequality
example (h : volchkovIntegral ≤ Real.pi * (3 - Real.eulerMascheroniConstant) / 32) : RiemannHypothesis :=
  riemannHypothesis_of_volchkovIntegral h
-- 4. V(1/2) without the factor 2
example : Vc (1 / 2) = volchkovIntegral := Vc_half
-- 5. the half-plane bound with the zero allowed on the line σ = c
example {c : ℝ} (hc : 1 / 2 < c) (hc1 : c < 1)
    (hgood : ∀ y : ℝ, riemannZeta₁ ((c : ℂ) + y * I) ≠ 0)
    {ρ₀ : ℂ} (hρ₀ : riemannZeta₁ ρ₀ = 0) (hρc : c ≤ ρ₀.re) :
    ∫ p, Function.uncurry gV p ∂((volume.restrict (Ioi c)).prod volume)
      ≤ 2 * Real.pi * (Kf ρ₀.im + (Ff c ρ₀).re) + Cc c :=
  bound_c hc hc1 hgood hρ₀ hρc
-- 6. the half-plane bound with the zero's contribution sign-flipped
example {c : ℝ} (hc : 1 / 2 < c) (hc1 : c < 1)
    (hgood : ∀ y : ℝ, riemannZeta₁ ((c : ℂ) + y * I) ≠ 0)
    {ρ₀ : ℂ} (hρ₀ : riemannZeta₁ ρ₀ = 0) (hρc : c < ρ₀.re) :
    ∫ p, Function.uncurry gV p ∂((volume.restrict (Ioi c)).prod volume)
      ≤ -(2 * Real.pi * (Kf ρ₀.im + (Ff c ρ₀).re)) + Cc c :=
  bound_c hc hc1 hgood hρ₀ hρc
-- 7. the limit constant with + γ
example : Cc' (1 / 2) = Real.pi * (3 + Real.eulerMascheroniConstant) / 16 := Cc'_half
-- 8. a good line in an empty interval
example {a b : ℝ} : ∃ c ∈ Ioo a b, ∀ y : ℝ, riemannZeta₁ ((c : ℂ) + y * I) ≠ 0 :=
  exists_good_c (a := a) (b := b) (by assumption)

-- Positive controls: the true statements, retyped
example (h : volchkovIntegral = Real.pi * (3 - Real.eulerMascheroniConstant) / 32) : RiemannHypothesis :=
  riemannHypothesis_of_volchkovIntegral h
example : RiemannHypothesis ↔ volchkovIntegral = Real.pi * (3 - Real.eulerMascheroniConstant) / 32 :=
  riemannHypothesis_iff_volchkovIntegral
example : Vc (1 / 2) = 2 * volchkovIntegral := Vc_half
example {c : ℝ} (hc : 1 / 2 < c) (hc1 : c < 1)
    (hgood : ∀ y : ℝ, riemannZeta₁ ((c : ℂ) + y * I) ≠ 0)
    {ρ₀ : ℂ} (hρ₀ : riemannZeta₁ ρ₀ = 0) (hρc : c < ρ₀.re) :
    ∫ p, Function.uncurry gV p ∂((volume.restrict (Ioi c)).prod volume)
      ≤ 2 * Real.pi * (Kf ρ₀.im + (Ff c ρ₀).re) + Cc c :=
  bound_c hc hc1 hgood hρ₀ hρc
example : Cc' (1 / 2) = Real.pi * (3 - Real.eulerMascheroniConstant) / 16 := Cc'_half
example {a b : ℝ} (hab : a < b) : ∃ c ∈ Ioo a b, ∀ y : ℝ, riemannZeta₁ ((c : ℂ) + y * I) ≠ 0 :=
  exists_good_c hab
