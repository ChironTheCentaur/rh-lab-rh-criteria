/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/HorocycleZagier.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import Mathlib
import LeanClassics.HorocycleLevel
import LeanClassics.Abscissa

/-!
# Zagier's horocycle remark (1981, p. 279) in his own variables

Zagier, "Eisenstein series and the Riemann zeta-function" (1981), p. 279, states with `Θ = sup Re ρ` over the
zeros of ζ: for smooth `F` the closed-horocycle average at height `y` is its mean plus `O(y^{1−Θ/2−ε})`; and
conversely a rate `O(y^α)` forces `Θ ≤ 2(1 − α)`; in particular `O(y^{3/4−ε})` is equivalent to RH.

`HorocycleLevel.zeroFreeRight_iff_horoRate` proves this in the variable `X = y^{−1/2}` with a zero-free abscissa `b`.
This file restates it in Zagier's variables: `y → 0⁺`, exponent `α`, and `Θ = Abscissa.zeroAbscissa`.

* `horoRate_iff_horoRateY`: the `X`-form at `b` is the `y`-form at `α = 1 − b/2`.
* `horoRateY_iff_zeroAbscissa_le` (**every α ∈ (1/2, 1]**): rate `y^{α−ε}` for every admissible `ψ` ⇔ `Θ ≤ 2(1 − α)`.
* `horoRateY_zeroAbscissa`: if `Θ < 1`, every admissible `ψ` has rate `y^{1−Θ/2−ε}` (Zagier's forward form).
* `riemannHypothesis_iff_horoRateY`: RH ⇔ rate `y^{3/4−ε}` for every admissible `ψ`.
* `not_horoRateY_of_three_quarters_lt`: unconditionally, no `α > 3/4` is a rate for every admissible `ψ`.

Scope, stated plainly. `F` is the coset-sum model `E(·|ψ)` of `HorocycleUnfold` with `ψ` smooth, supported in
`[a, B] ⊂ (0, ∞)`; that its rows index `Γ_∞\Γ` is not formalised. Zagier's converse quantifies over characteristic
functions `χ_U`; ours quantifies over this smooth class, so the iff holds inside one test class. Nothing here is
claimed new: it is a formalisation of Zagier's remark.
-/

open Real Set Filter Topology Asymptotics
open scoped ContDiff

noncomputable section

namespace LeanClassics.HorocycleZagier

open LeanClassics.HorocycleUnfold LeanClassics.HorocycleLevel

/-- The average of `E(·|ψ)` over the closed horocycle of height `y`. -/
def avg (ψ : ℝ → ℝ) (y : ℝ) : ℝ := ∫ x in (0:ℝ)..1, Eh ψ x y

/-- **Zagier's rate in his variables.** Every smooth `ψ` supported in `[a, B] ⊂ (0, ∞)` has
`avg ψ y = ψ(y) + c₁ + c₀ y^{1/2} + O(y^{α−ε})` as `y → 0⁺`, for every `ε > 0`. -/
def HoroRateY (α : ℝ) : Prop := ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → ∀ a B : ℝ, 0 < a → 0 < B →
  (∀ v, ψ v ≠ 0 → a ≤ v ∧ v ≤ B) → ∃ c₁ c₀ : ℝ, ∀ ε > 0,
    (fun y : ℝ => avg ψ y - ψ y - c₁ - c₀ * y ^ (1 / 2 : ℝ)) =O[𝓝[>] 0] fun y : ℝ => y ^ (α - ε)

lemma tendsto_inv_sq : Tendsto (fun X : ℝ => 1 / X ^ 2) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simp only [one_div]
    exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
    exact mem_Ioi.mpr (by positivity)

lemma tendsto_inv_sqrt : Tendsto (fun y : ℝ => y⁻¹ ^ (1 / 2 : ℝ)) (𝓝[>] 0) atTop :=
  (tendsto_rpow_atTop (by norm_num)).comp tendsto_inv_nhdsGT_zero

lemma inv_sq_inv_sqrt {y : ℝ} (hy : 0 < y) : 1 / (y⁻¹ ^ (1 / 2 : ℝ)) ^ 2 = y := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

lemma inv_sqrt_rpow {y : ℝ} (hy : 0 < y) (β : ℝ) : (y⁻¹ ^ (1 / 2 : ℝ)) ^ (-2 * β) = y ^ β := by
  rw [← Real.rpow_mul (by positivity), Real.inv_rpow hy.le, ← Real.rpow_neg hy.le]
  congr 1; ring

lemma inv_sq_rpow {X : ℝ} (hX : 0 < X) (β : ℝ) : (1 / X ^ 2) ^ β = X ^ (-2 * β) := by
  rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hX.le,
    ← Real.rpow_neg hX.le]
  congr 1; push_cast; ring

/-- **Change of variable `y = X⁻²`.** `F(X⁻²) = O(X^{−2β})` at `∞` iff `F(y) = O(y^β)` as `y → 0⁺`. -/
theorem isBigO_inv_sq_iff (F : ℝ → ℝ) (β : ℝ) :
    ((fun X : ℝ => F (1 / X ^ 2)) =O[atTop] fun X : ℝ => X ^ (-2 * β)) ↔
      (F =O[𝓝[>] 0] fun y : ℝ => y ^ β) := by
  constructor
  · intro h
    have h' := h.comp_tendsto tendsto_inv_sqrt
    refine h'.congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      simp only [Function.comp_apply, inv_sq_inv_sqrt (mem_Ioi.mp hy)]
    · filter_upwards [self_mem_nhdsWithin] with y hy
      simp only [Function.comp_apply, inv_sqrt_rpow (mem_Ioi.mp hy)]
  · intro h
    have h' := h.comp_tendsto tendsto_inv_sq
    refine h'.congr' (Eventually.of_forall fun _ => rfl) ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
    simp only [Function.comp_apply, inv_sq_rpow hX]

lemma sqrt_inv_sq {X : ℝ} (hX : 0 < X) : (1 / X ^ 2) ^ (1 / 2 : ℝ) = X⁻¹ := by
  rw [inv_sq_rpow hX, show (-2 * (1 / 2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]

/-- **The two forms agree.** The `X`-form rate at `b` (`HorocycleLevel.HoroRate`) is Zagier's `y`-form at
`α = 1 − b/2`. -/
theorem horoRate_iff_horoRateY (b : ℝ) : HoroRate b ↔ HoroRateY (1 - b / 2) := by
  have key : ∀ (ψ : ℝ → ℝ) (c₁ c₀ ε : ℝ),
      ((fun X : ℝ => (∫ x in (0:ℝ)..1, Eh ψ x (1 / X ^ 2)) - ψ (1 / X ^ 2) - c₁ - c₀ * X⁻¹)
        =O[atTop] fun X : ℝ => X ^ (b - 2 + ε)) ↔
      ((fun y : ℝ => avg ψ y - ψ y - c₁ - c₀ * y ^ (1 / 2 : ℝ))
        =O[𝓝[>] 0] fun y : ℝ => y ^ (1 - b / 2 - ε / 2)) := by
    intro ψ c₁ c₀ ε
    rw [← isBigO_inv_sq_iff, show -2 * (1 - b / 2 - ε / 2) = b - 2 + ε by ring]
    refine isBigO_congr ?_ (Eventually.of_forall fun _ => rfl)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
    simp only [avg, sqrt_inv_sq hX]
  constructor
  · intro h ψ hs a B ha hB hb
    obtain ⟨c₁, c₀, hc⟩ := h ψ hs a B ha hB hb
    refine ⟨c₁, c₀, fun ε hε => ?_⟩
    have := (key ψ c₁ c₀ (2 * ε)).mp (hc (2 * ε) (by positivity))
    rwa [show 1 - b / 2 - 2 * ε / 2 = 1 - b / 2 - ε by ring] at this
  · intro h ψ hs a B ha hB hb
    obtain ⟨c₁, c₀, hc⟩ := h ψ hs a B ha hB hb
    exact ⟨c₁, c₀, fun ε hε => (key ψ c₁ c₀ ε).mpr (hc (ε / 2) (by positivity))⟩

lemma zeroFreeRight_iff (b : ℝ) :
    LeanClassics.HorocycleTotient.ZeroFreeRight b ↔ Abscissa.zeroAbscissa ≤ b :=
  Abscissa.zeroFreeRight_iff_zeroAbscissa_le b

/-- **Zagier p. 279, every `α`.** For `1/2 < α ≤ 1`: every admissible `ψ` has horocycle rate `y^{α−ε}` iff
`Θ ≤ 2(1 − α)`, where `Θ = sup Re ρ` is the zero abscissa of ζ. -/
theorem horoRateY_iff_zeroAbscissa_le {α : ℝ} (h1 : 1 / 2 < α) (h2 : α ≤ 1) :
    HoroRateY α ↔ Abscissa.zeroAbscissa ≤ 2 * (1 - α) := by
  have e : 1 - 2 * (1 - α) / 2 = α := by ring
  have h := horoRate_iff_horoRateY (2 * (1 - α))
  rw [e] at h
  rw [← h, ← zeroFreeRight_iff_horoRate (by linarith) (by linarith), zeroFreeRight_iff]

/-- **Zagier's forward form.** If `Θ < 1`, every admissible `ψ` has horocycle rate `y^{1−Θ/2−ε}`. -/
theorem horoRateY_zeroAbscissa (hΘ : Abscissa.zeroAbscissa < 1) :
    HoroRateY (1 - Abscissa.zeroAbscissa / 2) :=
  (horoRate_iff_horoRateY _).mp
    ((zeroFreeRight_iff_horoRate (by linarith [Abscissa.half_le_zeroAbscissa]) hΘ).mp
      ((zeroFreeRight_iff _).mpr le_rfl))

/-- **RH as a horocycle rate** (Zagier): RH iff every admissible `ψ` has horocycle rate `y^{3/4−ε}`. -/
theorem riemannHypothesis_iff_horoRateY : RiemannHypothesis ↔ HoroRateY (3 / 4) := by
  rw [horoRateY_iff_zeroAbscissa_le (by norm_num) (by norm_num),
    SBMGen.riemannHypothesis_iff_zeroFreeRight_half, Abscissa.zeroFreeRight_iff_zeroAbscissa_le]
  norm_num

/-- **No rate beyond `3/4`** (unconditional): since ζ has zeros on the critical line (`Θ ≥ 1/2`), no exponent
`α ∈ (3/4, 1]` is a horocycle rate for every admissible `ψ`. -/
theorem not_horoRateY_of_three_quarters_lt {α : ℝ} (h1 : 3 / 4 < α) (h2 : α ≤ 1) : ¬ HoroRateY α := by
  rw [horoRateY_iff_zeroAbscissa_le (by linarith) h2]
  linarith [Abscissa.half_le_zeroAbscissa]

end LeanClassics.HorocycleZagier
