import LeanClassics.HorocycleZagier
/-! Planted control for `LeanClassics.HorocycleZagier` (run by `controls/plant_horocycle_zagier.sh`).
Errors must occur at exactly the planted lines listed in the script; the positive controls after them must be
accepted. Each plant changes one thing the statements rely on. -/

open Real Set Filter Topology Asymptotics
open LeanClassics.HorocycleLevel LeanClassics.HorocycleZagier

noncomputable section

-- P1: exponent map α = 1 − b instead of 1 − b/2
example (b : ℝ) : HoroRate b ↔ HoroRateY (1 - b) := horoRate_iff_horoRateY b

-- P2: Θ ≤ 1 − α instead of Θ ≤ 2(1 − α)
example {α : ℝ} (h1 : 1 / 2 < α) (h2 : α ≤ 1) :
    HoroRateY α ↔ LeanClassics.Abscissa.zeroAbscissa ≤ 1 - α := horoRateY_iff_zeroAbscissa_le h1 h2

-- P3: RH at exponent 1/2 instead of 3/4
example : RiemannHypothesis ↔ HoroRateY (1 / 2) := riemannHypothesis_iff_horoRateY

-- P4: change of variable with X^{−β} instead of X^{−2β}
example (F : ℝ → ℝ) (β : ℝ) : ((fun X : ℝ => F (1 / X ^ 2)) =O[atTop] fun X : ℝ => X ^ (-β)) ↔
    (F =O[𝓝[>] 0] fun y : ℝ => y ^ β) := isBigO_inv_sq_iff F β

-- P5: endpoint α = 3/4 included in the unconditional no-rate statement
example {α : ℝ} (h1 : 3 / 4 ≤ α) (h2 : α ≤ 1) : ¬ HoroRateY α := not_horoRateY_of_three_quarters_lt h1 h2

-- positive controls (must be accepted)
example : RiemannHypothesis ↔ HoroRateY (3 / 4) := riemannHypothesis_iff_horoRateY
example {α : ℝ} (h1 : 1 / 2 < α) (h2 : α ≤ 1) :
    HoroRateY α ↔ LeanClassics.Abscissa.zeroAbscissa ≤ 2 * (1 - α) := horoRateY_iff_zeroAbscissa_le h1 h2
