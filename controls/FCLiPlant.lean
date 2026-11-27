import LeanClassics.FCLi
-- Control for FCLi (formal-conjectures' li_criterion): every example before "Positive controls" MUST fail (lines
-- pinned in controls/plant_fc_li.sh, a set comparison); the positive controls after it MUST NOT.
open LeanClassics.FCRH.RiemannHypothesis

-- 1. nonnegativity instead of positivity
example : RiemannHypothesis ↔ ∀ n > 0, 0 ≤ lambda n := li_criterion
-- 2. n ≥ 0 instead of n > 0 (lambda 0 = 0, so this would be false)
example : RiemannHypothesis ↔ ∀ n ≥ 0, 0 < lambda n := li_criterion
-- 3. n > 1 instead of n > 0
example : RiemannHypothesis ↔ ∀ n > 1, 0 < lambda n := li_criterion
-- 4. False in place of RH (the statement must not be vacuous)
example : False ↔ ∀ n > 0, 0 < lambda n := li_criterion
-- 5. the summand without the conjugate-pair factor 2
example : RiemannHypothesis ↔ ∀ n > 0,
    0 < ∑' ρ : nontrivialPosZeros, (1 - (1 - 1 / ρ.1) ^ n).im := li_criterion
-- 6. the unconditional statement (li_criterion_rhs) from li_criterion alone
example {n : ℕ} (hn : 0 < n) : 0 < lambda n := li_criterion

-- Positive controls: the true statement, retyped, and its two halves
example : RiemannHypothesis ↔ ∀ n > 0, 0 < lambda n := li_criterion
example (hRH : RiemannHypothesis) {n : ℕ} (hn : 0 < n) : 0 < lambda n := li_criterion.1 hRH n hn
example (h : ∀ n > 0, 0 < lambda n) : RiemannHypothesis := li_criterion.2 h
example (n : ℕ) : lambda n = ∑' ρ : nontrivialPosZeros, 2 * (1 - (1 - 1 / ρ.1) ^ n).re := rfl
