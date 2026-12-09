import LeanClassics.UnifyMaster
-- Control for UnifyPsiSmooth/UnifyPsi/UnifyMertens/UnifyFarey/UnifyMaster: every example before "Positive controls" MUST fail
-- (lines are pinned in controls/plant_unify_psi.sh); the positive controls after it MUST NOT. Each is a near miss.
open Complex Filter Topology Asymptotics LeanClassics.SBMGen LeanClassics.Abscissa

-- 1. von Koch with ε = 0
example (b : ℝ) : ZeroFreeRight b ↔ ∀ ε > (0 : ℝ),
    (fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => x ^ b :=
  LeanClassics.UnifyPsi.zeroFreeRight_iff_psi_bound b
-- 2. θ-bound forcing b > 1/2 strictly (the true bound is b ≥ 1/2)
example (b : ℝ) (h : ∀ ε > (0 : ℝ), (fun x : ℝ => Chebyshev.theta x - x) =O[atTop] fun x : ℝ => x ^ (b + ε)) :
    1 / 2 < b :=
  LeanClassics.UnifyPsi.half_le_of_theta_bound h
-- 3. π − Li with Li integrated from 0 instead of 2
example (b : ℝ) : ZeroFreeRight b ↔ ∀ ε > (0 : ℝ),
    (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (0 : ℝ)..x, 1 / Real.log t)
      =O[atTop] fun x : ℝ => x ^ (b + ε) :=
  LeanClassics.UnifyPsi.zeroFreeRight_iff_primeCounting_bound b
-- 4. ψ₁ with exponent b + ε (the +1 shift dropped)
example (b : ℝ) : ZeroFreeRight b ↔ ∀ ε : ℝ, 0 < ε →
    (fun x : ℝ => LeanClassics.PsiOne.psi1 x - x ^ 2 / 2) =O[atTop] fun x : ℝ => x ^ (b + ε) :=
  LeanClassics.UnifyPsi.zeroFreeRight_iff_psi1_bound b
-- 5. Mertens I with exponent b + ε (the −1 shift dropped)
example (b : ℝ) : ZeroFreeRight b ↔ ∀ ε : ℝ, 0 < ε →
    (fun N : ℕ => ∑ p ∈ Finset.Icc 1 N with p.Prime, Real.log p / p - Real.log N - LeanClassics.MertensFirstRH.E)
      =O[atTop] fun N : ℕ => (N : ℝ) ^ (b + ε) :=
  LeanClassics.UnifyMertens.zeroFreeRight_iff_sum_log_prime_div b
-- 6. Mertens I with −γ in place of the constant E
example (b : ℝ) : ZeroFreeRight b ↔ ∀ ε : ℝ, 0 < ε →
    (fun N : ℕ => ∑ p ∈ Finset.Icc 1 N with p.Prime, Real.log p / p - Real.log N + Real.eulerMascheroniConstant)
      =O[atTop] fun N : ℕ => (N : ℝ) ^ (b - 1 + ε) :=
  LeanClassics.UnifyMertens.zeroFreeRight_iff_sum_log_prime_div b
-- 7. Mertens II with log x in place of log log x
example (b : ℝ) : ZeroFreeRight b ↔ ∀ ε : ℝ, 0 < ε →
    (fun x : ℝ => LeanClassics.MertensSecondRH.P x - Real.log x - LeanClassics.MertensSecondRH.B)
      =O[atTop] fun x : ℝ => x ^ (b - 1 + ε) :=
  LeanClassics.UnifyMertens.zeroFreeRight_iff_sum_inv_prime b
-- 8. Mertens III (log form) with ε = 0
example (b : ℝ) : ZeroFreeRight b ↔ ∀ ε : ℝ, 0 < ε →
    (fun x : ℝ => Real.log (LeanClassics.MertensThirdRH.Q x) - Real.log (Real.log x) - Real.eulerMascheroniConstant)
      =O[atTop] fun x : ℝ => x ^ (b - 1) :=
  LeanClassics.UnifyMertens.zeroFreeRight_iff_log_prod b
-- 9. Mertens III (product form) without the factor e^γ
example (b : ℝ) : ZeroFreeRight b ↔ ∀ ε : ℝ, 0 < ε →
    (fun x : ℝ => LeanClassics.MertensThirdRH.Q x / Real.log x - 1) =O[atTop] fun x : ℝ => x ^ (b - 1 + ε) :=
  LeanClassics.UnifyMertens.zeroFreeRight_iff_prod b
-- 10. RH as von Koch with exponent 1/4 + ε
example : RiemannHypothesis ↔ ∀ ε > (0 : ℝ),
    (fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => x ^ ((1 : ℝ) / 4 + ε) :=
  LeanClassics.UnifyMaster.riemannHypothesis_iff_psi_bound_of_master
-- 11. the master's row 0 against row 21 (ψ₁) read with exponent b + ε
example (b : ℝ) : ZeroFreeRight b ↔ ∀ ε : ℝ, 0 < ε →
    (fun x : ℝ => LeanClassics.PsiOne.psi1 x - x ^ 2 / 2) =O[atTop] fun x : ℝ => x ^ (b + ε) :=
  (LeanClassics.UnifyMaster.master_tfae_full b).out 1 21
-- 12. Franel with slope b instead of 2b (exponent b − 2 + ε)
example (b : ℝ) : ZeroFreeRight b ↔ ∀ ε : ℝ, 0 < ε →
    (fun N : ℕ => LeanClassics.Farey.D2 N) =O[atTop] fun N : ℕ => (N : ℝ) ^ (b - 2 + ε) :=
  LeanClassics.UnifyFarey.zeroFreeRight_iff_franel_bound b
-- 13. Landau with the halved exponent b/2 + ε
example (b : ℝ) : ZeroFreeRight b ↔ ∀ ε > (0 : ℝ),
    (fun N : ℕ => LeanClassics.Farey.D N) =O[atTop] fun N : ℕ => (N : ℝ) ^ (b / 2 + ε) :=
  LeanClassics.UnifyFarey.zeroFreeRight_iff_landau_bound b
-- 14. Amoroso with ε = 0
example (b : ℝ) : ZeroFreeRight b ↔ ∀ ε : ℝ, 0 < ε →
    (fun N : ℕ => LeanClassics.Amoroso.height (LeanClassics.Amoroso.F N)) =O[atTop] fun N : ℕ => (N : ℝ) ^ b :=
  LeanClassics.UnifyFarey.zeroFreeRight_iff_amoroso b
-- 15. RH as Franel with exponent −1/2 + ε
example : RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε →
    (fun N : ℕ => LeanClassics.Farey.D2 N) =O[atTop] fun N : ℕ => (N : ℝ) ^ (-(1 : ℝ) / 2 + ε) :=
  LeanClassics.UnifyMaster.riemannHypothesis_iff_franel_bound_of_master

-- Positive controls: the true statements, retyped
example (b : ℝ) : ZeroFreeRight b ↔ ∀ ε > (0 : ℝ),
    (fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => x ^ (b + ε) :=
  LeanClassics.UnifyPsi.zeroFreeRight_iff_psi_bound b
example (b : ℝ) : ZeroFreeRight b ↔ ∀ ε : ℝ, 0 < ε →
    (fun x : ℝ => LeanClassics.MertensThirdRH.Q x / (Real.exp Real.eulerMascheroniConstant * Real.log x) - 1)
      =O[atTop] fun x : ℝ => x ^ (b - 1 + ε) :=
  LeanClassics.UnifyMertens.zeroFreeRight_iff_prod b
example (b : ℝ) : ZeroFreeRight b ↔ ∀ ε : ℝ, 0 < ε →
    (fun x : ℝ => LeanClassics.PsiOne.psi1 x - x ^ 2 / 2) =O[atTop] fun x : ℝ => x ^ (b + 1 + ε) :=
  (LeanClassics.UnifyMaster.master_tfae_full b).out 1 21
example : ∀ ε > (0 : ℝ),
    (fun x : ℝ => Chebyshev.theta x - x) =O[atTop] fun x : ℝ => x ^ ((2 : ℝ) + ε) :=
  (LeanClassics.UnifyPsi.zeroFreeRight_iff_theta_bound 2).mp (zeroFreeRight_of_one_le (by norm_num))
example (b : ℝ) (h : ∀ ε > (0 : ℝ), (fun x : ℝ => Chebyshev.theta x - x) =O[atTop] fun x : ℝ => x ^ (b + ε)) :
    1 / 2 ≤ b :=
  LeanClassics.UnifyPsi.half_le_of_theta_bound h
example (b : ℝ) : ZeroFreeRight b ↔ ∀ ε : ℝ, 0 < ε →
    (fun N : ℕ => LeanClassics.Farey.D2 N) =O[atTop] fun N : ℕ => (N : ℝ) ^ (2 * b - 2 + ε) :=
  (LeanClassics.UnifyMaster.master_tfae_full b).out 1 26
