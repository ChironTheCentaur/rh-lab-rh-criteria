import LeanClassics.BaezDuarteSpan
-- Control for BaezDuarteSpan (and the integer-dilation Nyman converse): every example before "Positive controls"
-- MUST fail (lines are pinned in controls/plant_baezduarte_span.sh); the positive controls after it MUST NOT.
open Complex Real Set MeasureTheory LeanClassics.BaezDuarteSpan

-- 1. ρ_k(x) = {k/x} (dilation on the wrong side) instead of {1/(kx)}
example : RiemannHypothesis ↔ ∀ η : ℝ, 0 < η → ∃ (n : ℕ) (c : Fin n → ℂ),
    ∫ x in Ioi (0 : ℝ), ‖chi x - ∑ k : Fin n, c k * ((Int.fract (((k : ℝ) + 1) / x) : ℝ) : ℂ)‖ ^ 2 < η :=
  riemannHypothesis_iff_baezDuarte
-- 2. the family including ρ_0 (k instead of k + 1)
example : RiemannHypothesis ↔ ∀ η : ℝ, 0 < η → ∃ (n : ℕ) (c : Fin n → ℂ),
    ∫ x in Ioi (0 : ℝ), ‖chi x - ∑ k : Fin n, c k * (rho (k : ℕ) x : ℂ)‖ ^ 2 < η :=
  riemannHypothesis_iff_baezDuarte
-- 3. exact representation (error 0) instead of approximation
example (hRH : RiemannHypothesis) : ∃ (n : ℕ) (c : Fin n → ℂ),
    ∫ x in Ioi (0 : ℝ), ‖chi x - ∑ k : Fin n, c k * (rho ((k : ℕ) + 1) x : ℂ)‖ ^ 2 ≤ 0 := by
  obtain ⟨n, c, h⟩ := baezDuarte_of_riemannHypothesis hRH 0 (by norm_num)
  exact ⟨n, c, h.le⟩
-- 4. the sufficient direction from L²(0, 1) only (the tail |A|² dropped)
example (h : ∀ η : ℝ, 0 < η → ∃ (n : ℕ) (c : Fin n → ℂ),
      ∫ x in Ioc (0 : ℝ) 1, ‖chi x - ∑ k : Fin n, c k * (rho ((k : ℕ) + 1) x : ℂ)‖ ^ 2 < η) :
    RiemannHypothesis :=
  riemannHypothesis_of_baezDuarte h
-- 5. the split without the |A|² term
example {n : ℕ} (c : Fin n → ℂ) :
    ∫ x in Ioi (0 : ℝ), ‖err c x‖ ^ 2 = ∫ x in Ioc (0 : ℝ) 1, ‖err c x‖ ^ 2 :=
  integral_split c
-- 6. the tail with the sign of A flipped
example {n : ℕ} (c : Fin n → ℂ) {x : ℝ} (hx : 1 < x) : err c x = A c * ((x : ℂ))⁻¹ :=
  err_of_one_lt c hx
-- 7. the error in L¹(0, ∞) (false: it is A/x at infinity)
example {n : ℕ} (c : Fin n → ℂ) : MemLp (err c) 1 (volume.restrict (Ioi (0 : ℝ))) :=
  memLp_err c
-- 8. χ in the span itself rather than its closure
example : RiemannHypothesis ↔ chiL ∈ Submodule.span ℂ (Set.range rhoL) :=
  riemannHypothesis_iff_mem_closure_span
-- 9. the L² norm, not its square
example {n : ℕ} (c : Fin n → ℂ) :
    ‖chiL - ∑ k : Fin n, c k • rhoL k‖ = ∫ x in Ioi (0 : ℝ), ‖err c x‖ ^ 2 :=
  norm_sq_comb c

-- Positive controls: the true statements, retyped
example : RiemannHypothesis ↔ ∀ η : ℝ, 0 < η → ∃ (n : ℕ) (c : Fin n → ℂ),
    ∫ x in Ioi (0 : ℝ), ‖chi x - ∑ k : Fin n, c k * (rho ((k : ℕ) + 1) x : ℂ)‖ ^ 2 < η :=
  riemannHypothesis_iff_baezDuarte
example : RiemannHypothesis ↔ chiL ∈ (Submodule.span ℂ (Set.range rhoL)).topologicalClosure :=
  riemannHypothesis_iff_mem_closure_span
example {n : ℕ} (c : Fin n → ℂ) :
    ∫ x in Ioi (0 : ℝ), ‖err c x‖ ^ 2 = (∫ x in Ioc (0 : ℝ) 1, ‖err c x‖ ^ 2) + ‖A c‖ ^ 2 :=
  integral_split c
example {n : ℕ} (c : Fin n → ℂ) : MemLp (err c) 2 (volume.restrict (Ioi (0 : ℝ))) :=
  memLp_err c
example {n : ℕ} (c : Fin n → ℂ) :
    ‖chiL - ∑ k : Fin n, c k • rhoL k‖ ^ 2 = ∫ x in Ioi (0 : ℝ), ‖err c x‖ ^ 2 :=
  norm_sq_comb c
example (hRH : RiemannHypothesis) : ∀ η : ℝ, 0 < η → ∃ (n : ℕ) (c : Fin n → ℂ),
    ∑ k : Fin n, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 ∧
    ∫ x in Ioc (0 : ℝ) 1,
      ‖1 - ∑ k : Fin n, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 < η :=
  LeanClassics.Nyman.Converse.nyman_integer_of_riemannHypothesis hRH
example (r : ℝ) : chi r = (Ioc (0 : ℝ) 1).indicator 1 r := rfl
example (k : ℕ) (x : ℝ) : rho k x = Int.fract (1 / ((k : ℝ) * x)) := rfl
example (k : ℕ) : rhoL k = (memLp_rho k).toLp (fun x => (rho (k + 1) x : ℂ)) := rfl
