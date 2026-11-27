# Li, Beurling–Nyman and Weil criteria for the Riemann hypothesis in Lean 4, formal-conjectures' exact statements

Author: Sky ([@ChironTheCentaur](https://github.com/ChironTheCentaur)). Standalone package, 2026-11-27.

> **AI disclosure.** The Lean proofs and this package were written with AI assistance (Claude, by Anthropic), under
> the author's direction. The results are listed only because the Lean kernel checks them here and `#print axioms`
> shows nothing beyond Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

> **The Riemann hypothesis is NOT proved here.** Each theorem is an equivalence `RiemannHypothesis ↔ …` with no
> hypothesis. The `_rhs` statements in the same formal-conjectures file, which drop the `RiemannHypothesis ↔` and so
> are RH itself, are not proved.

## The theorems

google-deepmind/formal-conjectures `FormalConjectures/Paper/RiemannHypothesisEquivalents.lean` (commit `9097e2f9`,
unchanged at `ea8e3e19`) states five criteria, each category research solved, proof `sorry`. Three are proved here
for that file's text, token for token, with its definitions copied verbatim. `RiemannHypothesis` is Mathlib's. The other two, `robin_criterion` and `lagarias_criterion`, are in the sister
package [rh-lab-robin-lagarias](https://github.com/ChironTheCentaur/rh-lab-robin-lagarias); the two cannot share one build
because their libraries declare some of the same names.

| formal-conjectures name | statement | Lean name here |
|---|---|---|
| `li_criterion` | RH ↔ ∀ n > 0, 0 < λ n, with formal-conjectures' λ (a sum over the zeros with Im ρ > 0) | `LeanClassics.FCRH.RiemannHypothesis.li_criterion` |
| `beurling_nyman_criterion` | RH ↔ formal-conjectures' span of `fractScalarInvSumL2` (θ ∈ (0,1], Σ c θ = 0) is dense in L²(0,1) | `LeanClassics.FCRH.RiemannHypothesis.beurling_nyman_criterion` |
| `weil_positivity_criterion` | RH ↔ for every smooth compactly supported test function g, `weilArchimedean (g ⋆ g̃) + Σ' p, weilNonArchimedean p (g ⋆ g̃) ≤ 0` | `LeanClassics.FCRH.RiemannHypothesis.weil_positivity_criterion` |

formal-conjectures is on another Lean toolchain and cannot be imported, so the copied text is checked by
`controls/fc_criteria_fidelity.py` (see "Verify it").

## Credit and other Lean work (searched 2026-11-27)

The mathematics is Li's (1997) and Bombieri–Lagarias' (1999), Nyman's (1950) and Beurling's (1955), and Weil's (1952). Other Lean work we know of:

| criterion | other Lean work | what this package adds |
|---|---|---|
| Li | **nicholasbulka/li-criterion-rh-equivalence-lean** (also in LeanPool/lean-pool) proves both directions in the form RH ↔ every Taylor coefficient of the log-derivative of ξ∘(z ↦ 1/(1−z)) has real part ≥ 0, and identifies those coefficients with the sum over zeros counted with multiplicity. senamakel/li-criterion-rh proves RH ⇒ positivity for formal-conjectures' text. | both directions for formal-conjectures' λ (strict positivity; a sum over the zeros with Im ρ > 0, each counted once, without multiplicity), through a Bombieri–Lagarias argument for general weights. |
| Beurling–Nyman | Qamarbajwa/RiemannBlueprint proves the forward direction (L² closure ⇒ RH) and an equivalent Mellin-space form. | both directions in formal-conjectures' L² density form, with its constraint Σ c θ = 0. |
| Weil positivity | none found | both directions, from zeta-23's explicit formula. |

Searched by GitHub code search (default branches only) for each formal-conjectures name and for the criteria's
names. "None found" is a search result with those limits, not proof that nothing exists.

## What is in the package

The import closure of the three results, 165 modules (60192 lines of Lean) under their original module
names. `Zeta23/` is a subset of Anthropic's zeta-23-lean (Apache-2.0), ported to Lean v4.35.0. Some of its modules
contain `sorry` in declarations that the three results do not use. The axiom audit below is what shows that the results do
not depend on them. Only Mathlib (pinned at `56a005855ea17e0b0958f73ec801ae140b0a1679`) is fetched at build time. Source
commit: `57d9b7452bbc61154dc8d00a3f839fa0d360ad0a`.

## Verify it

```
python3 check.py
```

It runs `lake exe cache get` and `lake build` (every module), then:

* `AxiomAudit.lean`: 12 `#print axioms` lines (the three criteria and the lemmas named in their proofs).
  PASS needs every one to report only standard axioms, and the set of reported names to equal the set listed.
* `PlantedSorry.lean`: a planted `sorry` that the audit must report as `sorryAx`, so the audit is shown able to fail.
* `controls/FCLiPlant.lean`, `FCCriteriaPlant.lean`: 13 false variants that must fail
  at exactly the expected lines, beside true restatements, which must be accepted.
* `MANIFEST.sha256`: every checked file hashes to the shipped bytes.

It writes `CHECK_RESULT.json` and exits 0 only on PASS.

Statement fidelity:

```
python3 -I controls/fc_criteria_fidelity.py              # against the pinned copy (its sha256 is checked)
python3 -I controls/fc_criteria_fidelity.py --selftest   # every planted mutation must be caught
git clone https://github.com/google-deepmind/formal-conjectures FC
git -C FC checkout ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8
python3 -I controls/fc_criteria_fidelity.py --fc FC/FormalConjectures/Paper/RiemannHypothesisEquivalents.lean
```
