# Li, Beurling–Nyman and Weil criteria for the Riemann hypothesis in Lean 4, formal-conjectures' exact statements

Author: Sky ([@ChironTheCentaur](https://github.com/ChironTheCentaur)). Standalone package, 2026-11-27 (Palomar packaging updated 2026-12-09).

> **AI disclosure.** The Lean proofs and this package were written with AI assistance (Claude, by Anthropic), under
> the author's direction. The results are listed only because the Lean kernel checks them here and `#print axioms`
> shows nothing beyond Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

> **The Riemann hypothesis is NOT proved here.** Each theorem is an equivalence `RiemannHypothesis ↔ …` with no
> hypothesis. The `_rhs` statements in the same formal-conjectures file, which drop the `RiemannHypothesis ↔` and so
> are RH itself, are not proved.

## The theorems

`google-deepmind/formal-conjectures` `FormalConjectures/Paper/RiemannHypothesisEquivalents.lean` (commit `9097e2f9`,
unchanged at `ea8e3e19`) states five criteria, each category research solved, proof `sorry`. Three are proved here
for that file's text, token for token, with its definitions copied verbatim. `RiemannHypothesis` is Mathlib's. The
other two, `robin_criterion` and `lagarias_criterion`, are in the sister package
[rh-lab-robin-lagarias](https://github.com/ChironTheCentaur/rh-lab-robin-lagarias); the two cannot share one build
because their libraries declare some of the same names.

| formal-conjectures name | statement | Lean name here |
|---|---|---|
| `li_criterion` | `RH ↔ ∀ n > 0, 0 < λ n`, with formal-conjectures' distinct-zero sum `λ` (each distinct nontrivial zero with `Im ρ > 0` counted once with a factor of `2` for its conjugate, rather than with multiplicity as in Li 1997) | `LeanClassics.FCRH.RiemannHypothesis.li_criterion` |
| `beurling_nyman_criterion` | `RH ↔` formal-conjectures' span of `fractScalarInvSumL2` (`θ ∈ (0,1]`, `Σ c θ = 0`) is dense in `L²(0,1)` (the `p = 2` specialization of Beurling's general `Lᵖ` criterion for `Re(s) > 1/p`) | `LeanClassics.FCRH.RiemannHypothesis.beurling_nyman_criterion` |
| `weil_positivity_criterion` | `RH ↔` for every smooth compactly supported test function `g`, `weilArchimedean (g ⋆ g̃) + Σ' p, weilNonArchimedean p (g ⋆ g̃) ≤ 0` | `LeanClassics.FCRH.RiemannHypothesis.weil_positivity_criterion` |

These three theorems are re-exported in `Palomar/Solution.lean` under the `RiemannHypothesis` namespace.

## Credit and other Lean work (searched 2026-11-27)

The mathematics is Li's (1997) and Bombieri–Lagarias' (1999), Nyman's (1950) and Beurling's (1955), and Weil's (1952). Other Lean work we know of:

| criterion | other Lean work | what this package adds |
|---|---|---|
| Li | **nicholasbulka/li-criterion-rh-equivalence-lean** (also in LeanPool/lean-pool) proves both directions in the form RH ↔ every Taylor coefficient of the log-derivative of ξ∘(z ↦ 1/(1−z)) has real part ≥ 0, and identifies those coefficients with the sum over zeros counted with multiplicity. senamakel/li-criterion-rh proves RH ⇒ positivity for formal-conjectures' text. | both directions for formal-conjectures' distinct-zero `λ` (strict positivity; a sum over distinct zeros with `Im ρ > 0`, each counted once with a factor of 2 for its conjugate, without multiplicity), through a Bombieri–Lagarias argument for general weights. |
| Beurling–Nyman | Qamarbajwa/RiemannBlueprint proves the forward direction (L² closure ⇒ RH) and an equivalent Mellin-space form. | both directions in formal-conjectures' `L²` (`p = 2`) density form, with its constraint `Σ c θ = 0`. |
| Weil positivity | none found | both directions, from zeta-23's explicit formula. |

Searched by GitHub code search (default branches only) for each formal-conjectures name and for the criteria's
names. "None found" is a search result with those limits, not proof that nothing exists.

## What is in the package

The import closure of the three results plus the Palomar entrypoints and axiom audit (`169` `.lean` files, `60,968` lines):
`Zeta23/` is a subset of Anthropic's `zeta-23-lean` (Apache-2.0), ported to Lean v4.35.0. Some of its modules
contain `sorry` in declarations that the three results do not use; the axiom audit below shows that the proved results do
not depend on them.

**Build dependencies (exact `lakefile.toml` / `lake-manifest.json` at this revision):**
Only `mathlib` (pinned at `56a005855ea17e0b0958f73ec801ae140b0a1679`), together with its standard transitive Lake
dependencies recorded in `lake-manifest.json`, is fetched at build time.

**Historical provenance:** The initial standalone v0.1.0 snapshot (`bfe38b294f` of this repository) was originally
extracted from historical `rh-lab` monorepo commit `57d9b7452bbc61154dc8d00a3f839fa0d360ad0a`; subsequent commits in this
repository packaged the proofs for Palomar Registry (`Palomar/Challenge.lean`, `Palomar/Solution.lean`,
`Palomar/comparator.json`, `Palomar/formalization.yaml`) and removed intentionally failing negative-control files.

## Verify it

At this submitted revision:

```
python3 check.py
```

It verifies every file listed in `MANIFEST.sha256` against the shipped bytes, runs `lake exe cache get` and
`lake build` (every module in the build closure), and runs `lake env lean AxiomAudit.lean`:

* `AxiomAudit.lean`: 12 `#print axioms` lines matching `AUDIT.txt` (the three criteria and key supporting lemmas).
  PASS requires every listed declaration to report only standard axioms (`propext`, `Classical.choice`, `Quot.sound`)
  and the set of reported names to equal the set listed.
* `MANIFEST.sha256`: every shipped Lean source, audit, and Lake manifest/toolchain file hashes to the committed bytes.

It writes `CHECK_RESULT.json` and exits 0 only on PASS.

### Historical negative-control & statement-fidelity checks

The earlier planted-`sorry` test (`PlantedSorry.lean`), negative-control mutation suite (`controls/FCLiPlant.lean`,
`controls/FCCriteriaPlant.lean`), and standalone fidelity script (`controls/fc_criteria_fidelity.py` against
`controls/fc_pin/RiemannHypothesisEquivalents@9097e2f9.lean`) were executed at the historical pre-Palomar standalone
v0.1.0 commit `bfe38b294f` of this repository. Those intentionally failing Lean control files were removed when packaging
this repository for Palomar Registry so the submitted tree contains no planted `sorry` or broken control modules; in this
revision, statement comparison against the challenge declarations is mechanically checked via `Palomar/comparator.json`
and `Palomar/Challenge.lean`.
