# Packet FR-N — dyadic net content and the increasing sets lemma (Mathlib-only infrastructure)

Project `~/lqg-metric-kpz` (read `CLAUDE.md`, `briefs/_hard_rules.md`). **Design (read it fully):
`review/plans/frostman-borel-design.md` §1 (net content M) and §2 (increasing sets lemma, with a complete
prose proof).** Off-frontier infrastructure, recorded reason: Frostman's lemma for Borel sets, needed by
(1.8) = GHM15 Thm 4.1.

Existing, sealed-quality code you may import and reuse (do NOT edit):
`LQGMetricKPZ/Infrastructure/Frostman/Dyadic.lean` (half-open dyadic squares over ℤ×ℤ, parents,
partition), `FiniteLevel.lean`, `Content.lean`, `CoverNull.lean`, `Construct.lean`, `Compact.lean`
(`frostman_compact`), `MassDistribution.lean`. Read `Dyadic.lean` first and reuse its square type and
nesting lemmas where they fit; add what is missing in your own files.

## Targets (namespace `LQGMetricKPZ`; names may vary, report them)

```lean
/-- dyadic net content of exponent d: inf over countable covers by half-open dyadic squares of
level ≥ 0 of Σ side^d (defined via `OuterMeasure.ofFunction`, design §1) -/
noncomputable def netContent (d : ℝ) : OuterMeasure ℂ

theorem netContent_iUnion_of_monotone {d : ℝ} (hd : 0 < d) {E : ℕ → Set ℂ} (hE : Monotone E) :
    netContent d (⋃ i, E i) = ⨆ i, netContent d (E i)
```
Plus the basic API the later packets need: `netContent d Q ≤ side(Q)^d` for a dyadic square, and the
characterisation of `netContent d E` as the infimum over (countable, pairwise disjoint) dyadic families
covering E (design §2 step 1).

## Files (yours)
`LQGMetricKPZ/Infrastructure/Frostman/NetContent.lean`, `.../IncreasingSets.lean` (split further as
needed; ≤ 1500 lines each, aim ≤ 600). Mathlib + the existing Frostman files only.

## Checks
`export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"; cd ~/lqg-metric-kpz && lake build LQGMetricKPZ.Infrastructure.Frostman.IncreasingSets`
(the base is built now, so `lake build` of your own modules is fine; do not build anything else, do not
`lake clean`). `#print axioms` for each public theorem in a probe under `.lake/probes/FR-N/` (delete
it with `rm .lake/probes/FR-N/<file>` naming each file explicitly — wildcard rm is blocked).

## Hard rules (verbatim)
See `briefs/_hard_rules.md` — they all apply (no sorry/admit/axiom in `LQGMetricKPZ/`, no heartbeat
overrides, drafts only in `.lake/probes/`, no commits, no subagents, namespace `LQGMetricKPZ`, no name
clashes). Do not edit existing files.

## Stop condition and handoff
Stop when `netContent_iUnion_of_monotone` compiles sorry-free with standard axioms, or when blocked (land
every finished lemma; report the exact blocking statement). The design's proof is a suggestion: if a
step is wrong, say so and fix it. Use the full budget; land pieces as you go; do not stop after one
helper. Handoff: files; approach; exact commands and outputs; axioms; anything unproved or uncertain.
