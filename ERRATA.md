# Author rulings, AUTO decisions and errata

## Author rulings

- **R1 (2026-12-08, Q1).** Whole-plane setting: U = ℂ, h a whole-plane GFF plus a continuous
  function (`IsGFFPlusCont`), D any strong γ-LQG metric (`IsStrongLQGMetric γ D`), γ ∈ (0,2).
- **R2 (2026-12-08, Q2).** "Random Borel set independent from h": deterministic Borel X, plus the
  product-space form (Ω × Ω', P ⊗ P'), h = h(ω), X = X(ω') Borel, conclusion "for P'-a.e. ω',
  P-a.s.".
- **R3 (2026-12-08, Q3).** γ = √(8/3) statements (Cor 1.11, the value (4+√15)/6 in the discussion of
  Cor 1.10) are formalized as conditional versions under distinct names, with the hypotheses
  d_{√8/3} = 4 (and, for Cor 1.11, quantum dimension ≤ 2 of each complementary-component boundary),
  recorded as deviations in RESULTS.md.
- **R4 (2026-12-08, Q4).** `leobon12/lean-formalizations` @ `d9e0f7d` is used as an unmodified Lake
  git dependency; nothing is copied without a PROVENANCE entry; attribution in README.

## AUTO decisions (retroactive veto)

- **AUTO-1.** Adopt the base pins (Lean v4.34.0-rc2, Mathlib a4c8ef0a) and a non-module layout
  (the base is not a module project); frozen-anchor checker runs with `--allow-non-module`.
- **AUTO-2.** Dimensions via Mathlib `dimH`, with a proved lemma that the paper's ball-content
  definition (1.5)–(1.6) gives the same value (two fresh reviews required before freeze).

## Errata (source typos, AUTO unless noted)

Recorded in PLAN.md §7 (M1); to be confirmed by the M1 source audits.
