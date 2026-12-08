# Packet FR-H — Hausdorff content: comparisons with net content and with μH, decreasing compacts

Project `~/lqg-metric-kpz` (read `CLAUDE.md`, `briefs/_hard_rules.md`). **Design:
`review/plans/frostman-borel-design.md` §1 (comparisons (a), (b), (c)) and §3 (upper continuity on
decreasing compacts).** Off-frontier infrastructure (Borel Frostman, needed by (1.8)).

Existing code to import and reuse (do NOT edit): `LQGMetricKPZ/Infrastructure/Frostman/*.lean`, in
particular `NetContent.lean` (`LQGMetricKPZ.netContent d : OuterMeasure ℂ`, its API
`netContent_dSq_le`, `netContent_eq_iInf_family`, `netContent_eq_iInf_disjoint_family`),
`NetSquares.lean`, `Dyadic.lean` (squares `dSq n k`, side `(1/2)^n`), `CoverNull.lean`.

## Targets (namespace `LQGMetricKPZ`; names may vary, report them)

```lean
/-- Hausdorff content H^d_∞: inf over countable covers by arbitrary sets of Σ ediam^d -/
noncomputable def hContent (d : ℝ) : OuterMeasure ℂ   -- e.g. OuterMeasure.ofFunction (fun s => ediam s ^ d) _

-- (a) net content dominates Hausdorff content up to a constant
theorem hContent_le_netContent {d : ℝ} (hd : 0 < d) (E : Set ℂ) :
    hContent d E ≤ (2 : ℝ≥0∞) ^ d * netContent d E      -- any explicit finite constant is fine
-- (b) the converse on bounded sets (for E inside a unit square, or inside a fixed ball; state what you prove)
theorem netContent_le_hContent {d : ℝ} (hd : 0 < d) {E : Set ℂ} (hE : E ⊆ <unit square or ball>) :
    netContent d E ≤ C_d * hContent d E                  -- C_d an explicit finite constant depending on d
-- (c) relation with Hausdorff measure
theorem hContent_le_hausdorffMeasure {d : ℝ} (hd : 0 < d) (E : Set ℂ) : hContent d E ≤ μH[d] E
theorem hausdorffMeasure_eq_zero_of_hContent_eq_zero {d : ℝ} (hd : 0 < d) {E : Set ℂ}
    (h : hContent d E = 0) : μH[d] E = 0
-- §3 upper continuity along decreasing compacts
theorem hContent_iInter_of_antitone_compact {d : ℝ} (hd : 0 < d) {K : ℕ → Set ℂ}
    (hK : ∀ k, IsCompact (K k)) (hanti : Antitone K) :
    hContent d (⋂ k, K k) = ⨅ k, hContent d (K k)
```

Notes: for (b) a set of ediam e ∈ (0, 1] meets at most 4 dyadic squares of level n with
2⁻ⁿ⁻¹ < e ≤ 2⁻ⁿ (it lies in a 2×2 block); a set of ediam 0 is a point (cover by squares of level n → ∞,
cost → 0); sets of ediam > 1 meeting the unit square are replaced by the unit square (or the ≤ 4
level-0 squares covering the bounded region), cost ≤ C ≤ C e^d. Make sure the constant is finite and
independent of E. Mathlib names you may need: `OuterMeasure.ofFunction_le`, `OuterMeasure.le_ofFunction`,
`Metric.thickening`, `EMetric.diam`, `Measure.hausdorffMeasure_le_liminf_tsum`,
`MeasureTheory.Measure.mkMetric_apply`, `OuterMeasure.mkMetric'.pre`.

## Files (yours)
`LQGMetricKPZ/Infrastructure/Frostman/HContent.lean`, `.../HContentCompact.lean` (split as needed;
≤ 1500 lines each, aim ≤ 600).

## Checks
`export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"; cd ~/lqg-metric-kpz && lake build LQGMetricKPZ.Infrastructure.Frostman.HContentCompact`
(only your own modules; no `lake clean`). `#print axioms` for each public theorem in a probe under
`.lake/probes/FR-H/` (delete each probe file by explicit name; wildcard rm is blocked).

## Hard rules (verbatim)
See `briefs/_hard_rules.md` — they all apply (no sorry/admit/axiom in `LQGMetricKPZ/`, no heartbeat
overrides, drafts only in `.lake/probes/`, no commits, no subagents, namespace `LQGMetricKPZ`, no name
clashes). Do not edit existing files.

## Stop condition and handoff
Stop when all targets compile sorry-free with standard axioms, or when blocked (land every finished lemma;
report the exact blocking statement). The design is a suggestion: correct it if wrong. Use the full
budget; land pieces as you go; do not stop after one helper. Handoff: files; approach; exact commands and
outputs; axioms; anything unproved or uncertain.
