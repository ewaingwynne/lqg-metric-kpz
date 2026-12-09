# Packet T2: energy, the energy method, and the weak-limit lemma (abstract measure theory for GHM Thm 4.1)

Project `~/lqg-metric-kpz` (read `CLAUDE.md`, `briefs/_hard_rules.md`). These are the source-independent measure-
theoretic steps of the thick-point lower bound. **Read** `review/source-audit/S3.md` §3.4 steps 2, 6 (the splitting
display only), 7, 8 and §3.6 rows **G-A6a, G-A7, G-A9**, plus finding P13. Graph nodes:
`ghm15:thm4.1.lower#frostman-energy`, `ghm15:thm4.1.lower#energy-dim`, `hmp10:lem3.4` (weak-limit sub-argument) in
`DEPGRAPH.md`. Everything here is about measures on `ℂ` (or on a compact `K ⊆ ℂ`), with no GFF.

## Inputs (project, proved; do not edit)
`LQGMetricKPZ/Infrastructure/Frostman/`: `frostman_compact` (Compact.lean:114: finite μ ≠ 0 on compact K with
`μ (closedBall x r) ≤ C r^d`), `exists_compact_hausdorffMeasure_ne_zero` (Capacitability.lean:137),
`le_dimH_of_frostman` (MassDistribution.lean:51, the mass distribution principle). Mathlib: `Measure/Prokhorov.lean`
(`isCompact_closure_of_isTightMeasureSet`), `Measure/Portmanteau.lean`
(`ProbabilityMeasure.limsup_measure_closed_le_of_tendsto`), `lintegral` layer-cake (`lintegral_eq_lintegral_meas_lt`
or similar), `MeasureTheory.measure_limsup_atTop…`.

## Targets (namespace `LQGMetricKPZ`; files under `LQGMetricKPZ/Infrastructure/Energy/`)
Define the `b`-energy `energy b μ := ∫⁻ x, ∫⁻ y, ‖x − y‖₊^(−b) ∂μ ∂μ` (as `ℝ≥0∞`, with the convention for `x = y`
that makes the diagonal infinite unless μ has no atoms — state what you choose).
1. **Frostman ⇒ finite energy** (G-A6a, P13): if `μ` is finite and `μ (closedBall x r) ≤ C r^d` for all `x`, `r > 0`,
   then `energy d' μ < ⊤` for every `0 ≤ d' < d` (layer cake / dyadic shells).
2. **Energy method** (G-A9, Peres–Mörters Thm 4.27): if `ν` is a finite measure, `ν F ≠ 0` (F Borel, or arbitrary with
   `ν` outer) and `energy b ν < ⊤`, then `ofReal b ≤ dimH F` (route: ν-a.e. finite potential, restriction to
   `{x | ν(B(x,r)) ≤ M r^b ∀ r ≤ r₀}`, then `le_dimH_of_frostman`).
3. **Weak-limit lemma** (G-A7, the "usual argument"), stated abstractly: `K ⊆ ℂ` compact; random finite measures
   `ν n ω` on `K` (measurable in ω in whatever form the consumer can supply: e.g. `ν n ω = ∑ z ∈ Fin. set, f n z ω • μ|_{S}`
   — design the hypothesis so that T3 can discharge it; the GHM ν_n are finite sums of weighted restrictions of a
   fixed μ to half-open squares, weights `1_{E^n(z)} / P(E^n(z))`); closed sets `F k` with `ν n ω` supported in `F k`
   for `n ≥ k`; uniform bounds `E[ν n (K)] = 1`, `E[ν n (K)^2] ≤ M`, `E[energy b (ν n)] ≤ M`. Conclusion: there is a
   measurable event `G` with `P G > 0` such that for every `ω ∈ G` there is a finite measure `ν` with
   `ν (⋂ k, F k) > 0` and `energy b ν < ⊤` (Paley–Zygmund, reverse Fatou for `limsup`, Prokhorov on `K`, Portmanteau
   for closed sets and lower semicontinuity of the energy). **Export the event `G` and its measurability** — T3's
   zero-one law needs it (S3 §3.5 (c)).
These are new infrastructure; no frozen file is touched.

## Rules specific to this packet
- Budget ~800–1,500 lines; split files at 1,500 lines (aim ≤ 400 per file).
- Use exact Mathlib names; search before reproving (`lean-search-discovery` habits: grep `.lake/packages/mathlib`).

## Checks
`export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"; cd ~/lqg-metric-kpz && lake build LQGMetricKPZ.Infrastructure.Energy.<Module>`
(no `lake clean`; `df -h ~` first). `#print axioms` for every public theorem via a probe in `.lake/probes/T2/`
(delete each probe by explicit name).

## Hard rules (verbatim)
See `briefs/_hard_rules.md` — they all apply (no sorry/admit/axiom in `LQGMetricKPZ/` **at any time, including
drafts** — drafts with `sorry` live only in `.lake/probes/T2/`; no heartbeat overrides; no commits; no subagents;
namespace `LQGMetricKPZ`; no name clashes; base theorems only if unconditional). Do not edit existing files. Another
worker is writing `LQGMetricKPZ/Internal/Thick/`: do not touch it.

## Stop condition and handoff
Stop when the targets compile sorry-free with standard axioms, or when blocked (land every finished lemma; report
the exact blocking statement). The route is a suggestion: correct it if wrong. Handoff: files; approach; exact
commands and outputs; axioms; anything unproved or uncertain; the exact statement of target 3 (T3 must consume it).
