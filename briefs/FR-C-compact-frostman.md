# Packet FR-C — Frostman's lemma for compact subsets of ℂ (Mathlib-only infrastructure)

Project `~/lqg-metric-kpz` (read `CLAUDE.md`, `briefs/_hard_rules.md`, and §2 of
`review/M0-survey-mathlib-hausdorff.md`, especially §2.1, §2.5 and §2.7 "S1"). Off-frontier
infrastructure, recorded reason: every route to GHM15 Thm 4.1 (the paper's (1.8)) needs it.

## Goal (exact targets, namespace `LQGMetricKPZ`)

```lean
open MeasureTheory Metric ENNReal NNReal

/-- Frostman's lemma, compact case. -/
theorem frostman_compact {K : Set ℂ} (hK : IsCompact K) {d : ℝ} (hd : 0 < d)
    (hK0 : μH[d] K ≠ 0) :
    ∃ μ : Measure ℂ, IsFiniteMeasure μ ∧ μ Kᶜ = 0 ∧ μ K ≠ 0 ∧
      ∃ C : ℝ≥0, ∀ (x : ℂ) (r : ℝ), 0 < r → μ (closedBall x r) ≤ C * ENNReal.ofReal r ^ d

/-- Mass distribution principle (converse direction; survey §2.1 probe). -/
theorem le_dimH_of_frostman (μ : Measure ℂ) {d : ℝ≥0} {C : ℝ≥0}
    (h : ∀ (x : ℂ) (r : ℝ), 0 < r → μ (closedBall x r) ≤ C * ENNReal.ofReal r ^ (d : ℝ))
    {A : Set ℂ} (hA : μ A ≠ 0) : (d : ℝ≥0∞) ≤ dimH A
```

You may adjust binder style (e.g. `d : ℝ≥0` instead of `ℝ` with `0 < d`) only if the mathematical content
is the same or stronger; report any change. Useful corollary to add if cheap:
`frostman_compact_of_lt_dimH (hK : IsCompact K) (hd : 0 < d) (hlt : ENNReal.ofReal d < dimH K)` with the
same conclusion (via `hausdorffMeasure_of_lt_dimH`).

## Suggested route (survey §2.7 S1 — a suggestion; correct it if wrong)

Reduce to K inside a unit lattice square; half-open dyadic squares; finite-level min-recursion
w_n(Q) = min(|Q|^d, Σ children w_{n+1}) from level N down, and the downward split of mass; mass lower
bound from the dyadic content of K (≥ c · H^d_∞(K) > 0, uniformly in N; this needs μH[d] K ≠ 0 ⇒
H^d_∞(K) > 0); weak limit of μ_N on the compact space ↥K (`isCompact_setOfPred_finiteMeasure_le_of_compactSpace`,
Portmanteau); ball bound by ≤ 4 (or 9) dyadic squares.

## Files (yours; create them)

`LQGMetricKPZ/Infrastructure/Frostman/Dyadic.lean`, `.../Content.lean`, `.../FiniteLevel.lean`,
`.../Compact.lean`, `.../MassDistribution.lean` (split further as needed; ≤ 1500 lines each, aim ≤ 600).
Imports: Mathlib modules only (narrow imports preferred, `import Mathlib` is NOT allowed).

## Checks

The base library is compiling in the background: do NOT run `lake build`. Compile each file with
`export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"; cd ~/lqg-metric-kpz && lake env lean LQGMetricKPZ/Infrastructure/Frostman/<File>.lean`
(files that import your other files: compile those first with
`lake env lean -o .lake/build/lib/lean/LQGMetricKPZ/Infrastructure/Frostman/<File>.olean LQGMetricKPZ/Infrastructure/Frostman/<File>.lean`
— create the directory first; if that does not work, tell me and keep everything that must import each
other in as few files as possible). For each public theorem run `#print axioms` in a probe under
`.lake/probes/FR-C/` (delete afterwards): only `propext`, `Classical.choice`, `Quot.sound` allowed.

## Hard rules (verbatim)

See `briefs/_hard_rules.md` — they all apply. In particular: no `sorry`/`admit`/`axiom` anywhere in
`LQGMetricKPZ/`; no heartbeat overrides; drafts with `sorry` only in `.lake/probes/`; do not commit; do
not spawn subagents; namespace `LQGMetricKPZ`; check name clashes (`grep -rn "theorem <name>\|def <name>"`
in Mathlib is not needed for namespaced names, but avoid clashes within the project).

## Stop condition and handoff

Stop when both targets compile sorry-free with standard axioms, or if after a serious attempt the route is
blocked (then land every finished lemma, and report the exact blocking statement). Use the full budget;
land pieces as you go; do not stop after one helper. Handoff: files; approach; exact commands and outputs;
axioms; anything unproved or uncertain.
