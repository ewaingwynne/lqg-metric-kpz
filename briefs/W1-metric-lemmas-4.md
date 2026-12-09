# Packet W1: Lemmas 4.1, 4.2, 4.3 (dyadic squares, the random tiling ℛ_m, counting bounds)

Project `~/lqg-metric-kpz` (read `CLAUDE.md`, `briefs/_hard_rules.md`). Source: paper §4,
`source/arxiv-src/metric-kpz-final.tex` L1011–L1223 (`source/paper.txt` around L1094–L1330). **Read in full**
`review/source-audit/S2.md` §3 (reduction, Lemma 4.1), §4.2 (ℛ_m, Lemma 4.2), §4.3 (Lemma 4.3, gap G6 and its
direct route), §5.3–5.4 (base DFGPS Lemma 3.19 / 3.21 / Prop 3.1 and their unconditional discharges), §6 G-list
and §7 conventions. Graph nodes (read their fields, they are the target statements): `def:Dn`, `def:Rm`,
`def:Rm#covering`, `lem:4.1`, `lem:4.1#*`, `lem:4.2`, `lem:4.2#*`, `lem:4.3`, `lem:4.3#*` in `DEPGRAPH.md`.
For Lemma 4.3 follow **`lem:4.3#route-direct`** (AUTO-12: Prop 3.1 at the centre `prop3_1_centre_ann`, Gaussian
tail of `h_{2^{-n}}(z) − h_1(0)` uniform in `z ∈ [0,1]²`, sum over `n ≤ tm`), not the paper's literal route.

## Setting
`γ ∈ (0,2)`, `D` with `IsStrongLQGMetric γ D`, `h` with `IsNormalizedWPGFF h P` on a probability space (the WLOG
reduction is already proved: `LQGMetricKPZ/Internal/Reduction/Normalize.lean`). `ξ = xiGamma γ`, `Q = Q γ`.
Base inputs: see S2 §5 and `LQGMetricKPZ/Internal/BaseInputs.lean` (`Base.dfgpsProp3_18`, wrappers you may extend
in a **new** file — do not edit BaseInputs.lean); `GM.gm_eq1_15` (strong ⇒ weak with `c_r = r^{ξQ}`). Measurability
of bad events: use outer measure (`P S` for any set `S`) or measurable hulls (S2 G6a).

## Targets (namespace `LQGMetricKPZ.Internal`; files under `LQGMetricKPZ/Internal/Tiling/`; names may vary)
1. `dyadicSquares n : Set (Set ℂ)` (closed dyadic squares of side `2^{-n}` in `[0,1]²`, or half-open — say which and
   why), and the random tiling `tiling m ω` (`ℛ_m`, tex:L1176–L1190), with the covering claim `def:Rm#covering`.
2. **Lemma 4.1** (both conclusions; probabilities `≥ 1 − O(2^{−αn})` stated with an explicit constant `C` and
   `α > 0` chosen after `s, ζ`, uniform in `n`).
3. **Lemma 4.2** (deterministic given a length metric).
4. **Lemma 4.3** (both conclusions), via `lem:4.3#route-direct`.
Quantifier order exactly as in the nodes' SOURCE_QUANTIFIERS. State the "o_n(1)" estimates with explicit
`∀ δ > 0, ∃ N, ∀ n ≥ N` form.

## Rules specific to this packet
- Internal helpers only; no frozen file is touched. Budget ~900–1,800 lines; split files at 1,500 lines.
- Measure every new base import with `python3 -I tools/closure/clos.py <Module>` and import narrowly.

## Checks
`export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"; cd ~/lqg-metric-kpz && lake build LQGMetricKPZ.Internal.Tiling.<Module>`
(only your modules; no `lake clean`; `df -h ~` first — disk is shared). `#print axioms` for every public theorem via
a probe in `.lake/probes/W1/` (delete each probe by explicit name).

## Hard rules (verbatim)
See `briefs/_hard_rules.md` — they all apply (no sorry/admit/axiom in `LQGMetricKPZ/`, no heartbeat overrides,
drafts only in `.lake/probes/`, no commits, no subagents, namespace `LQGMetricKPZ`, no name clashes, base theorems
only if unconditional — report the unconditional chain you used). Do not edit existing files. Another worker is
writing `LQGMetricKPZ/Internal/CircleAvg/`: do not touch it.

## Stop condition and handoff
Stop when the targets compile sorry-free with standard axioms, or when blocked (land every finished lemma; report
the exact blocking statement). The route is a suggestion: correct it if wrong. Handoff: files; approach; exact
commands and outputs; axioms; base chain used; anything unproved or uncertain.
