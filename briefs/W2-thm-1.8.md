# Packet W2: the worst-case bounds of Theorem 1.8 — (1.15) in full, (1.14) below the threshold

Project `~/lqg-metric-kpz` (read `CLAUDE.md`, `briefs/_hard_rules.md`). Source: paper §4,
`source/arxiv-src/metric-kpz-final.tex` L1011–L1345 (`source/paper.txt` around L1094–L1457). **Read in full**
`review/source-audit/S2.md` §3–§4 and §6: the paper's proofs contain errors that you must repair as S2 says —
**F1 / F1′** (the "top ⌊2^{xn}⌋ squares lie in the low classes" claim is false; split by classes k < k(x) and
k ≥ k(x)), **F3** (the count is ≤ 2^{ℓ(m+1)}, not 2^{ℓm+1}), **P10/P10′** (the union claims use the "empty" parts
of Lemmas 4.1/4.3), **P11** (fix ζ = 1/j so the a.s. event does not depend on X), **T5/T6** (ζ small depending on
x, ℓ; k(x) ≥ 1), **G7** (covers by dyadic squares from Hausdorff content). Graph nodes (target statements):
`thm:1.8#*`, `thm:1.8.quantum`, `thm:1.8.quantum#*`, `thm:1.8.euclid`, `thm:1.8.euclid#*`, `eq:1.15#h-monotone` in
`DEPGRAPH.md`.

## Inputs already proved (project)
- `LQGMetricKPZ/Internal/Tiling/` (packet W1): `dyadicSquares`, `tiling`, `tilingOf_covers`, `qdiam`, `lem_4_1`,
  `lem_4_1_empty`, `lem_4_1_top`, `lem_4_2`, `lem_4_3`, `lem_4_3_empty`, `largeTiles` (read their exact statements).
- `LQGMetricKPZ/Internal/Reduction/Normalize.lean`: `exists_normalized_ae_dimQ_eq` (GFF + continuous ↦ normalized
  whole-plane GFF without changing `dimQ`).
- `LQGMetricKPZ/Infrastructure/BallContent.lean` (paper's ball-content dimension = `dimH`), `LQGMetricKPZ.dimQ`
  (`Frozen/Defs/DimQ.lean`, sealed; `dimQ D X = dimH (D.pt '' X)`), `LQGMetricKPZ/Internal/BaseInputs.lean`.

## Reduction to the unit square (`thm:1.8#reduce-unit-square`)
The anchors quantify over every Borel `X ⊆ ℂ`. W1's lemmas are for `[0,1]²`. Choose one (report which):
(a) generalize the W1 counting lemmas to `[−N,N]²` (check whether the base `DFGPS.lem3_19SqU` / Prop 3.1 inputs are
uniform over compact sets — preferred, no new external input), then countable stability `dimH_iUnion`; or
(b) translation by axiom IV + translation invariance of the whole-plane GFF modulo constants (graph external
`ext:ds11-wpgff-affine-invariance`; only if the base proves it unconditionally — report the name).
New files only: put generalized lemmas in new files; do not edit W1's files.

## Targets (namespace `LQGMetricKPZ.Internal`; files under `LQGMetricKPZ/Internal/WorstCase/`)
1. `thm_1_8_quantum_lt`: for `IsStrongLQGMetric γ D`, `IsGFFPlusCont h P` (probability `P`):
   `∀ᵐ ω ∂P, ∀ X : Set ℂ, MeasurableSet X → dimH X < ENNReal.ofReal (2 − γ^2/2) → dimQ (D (h ω)) X ≤
   ENNReal.ofReal ((dimH X).toReal / (xiGamma γ * (Q γ − Real.sqrt (4 − 2 * (dimH X).toReal))))` — exactly the
   first conjunct of the frozen `LQGMetricKPZ.thm_1_8_quantum` (`LQGMetricKPZ/Frozen/Anchors/thm_1_8_quantum.lean`,
   read-only, DRAFT_SORRY: **do not import it**). The second conjunct (d_γ branch) is NOT in this packet: it needs
   Theorem 1.4's lower-bound half (S2-P6), a later packet.
2. **Provider** `LQGMetricKPZ/Internal/Anchors/thm_1_8_euclid.lean` (empty stub; you own it):
   `theorem LQGMetricKPZ.Internal.thm_1_8_euclid` with **exactly** the binders and conclusion of the frozen
   `LQGMetricKPZ.thm_1_8_euclid` (copy byte-for-byte except the name/namespace; keep the stub's header docstring).
   The `≥ 2/(ξQ)` branch is `dimH X ≤ 2` in ℂ. Watch the `ℝ≥0∞` conventions (`toReal` of `⊤` is 0: is the
   `dimQ < ofReal(2/(ξQ))` hypothesis enough to make `dimQ` finite? yes, it is `< ofReal _ < ⊤`).
Do not add hypotheses to either target; measurability of X may be unused.

## Rules specific to this packet
- Budget ~1,200–2,500 lines; split files at 1,500 lines. Real-analysis facts (monotonicity of the bounds,
  `h(ℓ) < 2` for `ℓ < 2/(ξQ)`, the roots `γ` and `4/γ`) are short lemmas; `S2.md` §1 lists numeric checks.
- If you find another error in the paper's argument, stop that branch and report it with a counterexample.

## Checks
`export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"; cd ~/lqg-metric-kpz && lake build LQGMetricKPZ.Internal.Anchors.thm_1_8_euclid`
and your `WorstCase` modules (no `lake clean`; `df -h ~` first). `#print axioms` for every public theorem via a probe
in `.lake/probes/W2/` (delete each probe by explicit name).

## Hard rules (verbatim)
See `briefs/_hard_rules.md` — they all apply (no sorry/admit/axiom in `LQGMetricKPZ/`, no heartbeat overrides,
drafts only in `.lake/probes/`, no commits, no subagents, namespace `LQGMetricKPZ`, no name clashes, base theorems
only if unconditional — report the unconditional chain you used). Do not edit existing files other than the
provider stub. Another worker is writing `LQGMetricKPZ/Internal/CircleAvg/`: do not touch it.

## Stop condition and handoff
Stop when the targets compile sorry-free with standard axioms, or when blocked (land every finished lemma; report
the exact blocking statement). The route is a suggestion: correct it if wrong. Handoff: files; approach; exact
commands and outputs; axioms; base chain used; anything unproved or uncertain.
