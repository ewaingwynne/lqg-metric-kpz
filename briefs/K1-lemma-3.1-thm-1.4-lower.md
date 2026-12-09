# Packet K1: Lemma 3.1 and the lower-bound half of Theorem 1.4 (with the extended ℓ range), and dim^γ ℂ ≤ d_γ

Project `~/lqg-metric-kpz` (read `CLAUDE.md`, `briefs/_hard_rules.md`). Source: paper §3,
`source/arxiv-src/metric-kpz-final.tex` L937–L1010 (`source/paper.txt` around L1004–L1093). **Read in full**
`review/source-audit/S2.md` §2 (Lemma 3.1: steps 1–8, typos T1–T4, repairs **P2** (take ℓ ∈ (0, 4d_γ/γ²), which
yields dim^γ X ≤ d_γ), **P4** (Hölder factor), gaps **G1** (uniform-in-p moment constant via log-convexity),
**G2** (sup over compact K of Var h_1(z)), **G3** (measurability)) and §2.4. Graph nodes (target statements):
`lem:3.1`, `lem:3.1#*`, `thm:1.4#lower-*`, `thm:1.4#lower-dgamma-bound` in `DEPGRAPH.md`.

## Inputs
- Base: `L319.moment_eps` (`.lake/packages/lean-formalizations/LQGMetric/Papers/DFGPS/L3_19Fin.lean:37`, read S2 §2.2
  step 3 on how to instantiate it), `CircleAvgIndep.indepFun_circleAvg_restrict`, `variance_cInc_one`,
  `CircleAvg.map_cInc`, `GM.gm_eq1_15`, `MetricGeometry.edist_le_internalEDist`; `LQGMetricKPZ/Internal/BaseInputs.lean`
  (unconditional wrappers; add new wrappers only in a new file). S2 §5 lists unconditional discharges.
- Project: `LQGMetricKPZ/Internal/Reduction/Normalize.lean` (`exists_normalized_ae_dimQ_eq`),
  `LQGMetricKPZ/Infrastructure/BallContent.lean` (`ballDim_eq_dimH`, ball covers with centres in X — S1 §2),
  `LQGMetricKPZ.dimQ` (`Frozen/Defs/DimQ.lean`, sealed). `dGamma γ`, `xiGamma γ`, `Q γ`: base; the facts
  `xiGamma γ * dGamma γ = γ`, `Q = 2/γ + γ/2`, `d_γ > 2` — find them in the base (`dzzChiIdent_holds`, DZZ chain) or
  prove them; report.

## Targets (namespace `LQGMetricKPZ.Internal`; files under `LQGMetricKPZ/Internal/KPZ/`)
1. **Lemma 3.1** in the Lean form of S2 §2.2 step 7: for `p ∈ (0, 4 d_γ/γ²)`, compact `K`, normalized whole-plane GFF:
   `∀ η > 0, ∃ r₀ > 0, ∀ r ∈ (0, r₀), ∀ z ∈ K, E[(sup_{u,v ∈ B_r(z)} D_h(u,v))^p] ≤ r^{ξQp − ξ²p²/2 − η}` (as a
   lintegral of `ENNReal.ofReal`, uniform over probability spaces `(Ω, P, h)`).
2. **Theorem 1.4, lower-bound half** for deterministic Borel `X` and `IsGFFPlusCont h P`:
   `∀ᵐ ω, dimQ (D (h ω)) X ≤ ofReal (dGamma γ)` and, writing `s = (dimQ (D (h ω)) X).toReal`,
   `(dimH X).toReal ≥ ξ Q s − ξ² s² / 2` (state it as you find cleanest; ℓ ranges over rationals in `(0, 4d_γ/γ²)`).
3. `dimQ_univ_le_dGamma`: `∀ᵐ ω, dimQ (D (h ω)) univ ≤ ofReal (dGamma γ)` (countable stability over balls `B_n(0)`),
   hence `∀ᵐ ω, ∀ X, dimQ (D (h ω)) X ≤ ofReal (dGamma γ)` (monotonicity). This is the upper half of Cor 1.7 and
   the input of the d_γ branch of Theorem 1.8.
Do not touch any frozen file; these are internal theorems.

## Rules specific to this packet
- Budget ~1,000–2,000 lines; split files at 1,500 lines.
- If an S2 repair does not close, stop that piece and report the exact failing inequality.

## Checks
`export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"; cd ~/lqg-metric-kpz && lake build LQGMetricKPZ.Internal.KPZ.<Module>`
(no `lake clean`; `df -h ~` first). `#print axioms` for every public theorem via a probe in `.lake/probes/K1/`
(delete each probe by explicit name).

## Hard rules (verbatim)
See `briefs/_hard_rules.md` — they all apply (no sorry/admit/axiom in `LQGMetricKPZ/`, no heartbeat overrides,
drafts only in `.lake/probes/`, no commits, no subagents, namespace `LQGMetricKPZ`, no name clashes, base theorems
only if unconditional — report the unconditional chain you used). Do not edit existing files. Another worker is
writing `LQGMetricKPZ/Internal/WorstCase/` and `LQGMetricKPZ/Internal/Anchors/thm_1_8_euclid.lean`: do not touch them.

## Stop condition and handoff
Stop when the targets compile sorry-free with standard axioms, or when blocked (land every finished lemma; report
the exact blocking statement). The route is a suggestion: correct it if wrong. Handoff: files; approach; exact
commands and outputs; axioms; base chain used; anything unproved or uncertain.
