# Brief AU-3: fresh seal audit of `remark_1_9`

You are a fresh, refute-first auditor. Follow `~/.claude/skills/lean-statement-audit/SKILL.md` exactly.
Read-only: you edit nothing except your report `review/audits/AU-3-remark-1-9.md`.

## Target (SEALED this turn; manifest `frozen-anchor-manifest.json`)
`thm.remark_1_9.v1` — `LQGMetricKPZ/Frozen/Anchors/remark_1_9.lean`, export `LQGMetricKPZ.remark_1_9`, provider
`LQGMetricKPZ.Internal.remark_1_9` (`LQGMetricKPZ/Internal/Anchors/remark_1_9.lean`). Source: paper Remark 1.9,
display (1.13) (`source/paper.txt` around L471–L489; TeX `source/arxiv-src/metric-kpz-final.tex` around
L486–L493), citing DFGPS Thm 1.7. Rulings in `ERRATA.md` (R1 whole plane, R5 surface, AUTO-2 dimension = Mathlib
`dimH`, AUTO-19). Graph: `rem:1.9`, `rem:1.9#*`, `red:normalize`, `dfg19:thm1.7.holder` in `DEPGRAPH.md`.
Approved bytes: `review/plans/M2-surface-draft.lean.txt` (sha256
e54af23fc42ad794c4876e36db4f0ec385ce9423f87c2a65e9b0734bb1835354), approval `review/approvals/M1-M2.md`.

## Provider chain to audit (all project code; refute it)
- `LQGMetricKPZ/Internal/Reduction/WeylDim.lean`: Weyl scaling preserves `dimH` of images (local bi-Lipschitz).
- `LQGMetricKPZ/Internal/Reduction/Normalize.lean`: `exists_normalized_decomp`, `exists_normalized_ae_dimQ_eq`.
- `LQGMetricKPZ/Internal/Holder/{Deterministic,Pathwise,Dimension}.lean`: `holder_dim_bounds_ae` (normalized case;
  from DFGPS Prop 3.18 via `LQGMetricKPZ/Internal/BaseInputs.lean`). This chain has **not** been audited before:
  check that its base inputs are unconditional (CLAUDE.md hard rule 13) and that it actually proves the
  bi-Hölder dimension bounds with the exponents ξ(Q+2) and ξ(Q−2) as in (1.13).

## Checks (verdict + evidence for each)
- Bytes: statement equals the approved one; only the body changed. `tools/check.sh --quick`.
- Statement vs source: binders/quantifiers (a.s. *simultaneously* for all Borel X — is that what the paper
  claims, or stronger/weaker?), exponents, division conventions in `ℝ≥0∞` (what happens if `dimH X = ∞`, or if
  `ξ(Q−2) ≤ 0` — check it is positive for γ ∈ (0,2)), carriers. Classify every binder.
- Provider: consumes the intended predecessors; no hidden hypotheses; helper hypotheses are discharged.
- Axioms: `python3 -I tools/leanprobe.py axioms LQGMetricKPZ.Frozen.Anchors.remark_1_9 LQGMetricKPZ.remark_1_9`.
- Quarantine: only the anchor imports the provider module.

Environment: `export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"`. Build only
`lake build LQGMetricKPZ.Frozen.Anchors.remark_1_9`; transient probes only in `.lake/probes/AU3/` (delete them);
no `lake clean`, no commit, no subagents.

## Report
`review/audits/AU-3-remark-1-9.md`: verdict per check, then overall `ACCEPT` or `REJECT`. Final message: the
verdict and any failure.
