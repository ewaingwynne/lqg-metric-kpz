# Brief AU-5: fresh seal audit of Cor 1.10 (three anchors) and Cor 1.11

You are a fresh, refute-first auditor. Follow `~/.claude/skills/lean-statement-audit/SKILL.md` exactly.
Read-only: you edit nothing except your report `review/audits/AU-5-cor-1.10-1.11.md`.

## Targets (all SEALED this turn; manifest `frozen-anchor-manifest.json`)
`thm.cor_1_10_rectifiable.v1`, `thm.cor_1_10_geodesic.v1`, `thm.cor_1_10_sqrt83_of_dGamma.v1`,
`thm.cor_1_11_of_dGamma.v1` — files `LQGMetricKPZ/Frozen/Anchors/<name>.lean`, providers
`LQGMetricKPZ.Internal.<name>` in `LQGMetricKPZ/Internal/Anchors/<name>.lean`, helpers `LQGMetricKPZ/Internal/Cor/`.
Source: paper Cor 1.10, Cor 1.11 (`source/paper.txt` around L490–L530; TeX around L500–L530). Rulings `ERRATA.md`:
**R3** (conditional √(8/3) versions: hypothesis `dGamma √(8/3) = 4`, and for Cor 1.11 the hypothesis that the quantum
dimension of the frontier is ≤ 2 replaces [Bet15]/[MS15, LG19]), **R7** (closed ball), R1, R5, AUTO-6.
Source audit `review/source-audit/S1.md` §3 (D9, G13, G14, Q6). Graph `cor:1.10*`, `cor:1.11*` in `DEPGRAPH.md`.
Approved bytes: `review/plans/M2-surface-draft.lean.txt` (sha256
e54af23fc42ad794c4876e36db4f0ec385ce9423f87c2a65e9b0734bb1835354), approval `review/approvals/M1-M2.md`.

## Checks (verdict + evidence per target)
- Bytes: statement equals the approved one; only body changed. `tools/check.sh --quick`.
- Statement vs source and rulings: the curve hypotheses (`ContinuousOn ((D (h ω)).pt ∘ η) (Icc a b)`, finite length;
  geodesic as `len = D(η a, η b)`), the closed-form exponents (`ξ(Q − ξ + √(ξ² − 2Qξ + 4))`, `(4 + √15)/6`,
  `(3 + 2√2)/3`), the Cor 1.11 set `{u | s < D(z,u)}` (complement of the closed ball, R7), the frontier of the
  connected component, the R3 hypotheses. Is anything vacuous (e.g. a hypothesis never satisfiable, or a radicand that
  is negative so `Real.sqrt` clamps)? Classify every binder.
- Provider: `two_lt_dGamma` (from `GMXiQBound` + `one_le_dGamma`) is correct and unconditional; the monotonicity of
  `h`; the rectifiable-curve dimension bound; it consumes the sealed `LQGMetricKPZ.thm_1_8_euclid`; no hidden
  hypotheses; base inputs unconditional (rule 13).
- Axioms: `python3 -I tools/leanprobe.py axioms LQGMetricKPZ.Frozen.Anchors.<name> LQGMetricKPZ.<name>` for each.
- Quarantine: only each anchor imports its provider.

Environment: `export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"`. Build only the four
`LQGMetricKPZ.Frozen.Anchors.<name>` modules; probes only in `.lake/probes/AU5/` (delete them); no `lake clean`, no
commit, no subagents. Another worker is writing `LQGMetricKPZ/Internal/Thick/` — ignore it.

## Report
`review/audits/AU-5-cor-1.10-1.11.md`: per target, verdict per check, then overall `ACCEPT` or `REJECT`. Final
message: the four verdicts and any failure.
