# Brief AU-4: fresh seal audit of `thm_1_8_quantum` and `thm_1_8_euclid`

You are a fresh, refute-first auditor. Follow `~/.claude/skills/lean-statement-audit/SKILL.md` exactly.
Read-only: you edit nothing except your report `review/audits/AU-4-thm-1.8.md`.

## Targets (both SEALED this turn; manifest `frozen-anchor-manifest.json`)
- `thm.thm_1_8_quantum.v1` — `LQGMetricKPZ/Frozen/Anchors/thm_1_8_quantum.lean`, provider
  `LQGMetricKPZ.Internal.thm_1_8_quantum` (`LQGMetricKPZ/Internal/Anchors/thm_1_8_quantum.lean`).
- `thm.thm_1_8_euclid.v1` — `LQGMetricKPZ/Frozen/Anchors/thm_1_8_euclid.lean`, provider
  `LQGMetricKPZ.Internal.thm_1_8_euclid`.
Source: paper Theorem 1.8, (1.14)–(1.15) (`source/paper.txt` around L405–L470; TeX around L420–L480); proofs §4
(TeX L1011–L1345). Rulings: `ERRATA.md` (R1, R5, AUTO-2, AUTO-12, AUTO-16…25). Source audit with the known paper
errors and their repairs: `review/source-audit/S2.md` §3–§4, §6 (F1/F1′, F3, P6, P10, P11, T5, T6, G6, G7).
Graph: `thm:1.8*`, `lem:4.*` in `DEPGRAPH.md`. Approved bytes: `review/plans/M2-surface-draft.lean.txt` (sha256
e54af23fc42ad794c4876e36db4f0ec385ce9423f87c2a65e9b0734bb1835354), approval `review/approvals/M1-M2.md`.

## Provider chain (project code — refute it; none of it has been audited)
`LQGMetricKPZ/Internal/WorstCase/` (reduction to [0,1]² by lattice translation via axiom IV, class splitting,
Borel–Cantelli over ζ_j = 1/j, the deterministic worst-case sums), `LQGMetricKPZ/Internal/Tiling/` (Lemmas 4.1–4.3,
ℛ_m), `LQGMetricKPZ/Internal/KPZ/DimUniv.lean` (`ae_forall_dimQ_le_dGamma`, for the d_γ branch, from
`Internal/KPZ/` Lemma 3.1 / Thm 1.4 lower half), `LQGMetricKPZ/Internal/Reduction/`.

## Checks (verdict + evidence for each)
- Bytes: statements equal the approved ones; only bodies changed. `tools/check.sh --quick`.
- Statement vs source: thresholds `2 − γ²/2` and `2/(ξQ)`, the closed forms of (1.14)/(1.15), the branch at
  equality, `ℝ≥0∞` ↔ `toReal` conventions (can `dimH X = ⊤` or `dimQ = ⊤` make a branch vacuous or wrong? `X ⊆ ℂ` so
  `dimH X ≤ 2`), a.s. simultaneously for all Borel X. Classify every binder.
- Provider: consumes the intended predecessors; the lattice-translation step really uses axiom IV and the law of
  the translated field (`IsWholePlaneGFF.affineComp`/`addConst`) correctly; the S2 repairs are actually implemented
  (spot-check F1/F1′ class splitting and F3 count); no hidden hypotheses; base inputs unconditional (rule 13).
- Axioms: `python3 -I tools/leanprobe.py axioms LQGMetricKPZ.Frozen.Anchors.<name> LQGMetricKPZ.<name>`.
- Quarantine: only each anchor imports its provider.

Environment: `export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"`. Build only
`lake build LQGMetricKPZ.Frozen.Anchors.thm_1_8_quantum LQGMetricKPZ.Frozen.Anchors.thm_1_8_euclid`; transient probes
only in `.lake/probes/AU4/` (delete them); no `lake clean`, no commit, no subagents. Another worker is writing
`LQGMetricKPZ/Internal/Thick/` — ignore it.

## Report
`review/audits/AU-4-thm-1.8.md`: per target, verdict per check, then overall `ACCEPT` or `REJECT`. Final message:
the two verdicts and any failure.
