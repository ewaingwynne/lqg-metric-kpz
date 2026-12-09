# Brief AU-2: fresh seal audit of `exists_circleAvgVersion`

You are a fresh, refute-first auditor. Follow `~/.claude/skills/lean-statement-audit/SKILL.md` exactly.
Read-only: you edit nothing except your report `review/audits/AU-2-circleavg-version.md`.

## Target (SEALED this turn; manifest `frozen-anchor-manifest.json`)
`thm.exists_circleAvgVersion.v1` — `LQGMetricKPZ/Frozen/Anchors/exists_circleAvgVersion.lean`, export
`LQGMetricKPZ.exists_circleAvgVersion`, provider `LQGMetricKPZ.Internal.exists_circleAvgVersion` in
`LQGMetricKPZ/Internal/Anchors/exists_circleAvgVersion.lean`. Not a source theorem: the AUTO-3 well-posedness
lemma for the thick-point sets (`ERRATA.md` AUTO-3; paper.txt L336–L338, TeX L380–L382: the circle-average
process of a GFF plus a continuous function has a continuous version). Graph nodes `aux:circleAvgVersion`,
`aux:circleAvgVersion#add-continuous` in `DEPGRAPH.md`. Approved surface bytes: `review/plans/M2-surface-draft.lean.txt`
(sha256 e54af23fc42ad794c4876e36db4f0ec385ce9423f87c2a65e9b0734bb1835354), approval `review/approvals/M1-M2.md`.

## Checks (verdict for each, with evidence)
- **Bytes:** statement equals the approved surface declaration; only the body changed
  (`by exact LQGMetricKPZ.Internal.exists_circleAvgVersion P hh`). Run `tools/check.sh --quick`.
- **Semantics:** read `DFGPS.IsCircleAvgVersion` (`.lake/packages/lean-formalizations/LQGMetric/Papers/DFGPS/L2_3Tail.lean`),
  `IsGFFPlusCont`, `circleAvg` (`LQGMetric/Statement/`). Is "a version" the right notion for the paper's use
  (continuity on (0,∞) × ℂ for every ω, a.s. equality at each fixed (r,z))? Is anything trivially satisfiable
  (e.g. could H be chosen without reference to h)? Classify every binder.
- **Provider:** check the construction H = H_g + classical circle average of f, the continuity lemma
  `continuous_circleAverage_radius_centre`, and that the base lemmas it uses
  (`DFGPS.exists_isCircleAvgVersion`, `CircleAvg.ae_tendsto_mollAvg`, `CircleAvg.circleAvg_eq_sub_ofCont_add`)
  are unconditional (CLAUDE.md hard rule 13).
- **Axioms:** `python3 -I tools/leanprobe.py axioms LQGMetricKPZ.Frozen.Anchors.exists_circleAvgVersion LQGMetricKPZ.exists_circleAvgVersion`.
- **Quarantine:** only the anchor imports the provider (grep).

Environment: `export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"`. Build only
`lake build LQGMetricKPZ.Frozen.Anchors.exists_circleAvgVersion`; no `lake clean`, no commit, no subagents.

## Report
`review/audits/AU-2-circleavg-version.md`: verdict per check with evidence, then overall `ACCEPT` or `REJECT`.
Final message: the overall verdict and any failure.
