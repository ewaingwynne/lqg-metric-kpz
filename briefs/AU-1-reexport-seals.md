# Brief AU-1: fresh seal audit of `thm_1_3` and `hypotheses_satisfiable`

You are a fresh, refute-first auditor. Follow `~/.claude/skills/lean-statement-audit/SKILL.md` exactly.
Read-only: you edit nothing except your report `review/audits/AU-1-reexport-seals.md`.

## Targets (both SEALED this turn; manifest `frozen-anchor-manifest.json`)
1. `thm.thm_1_3.v1` — `LQGMetricKPZ/Frozen/Anchors/thm_1_3.lean`, export `LQGMetricKPZ.thm_1_3`, provider
   `LQGMetricKPZ.Internal.thm_1_3` in `LQGMetricKPZ/Internal/Anchors/thm_1_3.lean`.
   Source: paper Theorem 1.3 (`source/paper.txt` L284–L285, TeX L346–L349). Rulings: `ERRATA.md` R1 (whole
   plane), R5 (surface approved), **R6 (re-export of the base theorem with recorded deviation: no rotation
   clause, locality as in the base `IsStrongLQGMetric`)**.
2. `thm.hypotheses_satisfiable.v1` — `LQGMetricKPZ/Frozen/Anchors/hypotheses_satisfiable.lean`, provider
   `LQGMetricKPZ.Internal.hypotheses_satisfiable`. Not a source result: non-vacuity of the anchors' hypotheses.

The approved surface bytes are `review/plans/M2-surface-draft.lean.txt` (sha256
e54af23fc42ad794c4876e36db4f0ec385ce9423f87c2a65e9b0734bb1835354); the approval is
`review/approvals/M1-M2.md`. Graph nodes: `thm:1.3`, `thm:1.3#reexport` and `aux:hypotheses-satisfiable`
(or similar) in `DEPGRAPH.md`.

## Checks (report a verdict for each)
- **Bytes:** the frozen file's statement equals the approved surface declaration; only the proof body changed
  (`by exact LQGMetricKPZ.Internal.<name> γ hγ0 hγ2`). Run `python3 -I tools/check_frozen_anchors.py` (or
  `tools/check.sh --quick`).
- **Statement vs source and rulings:** binders, quantifier order (note: C is chosen before Ω, P, h — uniqueness
  up to a *deterministic* constant), carriers, and every meaning-carrying definition (`IsStrongLQGMetric`,
  `IsGFFPlusCont`, `ContMetric`, `DistC`, `DFGPS.IsCircleAvgVersion`), read in the base dependency
  `.lake/packages/lean-formalizations/LQGMetric/Statement/` and the DFGPS module. Classify every binder.
- **Provider:** it consumes the intended base results (`theorem12_proved`, `main_result`,
  `GM.isGFFPlusCont_of_isWholePlaneGFF`, `DFGPS.exists_isCircleAvgVersion`). Check those base theorems are
  unconditional, i.e. have no open `Prop` hypotheses (CLAUDE.md hard rule 13) — trace what `theorem12_proved`
  and `main_result` themselves rest on as far as their statements show.
- **Non-vacuity strength:** `hypotheses_satisfiable` must witness the *real* objects (a genuine strong
  γ-LQG metric and a genuine GFF plus continuous function), not something trivially satisfiable. Check
  that `IsGFFPlusCont` and `IsStrongLQGMetric` are not vacuous predicates.
- **Axioms:** `python3 -I tools/leanprobe.py axioms LQGMetricKPZ.Frozen.Anchors.<name> LQGMetricKPZ.<name>` for
  both; expect only propext, Classical.choice, Quot.sound.
- **Quarantine:** no other module imports these providers except their anchors (grep).

Environment: `export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"`. Do not run `lake clean`, do not build
anything beyond `lake build LQGMetricKPZ.Frozen.Anchors.<name>`, do not commit, do not spawn subagents.

## Report
`review/audits/AU-1-reexport-seals.md`: per target, a verdict `PASS` / `FAIL` per check with evidence
(commands and output), then an overall `ACCEPT` or `REJECT` per target. Your final message: the two overall
verdicts and any failure.
