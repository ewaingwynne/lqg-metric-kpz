# M2 statement-surface review (fresh, refute-first; read-only)

You are an independent reviewer of the **exact Lean statements** that will be frozen as the author-approved
anchors of the project `~/lqg-metric-kpz` (formalization of Gwynne–Pfeffer, *KPZ formulas for the LQG
metric*, arXiv:1905.11790). Follow the skill `~/.claude/skills/lean-statement-audit/SKILL.md` (pre-freeze
mode: there are no proofs; every body is `by sorry`). Do **not** edit any file except your report.

## Inputs

- Draft surface (exact commands): `review/plans/M2-surface-draft.lean.txt` (a copy of the transient probe;
  it elaborates against the pinned base). 17 theorems + 2 definitions (`dimQ`, `thickPts`).
- Source (authoritative): `source/arxiv-src/metric-kpz-final.tex` — Def 1.1/1.2 L285–344, Thm 1.3 L346,
  Hausdorff dimension L360–368, Thm 1.4 L369–378, thick points (1.7) L384–387, Thm 1.5 L393–400,
  Cor 1.6 L404–410, Cor 1.7 L416–418, Thm 1.8 L427–447, Remark 1.9 L487–495, Cor 1.10 L500–508 and
  the √(8/3) value L512–513, Cor 1.11 L515–527, Prop 2.5 L796–803. PDF numbering is used (`source/kpz.pdf`).
- Author rulings and AUTO decisions: `ERRATA.md` (R1 whole plane; R2 deterministic X + product-space random X;
  R3 conditional √(8/3) versions; AUTO-3 thick points via continuous versions; AUTO-4 Remark 1.9 anchor;
  AUTO-5 ℝ≥0∞ thresholds; AUTO-6 Cor 1.10 rectifiable paths + geodesic companion). Plan: `PLAN.md` §5.
- Pending author items: `review/approvals/M1-M2-pending.md`.
- Base definitions (read-only dependency `.lake/packages/lean-formalizations`):
  `LQGMetric/Statement/Metric.lean` (`ContMetric`, `.Space`, `.pt`, `.len`, metric-space instance),
  `LQGMetric/Statement/GFF.lean` (`IsWholePlaneGFF`, `IsNormalizedWPGFF`, `IsGFFPlusCont`, `circleAvg`),
  `LQGMetric/Statement/LQGMetric.lean` (`IsStrongLQGMetric`), `LQGMetric/Basic.lean` (`Q`, `xiGamma`,
  `dGamma`), `LQGMetric/Statement/Thm12.lean` (`theorem12Shape`), `LQGMetric/Papers/DFGPS/L2_3Tail.lean`
  (`DFGPS.IsCircleAvgVersion`). `MetricGeometry.curveLength` (grep for it).

## What to check, per declaration (refute first)

1. Every binder: classify as source premise / standing assumption / typing / author ruling; reject any
   extra premise, any missing source premise, any hidden proof step as a hypothesis.
2. Quantifier order (a.s. outside vs inside "for every X", "for each α a.s.", "fix z, s; a.s.").
3. Carriers and conventions: `dimH` in ℝ≥0∞ and `toReal` uses (is `toReal` justified, i.e. is the value
   finite, or is the finiteness part of the conclusion?); `ENNReal.ofReal` of possibly negative/undefined
   real expressions (are the arguments positive and the `Real.sqrt` arguments nonnegative on the stated
   ranges?); `ENNReal` division in Remark 1.9 / Prop 2.5; the thick-point definition vs (1.7) (limit as
   ε → 0⁺, circle average of the actual field, version quantification).
4. Definitions `dimQ`, `thickPts`: do they mean the source objects on their whole carrier?
5. Numerical constants: verify (4+√15)/6 and (3+2√2)/3 and the formula shapes of (1.11)–(1.13), (1.15).
   Use `python3 -I` with sympy/numpy if helpful (scratch files under `.lake/probes/review/`, delete after).
6. Faithfulness of the R2 product form, the R3 conditional forms, the Cor 1.11 ball/complement reading,
   the Cor 1.10 path notion (continuity, `len` finite), the geodesic companion.
7. Non-vacuity statement: is it the right satisfiability claim for all anchors' hypotheses?

## Output

Write `review/M2-surface-review-<A|B>.md` (your letter is given in the launch prompt): for each declaration a
verdict ACCEPT / ACCEPT-WITH-NOTE / REJECT with the exact reason and, for REJECT, the exact fix. Then a list
of global issues. Be concrete (line numbers in the draft and in the TeX). Final line:
`VERDICT: <n_accept> ACCEPT, <n_note> NOTE, <n_reject> REJECT`.

Hard rules: read-only except your report; no commits; no subagents; probes only in `.lake/probes/review/`,
deleted by explicit name.
