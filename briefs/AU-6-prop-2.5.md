# Brief AU-6: fresh seal audit of Prop 2.5

You are a fresh, refute-first auditor. Follow `~/.claude/skills/lean-statement-audit/SKILL.md` exactly.
Read-only: you edit nothing except your report `review/audits/AU-6-prop-2.5.md`.

## Target (SEALED this turn; manifest `frozen-anchor-manifest.json`)
`thm.prop_2_5.v1` — file `LQGMetricKPZ/Frozen/Anchors/prop_2_5.lean`, provider `LQGMetricKPZ.Internal.prop_2_5` in
`LQGMetricKPZ/Internal/Anchors/prop_2_5.lean`, helpers `LQGMetricKPZ/Internal/Sec2/` and
`LQGMetricKPZ/Internal/Reduction/Thick.lean`. Source: paper Prop 2.5 (`source/paper.txt` L848–L1003; TeX L796–L932)
and Lemmas 2.1, 2.2, 2.6, 2.7. Rulings `ERRATA.md`: R1, R2, R5, AUTO-3 (thick points of a version), AUTO-26 (the
re-route this provider uses: read it and check that it keeps the statement). Source audit `review/source-audit/S1.md`
§5.1–5.3, §5.6 and findings P2, P3, P4, P10, P11, P12, T3, T4, F3, G7, G8. Graph `prop:2.5*`, `lem:2.1*`, `lem:2.2*`,
`lem:2.6*`, `lem:2.7*` in `DEPGRAPH.md`. Approved bytes: `review/plans/M2-surface-draft.lean.txt` (sha256
e54af23fc42ad794c4876e36db4f0ec385ce9423f87c2a65e9b0734bb1835354), approval `review/approvals/M1-M2.md`.

## Checks (verdict + evidence each)
- Bytes: statement equals the approved one; only the body changed. `tools/check.sh --quick`.
- Statement vs source and rulings: a.s. for all measurable X simultaneously; α ∈ [−2, 2]; `IsGFFPlusCont` and a
  circle-average version `H` (AUTO-3); the `ENNReal` division form `dimH(X ∩ T^α) / ofReal(ξ(Q − α)) ≤ dimQ(X ∩ T^α)`
  versus the paper's `dim^γ ≥ dim⁰ / (ξ(Q − α))` (check ξ(Q − α) > 0 on the whole α range, so `ofReal` does not clamp
  to 0 and the division is not trivially ⊤-valued or vacuous). Classify every binder.
- Provider: does the reduction in `Reduction/Thick.lean` (`exists_normalized_version`: `H_g := H − circleAverage F`,
  same thick points for every ω, same dimQ a.s.) hold as stated? Is the (2.23) exponent `ξ(Q − m) + ζ` (T4) and the
  limit ζ → 0 correct? Are the Lemma 2.6/2.7 events genuinely a.s. (lattice union bound + Borel–Cantelli,
  superpolynomial rate T3)? Is "D-small ⇒ Euclid-small" proved, not assumed? No hidden hypotheses, no conclusion-shaped
  `Prop` packages; base inputs unconditional (rule 13: `DFGPS.P41.ann_bound_general (DFGPS.prop3_1 LM.lmLem3_1a)`,
  `GM.gm_eq1_15`).
- Axioms: `python3 -I tools/leanprobe.py axioms LQGMetricKPZ.Frozen.Anchors.prop_2_5 LQGMetricKPZ.prop_2_5`.
- Quarantine: only the anchor imports its provider.

Environment: `export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"`. Build only
`LQGMetricKPZ.Frozen.Anchors.prop_2_5`; probes only in `.lake/probes/AU6/` (delete them); no `lake clean`, no commit,
no subagents. Another worker is writing `LQGMetricKPZ/Internal/Thick/` and `Infrastructure/Energy/WeakLimit.lean` —
ignore them.

## Report
`review/audits/AU-6-prop-2.5.md`: verdict per check, then overall `ACCEPT` or `REJECT`. Final message: the verdict
and any failure.
