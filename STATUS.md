# Status

Milestone: M9 complete (2026-12-09).
**COMPLETE: all 18 theorem anchors and 2 definitions SEALED, PROVED and audited (AU-1..AU-7b); fresh-clone rebuild and full gate pass; tag `verified-full-build`. See RESULTS.md.**
2026-12-09 (tag `depgraph-v1`: 251 nodes, 574 edges, 33 externals, 8 routes, 69 SOURCE_GAP notes, 298 coverage
items of which 79 EXCLUDED; slice reviews A/B/C/E + global review `graph/reviews/global.review.md`, full gate passes).
M4: `thm_1_3`, `hypotheses_satisfiable`, `exists_circleAvgVersion` SEALED and PROVED (fresh audits AU-1, AU-2: ACCEPT;
standard axioms). `remark_1_9` SEALED and PROVED (packet RN: Weyl/normalization reduction; audit AU-3 ACCEPT). `thm_1_8_quantum`, `thm_1_8_euclid` SEALED and PROVED (W1, W2, K1; audit AU-4 ACCEPT). Internal: GHM 3.13 (G1), GHM 3.15 + Lemma 2.3 (G2), Lemma 3.1 + Thm 1.4 lower half + dim^γ ℂ ≤ d_γ (K1). Cor 1.10 (3 anchors) and Cor 1.11 SEALED and PROVED (C1; audit AU-5 ACCEPT). T1, T1b, T2 landed; `prop_2_5` SEALED and PROVED (K2; AUTO-26; audit AU-6 ACCEPT). T3a landed (GHM 4.1 lower bound with positive probability). Running: T3b (0–1 law, reductions: a.s. lower bound for Borel sets). K3 landed (Lemma 2.4, Thm 1.5 upper bound `Internal.thm_1_5_upper`, F1/F2 repaired). A1, T3b landed. Thm 1.4, 1.5, Cor 1.6 (det + indep) and Cor 1.7 SEALED (providers apply `Internal.Final.*_of_lower` to `Internal.thick_lower_ae_gffPlusCont`); audits AU-7a, AU-7b ACCEPT. All 18 theorem anchors and 2 definitions SEALED and PROVED.

- Toolchain v4.34.0-rc2 installed; Lake dependency `lean-formalizations` @ d9e0f7d resolved; Mathlib
  oleans from cache. Base closure (`LQGMetric.Assembly.MainFinal`) BUILT 2026-12-08 (7,549 jobs,
  9.1 GB); probe: `theorem12_proved` standard axioms, `GM.gm_eq1_15` (strong ⇒ weak, c_r = r^{ξQ}).
- S-A done (`review/M0-survey-base-api.md`): DFGPS Props 3.1/3.9/3.10, Lemmas 3.19/3.21 and
  `DFGPSScaling` unconditional; strong ⇒ weak `GM.gm_eq1_15` (c_r = r^{ξQ}). Gaps: W1 (only a
  per-point continuous version `exists_continuous_version_circleAvg`), DFGPS Thm 1.7 (bi-Hölder) not
  at theorem level, GHM Lemmas 3.13/3.15, `2 < dGamma`, Hausdorff/Frostman, GHM §4.
- S-B done (`review/M0-survey-mathlib-hausdorff.md`): `dimH` API and mass distribution principle in
  Mathlib; Frostman missing everywhere. Orchestrator design for the Borel case:
  `review/plans/frostman-borel-design.md` (elementary increasing-sets proof for dyadic net content,
  capacitability via the sibling's Suslin scheme). Packets FR-N, FR-H, FR-S queued.
- FR-C DONE: `frostman_compact`, `frostman_compact_of_lt_dimH`, `le_dimH_of_frostman`
  (`LQGMetricKPZ/Infrastructure/Frostman/`, 1,010 lines, standard axioms, gate passed). FR-N DONE: `netContent`, `netContent_iUnion_of_monotone` (increasing sets lemma; 600 lines).
  FR-H DONE (Hausdorff content, 0d3159f). FR-S DONE (`frostman_analytic`, `frostman_borel`,
  `frostman_borel_of_lt_dimH`; c0f14f8). **Borel Frostman complete.**
- HO DONE (e1a3ea1): `holder_upper_ae`, `holder_lower_ae`, `holder_dim_bounds_ae` (normalized WPGFF; DFGPS
  Thm 1.7 positive halves via base Prop 3.18 + `Base.*` unconditional wrappers in `Internal/BaseInputs.lean`).
- M2 surface draft: `review/plans/M2-surface-draft.lean.txt` (2 defs + 17 theorems; elaborates). Review A running.
- M1 source audit S1 done (`review/source-audit/S1.md`, AUTO-3..7); S2 done (`review/source-audit/S2.md`,
  AUTO-8..13); S3 (GHM15 §3.4/§4, HMP10) running.

DRAFT_ANCHORS: 0
UNREGISTERED_SORRIES: 0
DRAFT_IMPORT_VIOLATIONS: 0
SEALED_THIS_TURN: 7 (LQGMetricKPZ.thm_1_5_det, thm_1_5_indep, thm_1_4_det, thm_1_4_indep, cor_1_6_det, cor_1_6_indep, cor_1_7)
