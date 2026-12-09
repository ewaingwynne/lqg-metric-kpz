# Proof dependency database: KPZ formulas for the Liouville quantum gravity metric

GRAPH_VERSION: 4
ROOTS: thm:1.3, thm:1.4.det, thm:1.4.indep, thm:1.5.det, thm:1.5.indep, cor:1.6.det, cor:1.6.indep, cor:1.7, thm:1.8.quantum, thm:1.8.euclid, rem:1.9, cor:1.10.rectifiable, cor:1.10.geodesic, cor:1.10.sqrt83, cor:1.11, prop:2.5, aux:circleAvgVersion, aux:nonvacuity
CORPUS: source/paper.txt sha256:9556b4f5e01cffcc6ad52a012888585985cfc1a0afdee08cf50d7fae928002c3; formulas source/arxiv-src/metric-kpz-final.tex sha256:7003b6cceddd8f0e0d9de037ffd24ccbd8f67a46f10d138b63fad3586cb5783e; secondary GHM15, HMP10, DFG+19 TeX in source/secondary (hashes in source/SHA256SUMS); repair records for SOURCE_GAP and adopted re-route steps review/source-audit/S1.md, S2.md, S3.md (hashes in graph/EXTRACTION_SPEC.md §2)
CONVENTIONS: see graph/EXTRACTION_SPEC.md §3 (rulings R1-R7, AUTO-1-AUTO-19, source findings S1-S3)
STANDING_ASSUMPTIONS: asm:setting
EXTERNAL_POLICY: cited results and named standard theorems explicitly invoked by a proof are KIND external leaves (graph/EXTRACTION_SPEC.md §5); DFG+19 results formalized in the base are ext:dfg19-* leaves; GHM15/HMP10 inputs and DFG+19 Thm 1.7 (Hölder half) are ordinary nodes; adopted re-routes are KIND route alternatives beside the source's route
FROZEN_ANCHORS: thm:1.3, thm:1.4.det, thm:1.4.indep, thm:1.5.det, thm:1.5.indep, cor:1.6.det, cor:1.6.indep, cor:1.7, thm:1.8.quantum, thm:1.8.euclid, rem:1.9, cor:1.10.rectifiable, cor:1.10.geodesic, cor:1.10.sqrt83, cor:1.11, prop:2.5, aux:circleAvgVersion, aux:nonvacuity, def:dimQ, def:thickPts
FROZEN_MANIFEST: frozen-anchor-manifest.json | sha256:12b9fb6bfdcd45eb70874487853f304f7c6aeeff09d52f9bc2bc26161e1d1b0c
WRITER: orchestrator/opus-5.5/session-ffa92d9a
GLOBAL_REVIEWER: reviewer-global/sonnet
GLOBAL_REVIEW_REF: graph/reviews/global.review.md

The dependency direction is `NODE -> prerequisite`. `DEPS` is conjunctive.
`ROUTES` lists alternative `KIND: route` nodes; one route is sufficient.
Lean fields are initialized planning metadata and are not evaluated here.

## Nodes

