# Proof-source coverage manifest — KPZ formulas for the Liouville quantum gravity metric

CORPUS: source/paper.txt sha256:9556b4f5e01cffcc6ad52a012888585985cfc1a0afdee08cf50d7fae928002c3; formulas source/arxiv-src/metric-kpz-final.tex sha256:7003b6cceddd8f0e0d9de037ffd24ccbd8f67a46f10d138b63fad3586cb5783e; secondary GHM15, HMP10, DFG+19 TeX in source/secondary (hashes in source/SHA256SUMS); repair records for SOURCE_GAP and adopted re-route steps review/source-audit/S1.md, S2.md, S3.md (hashes in graph/EXTRACTION_SPEC.md §2)

Every theorem-like source unit, definition, reused display, citation, and candidate substantive proof paragraph receives exactly one disposition.

## Inventory

ITEM: inv:heading:L200
KIND: heading
SOURCE: source/paper.txt#heading-L200@L200-L200
DISPOSITION: EXCLUDED
REASON: section heading, no mathematical content
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L201:GM19c
KIND: citation
SOURCE: source/paper.txt#cite-L201-GM19c@L201-L201
DISPOSITION: EXCLUDED
REASON: citation used only for attribution; no proof in the corpus uses its content (the axiom list and construction are replaced by asm:setting and ext:gm19c-thm1.2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L206:GM19b
KIND: citation
SOURCE: source/paper.txt#cite-L206-GM19b@L206-L206
DISPOSITION: EXCLUDED
REASON: citation used only for attribution; no proof in the corpus uses its content (general-domain axioms; R1 fixes U=C)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L206:GM19c
KIND: citation
SOURCE: source/paper.txt#cite-L206-GM19c@L206-L206
DISPOSITION: EXCLUDED
REASON: citation used only for attribution; no proof in the corpus uses its content (whole-plane axiom list; content modelled in asm:setting)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:definition:1.1
KIND: definition
SOURCE: source/paper.txt#definition-1.1@L210-L210
DISPOSITION: NODE def:1.1
REASON: Definition 1.1 (length, length space, internal metric, continuous metric) is the single definition node def:1.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.4
KIND: display
SOURCE: source/paper.txt#eq-1.4@L227-L227
DISPOSITION: NODE def:1.1
REASON: display (1.4) internal metric is a bullet of Definition 1.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.5
KIND: display
SOURCE: source/paper.txt#eq-1.5@L239-L239
DISPOSITION: NODE eq:1.5, par:gamma-facts
REASON: display (1.5) defines Q,xi; the derived parameter facts used tacitly are par:gamma-facts
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L242:DG18
KIND: citation
SOURCE: source/paper.txt#cite-L242-DG18@L242-L242
DISPOSITION: NODE ext:dg18-dgamma, ext:dzz18-dgamma
REASON: d_gamma>2 is imported from [DG18, DZZ18, GHS17]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L246:DDDF19
KIND: citation
SOURCE: source/paper.txt#cite-L246-DDDF19@L246-L246
DISPOSITION: EXCLUDED
REASON: citation used only for attribution; no proof in the corpus uses its content (explicit construction is not needed: only the axiomatic definition is used, paper.txt L201-L203)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L246:DG16
KIND: citation
SOURCE: source/paper.txt#cite-L246-DG16@L246-L246
DISPOSITION: EXCLUDED
REASON: historical remark that the metric is built from e^{xi h} (footnote reference); no proof uses it
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:definition:1.2
KIND: definition
SOURCE: source/paper.txt#definition-1.2@L248-L248
DISPOSITION: NODE asm:setting
REASON: Definition 1.2 (the gamma-LQG metric axioms I-IV) is the standing setting asm:setting (R1, R6)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.6
KIND: display
SOURCE: source/paper.txt#eq-1.6@L271-L271
DISPOSITION: NODE asm:setting
REASON: Weyl scaling display is part of Axiom III, hence of asm:setting
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.7
KIND: display
SOURCE: source/paper.txt#eq-1.7@L280-L280
DISPOSITION: NODE asm:setting
REASON: conformal coordinate change display is part of Axiom IV, hence of asm:setting
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L282:DDDF19
KIND: citation
SOURCE: source/paper.txt#cite-L282-DDDF19@L282-L282
DISPOSITION: EXCLUDED
REASON: citation used only for attribution; no proof in the corpus uses its content (list of works behind Theorem 1.3; the usable content is ext:gm19c-thm1.2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:theorem:1.3
KIND: theorem
SOURCE: source/paper.txt#theorem-1.3@L284-L284
DISPOSITION: NODE thm:1.3, thm:1.3#reexport, ext:gm19c-thm1.2
REASON: Theorem 1.3 statement root, R6 bridge step and the cited external theorem
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L286:GM19c
KIND: citation
SOURCE: source/paper.txt#cite-L286-GM19c@L286-L286
DISPOSITION: NODE ext:gm19c-thm1.2
REASON: [GM19c, Theorem 1.2] is the external leaf of Theorem 1.3
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L290:GM19c
KIND: citation
SOURCE: source/paper.txt#cite-L290-GM19c@L290-L290
DISPOSITION: EXCLUDED
REASON: [GM19c, Remark 1.5] transfers D_h to general domains U; outside R1 (U=C) and used by no root
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L293:GM19b
KIND: citation
SOURCE: source/paper.txt#cite-L293-GM19b@L293-L293
DISPOSITION: EXCLUDED
REASON: [GM19b, Theorem 1.1] (Axiom IV for general conformal maps) is outside R1 (U=C); no proof uses it
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:heading:L302
KIND: heading
SOURCE: source/paper.txt#heading-L302@L302-L302
DISPOSITION: EXCLUDED
REASON: section heading, no mathematical content
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.8
KIND: display
SOURCE: source/paper.txt#eq-1.8@L307-L307
DISPOSITION: NODE eq:1.8, aux:ballcontent
REASON: display (1.8) is the Hausdorff content definition; bridge to dimH is aux:ballcontent (AUTO-2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:theorem:1.4
KIND: theorem
SOURCE: source/paper.txt#theorem-1.4@L322-L322
DISPOSITION: NODE thm:1.4.det, thm:1.4.indep, thm:1.4#indep-reduce, aux:dimQ-finite
REASON: statement split into deterministic and random (R2) anchors; the proof (Section 3) is thm:1.4#proof (slice C)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.9
KIND: display
SOURCE: source/paper.txt#eq-1.9@L325-L325
DISPOSITION: NODE thm:1.4.det, thm:1.4.indep
REASON: display (1.9) is the conclusion of Theorem 1.4
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L332:MS15
KIND: citation
SOURCE: source/paper.txt#cite-L332-MS15@L332-L332
DISPOSITION: EXCLUDED
REASON: comparison with the KPZ formula (1.2) and [MS16a] (exposition)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L334:MS16a
KIND: citation
SOURCE: source/paper.txt#cite-L334-MS16a@L334-L334
DISPOSITION: EXCLUDED
REASON: comparison with the KPZ formula (1.2) and [MS16a] (exposition)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L337:DS11
KIND: citation
SOURCE: source/paper.txt#cite-L337-DS11@L337-L337
DISPOSITION: EXCLUDED
REASON: reference for basic properties of circle averages; the used properties enter through ext:ds11-circleavg-indep (slice B) and ext:base-circleavg-version
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L340:HMP10
KIND: citation
SOURCE: source/paper.txt#cite-L340-HMP10@L340-L340
DISPOSITION: EXCLUDED
REASON: attribution of the definition of thick points; the definition itself is def:thickPts; HMP10 lemmas used in the proofs are slice E
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.10
KIND: display
SOURCE: source/paper.txt#eq-1.10@L342-L342
DISPOSITION: NODE def:thickPts, aux:circleAvgVersion, aux:circleAvgVersion#add-continuous, aux:version-unique
REASON: display (1.10) is the thick-point definition; AUTO-3 version, existence and uniqueness of versions
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L345:GHM15
KIND: citation
SOURCE: source/paper.txt#cite-L345-GHM15@L345-L345
DISPOSITION: NODE ghm15:thm4.1.lower
REASON: [GHM15, Theorem 4.1] is the Euclidean thick-point dimension (1.11), owned by slice E (lower bound only, AUTO-17)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.11
KIND: display
SOURCE: source/paper.txt#eq-1.11@L350-L350
DISPOSITION: NODE ghm15:thm4.1.lower
REASON: display (1.11) is the Euclidean thick-point dimension; node owned by slice E
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:theorem:1.5
KIND: theorem
SOURCE: source/paper.txt#theorem-1.5@L355-L355
DISPOSITION: NODE thm:1.5.det, thm:1.5.indep, thm:1.5#indep-reduce
REASON: statement split into deterministic and random (R2) anchors; proof is thm:1.5#proof (slice B)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.12
KIND: display
SOURCE: source/paper.txt#eq-1.12@L361-L361
DISPOSITION: NODE thm:1.5.det, thm:1.5.indep
REASON: display (1.12) is the conclusion of Theorem 1.5
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:corollary:1.6
KIND: corollary
SOURCE: source/paper.txt#corollary-1.6@L367-L367
DISPOSITION: NODE cor:1.6.det, cor:1.6.indep, cor:1.6#alpha-star, cor:1.6#select-root, cor:1.6#indep-reduce
REASON: Corollary 1.6 anchors and derivation steps
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.13
KIND: display
SOURCE: source/paper.txt#eq-1.13@L370-L370
DISPOSITION: NODE cor:1.6.det, cor:1.6.indep
REASON: display (1.13) is the conclusion of Corollary 1.6
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:corollary:1.7
KIND: corollary
SOURCE: source/paper.txt#corollary-1.7@L375-L375
DISPOSITION: NODE cor:1.7, cor:1.7#apply-1.6, cor:1.7#value-d
REASON: Corollary 1.7 anchor and derivation steps
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L379:GHM15
KIND: citation
SOURCE: source/paper.txt#cite-L379-GHM15@L379-L379
DISPOSITION: EXCLUDED
REASON: footnote 4: [GHM15, Thm 4.1] is for a zero-boundary GFF and the whole-plane case follows by local absolute continuity; AUTO-17 proves the whole-plane statement directly in ghm15:thm4.1.lower, so the footnote is not a dependency
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:figure:1
KIND: display
SOURCE: source/paper.txt#figure-1@L387-L387
DISPOSITION: EXCLUDED
REASON: Figure 1 and caption (exposition)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L397:Kah85
KIND: citation
SOURCE: source/paper.txt#cite-L397-Kah85@L397-L397
DISPOSITION: EXCLUDED
REASON: remark on full-dimension thick points (exposition)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L398:DS11
KIND: citation
SOURCE: source/paper.txt#cite-L398-DS11@L398-L398
DISPOSITION: EXCLUDED
REASON: remark on full-dimension thick points (exposition)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L402:MS16d
KIND: citation
SOURCE: source/paper.txt#cite-L402-MS16d@L402-L402
DISPOSITION: EXCLUDED
REASON: motivation for Theorem 1.8 (exposition)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:theorem:1.8
KIND: theorem
SOURCE: source/paper.txt#theorem-1.8@L405-L405
DISPOSITION: NODE thm:1.8.quantum, thm:1.8.euclid
REASON: statement split into (1.14) and (1.15) anchors (AUTO-14); proofs are thm:1.8.quantum#proof and thm:1.8.euclid#proof (slice C)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.14
KIND: display
SOURCE: source/paper.txt#eq-1.14@L418-L418
DISPOSITION: NODE thm:1.8.quantum
REASON: display (1.14)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.15
KIND: display
SOURCE: source/paper.txt#eq-1.15@L439-L439
DISPOSITION: NODE thm:1.8.euclid, eq:1.15#h-monotone
REASON: display (1.15); the monotonicity of its bound function is used by Cor 1.10 and 1.11
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L449:HMP10
KIND: citation
SOURCE: source/paper.txt#cite-L449-HMP10@L449-L449
DISPOSITION: EXCLUDED
REASON: optimality discussion and comparison with [Aru15] (exposition; no proof uses it)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L463:Aru15
KIND: citation
SOURCE: source/paper.txt#cite-L463-Aru15@L463-L463
DISPOSITION: EXCLUDED
REASON: optimality discussion and comparison with [Aru15] (exposition; no proof uses it)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L465:MS16c
KIND: citation
SOURCE: source/paper.txt#cite-L465-MS16c@L465-L465
DISPOSITION: EXCLUDED
REASON: optimality discussion and comparison with [Aru15] (exposition; no proof uses it)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L467:Aru15
KIND: citation
SOURCE: source/paper.txt#cite-L467-Aru15@L467-L467
DISPOSITION: EXCLUDED
REASON: optimality discussion and comparison with [Aru15] (exposition; no proof uses it)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L468:Aru15
KIND: citation
SOURCE: source/paper.txt#cite-L468-Aru15@L468-L468
DISPOSITION: EXCLUDED
REASON: optimality discussion and comparison with [Aru15] (exposition; no proof uses it)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:remark:1.9
KIND: claim
SOURCE: source/paper.txt#remark-1.9@L471-L471
DISPOSITION: NODE rem:1.9, rem:1.9#exponents-countable, rem:1.9#upper, rem:1.9#lower, dfg19:thm1.7.holder
REASON: Remark 1.9: anchor (1.16), derivation steps and the cited Hoelder theorem (slice E)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.16
KIND: display
SOURCE: source/paper.txt#eq-1.16@L478-L478
DISPOSITION: NODE rem:1.9
REASON: display (1.16) is the conclusion of Remark 1.9
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L487:MQ18
KIND: citation
SOURCE: source/paper.txt#cite-L487-MQ18@L487-L487
DISPOSITION: EXCLUDED
REASON: motivation for Corollary 1.10 (exposition)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:corollary:1.10
KIND: corollary
SOURCE: source/paper.txt#corollary-1.10@L490-L490
DISPOSITION: NODE cor:1.10.rectifiable, cor:1.10.geodesic, cor:1.10#geodesic-rectifiable
REASON: Corollary 1.10 split into rectifiable and geodesic anchors (AUTO-6)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.17
KIND: display
SOURCE: source/paper.txt#eq-1.17@L492-L492
DISPOSITION: NODE cor:1.10.rectifiable, cor:1.10.geodesic
REASON: display (1.17) is the bound in Corollary 1.10
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:proof:L497
KIND: proof-region
SOURCE: source/paper.txt#proof-L497@L497-L497
DISPOSITION: NODE cor:1.10#rect-dim, cor:1.10#image-borel, cor:1.10#apply-1.15, eq:1.15#h-monotone
REASON: one-line proof expanded: rectifiable curve dimension <=1, Borel image, application of (1.15), monotonicity
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L501:GP19
KIND: citation
SOURCE: source/paper.txt#cite-L501-GP19@L501-L501
DISPOSITION: EXCLUDED
REASON: comparison of the bound (1.17) with [GP19, Corollary 2.7] (exposition; no proof uses it)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L503:GP19
KIND: citation
SOURCE: source/paper.txt#cite-L503-GP19@L503-L503
DISPOSITION: EXCLUDED
REASON: comparison with [GP19] and plug-in remark (exposition; the sqrt(8/3) value is root cor_1_10_sqrt83_of_dGamma)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L511:DG18
KIND: citation
SOURCE: source/paper.txt#cite-L511-DG18@L511-L511
DISPOSITION: EXCLUDED
REASON: comparison with [GP19] and plug-in remark (exposition; the sqrt(8/3) value is root cor_1_10_sqrt83_of_dGamma)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L520:MS15
KIND: citation
SOURCE: source/paper.txt#cite-L520-MS15@L520-L520
DISPOSITION: EXCLUDED
REASON: Brownian-disk identification of complementary components; by R3 its consequence is a hypothesis of cor:1.11, not a node
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L520:Bet15
KIND: citation
SOURCE: source/paper.txt#cite-L520-Bet15@L520-L520
DISPOSITION: EXCLUDED
REASON: [Bet15, Theorem 3] (quantum dimension of disk boundary at most 2); by R3 its consequence is a hypothesis of cor:1.11, not a node
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:corollary:1.11
KIND: corollary
SOURCE: source/paper.txt#corollary-1.11@L523-L523
DISPOSITION: NODE cor:1.11, cor:1.11#boundary-borel, cor:1.11#apply-1.15, cor:1.11#arith, par:sqrt83-values
REASON: Corollary 1.11 anchor and derivation steps (R3, R7)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:remark:1.12
KIND: claim
SOURCE: source/paper.txt#remark-1.12@L529-L529
DISPOSITION: EXCLUDED
REASON: Remark 1.12 [Gwy19] and the QLE discussion (excluded in PLAN.md section 2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L529:Gwy19
KIND: citation
SOURCE: source/paper.txt#cite-L529-Gwy19@L529-L529
DISPOSITION: EXCLUDED
REASON: Remark 1.12 [Gwy19] and the QLE discussion (excluded in PLAN.md section 2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L532:Gwy19
KIND: citation
SOURCE: source/paper.txt#cite-L532-Gwy19@L532-L532
DISPOSITION: EXCLUDED
REASON: Remark 1.12 [Gwy19] and the QLE discussion (excluded in PLAN.md section 2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L539:MS16d
KIND: citation
SOURCE: source/paper.txt#cite-L539-MS16d@L539-L539
DISPOSITION: EXCLUDED
REASON: Remark 1.12 [Gwy19] and the QLE discussion (excluded in PLAN.md section 2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:heading:L545
KIND: heading
SOURCE: source/paper.txt#heading-L545@L545-L545
DISPOSITION: EXCLUDED
REASON: section 1.4 outline and notation (notation is tracked in CONVENTIONS)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L548:GHM15
KIND: citation
SOURCE: source/paper.txt#cite-L548-GHM15@L548-L548
DISPOSITION: EXCLUDED
REASON: section 1.4 outline and notation (notation is tracked in CONVENTIONS)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L558:Bet15
KIND: citation
SOURCE: source/paper.txt#cite-L558-Bet15@L558-L558
DISPOSITION: EXCLUDED
REASON: footnote 5 (L557-L561): [Bet15, Theorem 3] gives quantum dimension 2 w.r.t. the internal metric, hence at most 2 w.r.t. D_h; by R3 its consequence is a hypothesis of cor:1.11 (dim^gamma of the boundary <= 2), not a node
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L303:dimension-defs
KIND: definition
SOURCE: source/paper.txt#L303@L303-L314
DISPOSITION: NODE def:dimQ, eq:1.8, aux:ballcontent
REASON: definitions of Euclidean and quantum dimension (unlabeled paragraph after (1.8)); carrier change to dimH is aux:ballcontent
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L317:random-independent-X
KIND: claim
SOURCE: source/paper.txt#L317@L317-L321
DISPOSITION: NODE thm:1.4#indep-reduce, thm:1.5#indep-reduce, cor:1.6#indep-reduce
REASON: 'random Borel set independent from h is equivalent to deterministic': R2 product-space reduction
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L329:kpz-matching
KIND: claim
SOURCE: source/paper.txt#L329@L329-L335
DISPOSITION: EXCLUDED
REASON: observation matching (1.9) with (1.2) and the sqrt(8/3) comparison (exposition; pre-marked L329-L335)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L336:circleavg-notation
KIND: definition
SOURCE: source/paper.txt#L336@L336-L338
DISPOSITION: NODE aux:circleAvgVersion, aux:circleAvgVersion#add-continuous, aux:version-unique, def:thickPts
REASON: notation h_eps(z) for circle averages: AUTO-3 version, existence and a.s. uniqueness
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L372:cor1.7-proof
KIND: proof-region
SOURCE: source/paper.txt#L372@L372-L374
DISPOSITION: NODE cor:1.7#apply-1.6, cor:1.7#value-d
REASON: derivation of Cor 1.7 from Cor 1.6 with X=U and identification of d_gamma
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L448:optimality-claims
KIND: claim
SOURCE: source/paper.txt#L448@L448-L457
DISPOSITION: EXCLUDED
REASON: optimality of the bounds of Theorem 1.8 for X=T^alpha (exposition, pre-marked L448-L470; feeds no root)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L481:strictness
KIND: claim
SOURCE: source/paper.txt#L481@L481-L484
DISPOSITION: EXCLUDED
REASON: 'the bounds of Theorem 1.8 are strictly better than (1.16) except in degenerate cases' (comparison; feeds no current root; verified in S1 section 3)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L485:geodesic-motivation
KIND: claim
SOURCE: source/paper.txt#L485@L485-L489
DISPOSITION: EXCLUDED
REASON: expository remark on geodesics and the MQ18 dimension bound (pre-marked L485-L489)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L503:sqrt83-value
KIND: claim
SOURCE: source/paper.txt#L503@L503-L506
DISPOSITION: NODE cor:1.10.sqrt83, cor:1.10#sqrt83-arith, par:sqrt83-values
REASON: the value (4+sqrt15)/6 for gamma=sqrt(8/3) is the root cor_1_10_sqrt83_of_dGamma (frozen range L503-L506 overlaps the pre-marked exposition range L503-L512, which only excludes the surrounding comparison with GP19)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L513:ball-boundary-bound
KIND: claim
SOURCE: source/paper.txt#L513@L513-L522
DISPOSITION: NODE cor:1.11#apply-1.15
REASON: derivation of a non-trivial bound for boundary components 'from this and Theorem 1.8'; the quantum-dimension fact from Bet15 is an R3 hypothesis
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L546:outline
KIND: claim
SOURCE: source/paper.txt#L546@L546-L552
DISPOSITION: EXCLUDED
REASON: section outline (pre-marked L545-L569)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L557:footnote-5
KIND: claim
SOURCE: source/paper.txt#L557@L557-L561
DISPOSITION: EXCLUDED
REASON: footnote 5 to Cor 1.11 (internal-metric quantum dimension 2 implies dimension at most 2 w.r.t. D_h; lower bound unwritten): by R3 this is the hypothesis dim^gamma(boundary) <= 2 of cor:1.11, not a node; the pre-marked range L545-L569 does not cover it as an outline item
COVERAGE_STATUS: REVIEWED
EXTRACTOR: reviewer-A/sonnet
REVIEWER: reviewer-global/sonnet

ITEM: inv:L553:notation
KIND: definition
SOURCE: source/paper.txt#L553@L553-L556
DISPOSITION: EXCLUDED
REASON: Section 1.4 basic notation (N, discrete intervals, O and o, neighbourhoods B_r(X), L565-L567); notation is tracked in CONVENTIONS (pre-marked L545-L569); no proof depends on it as a claim
COVERAGE_STATUS: REVIEWED
EXTRACTOR: reviewer-A/sonnet
REVIEWER: reviewer-global/sonnet

ITEM: inv:L295:constant-choice
KIND: claim
SOURCE: source/paper.txt#L295@L295-L301
DISPOSITION: EXCLUDED
REASON: the gamma-LQG metric is fixed only up to a deterministic multiplicative constant, chosen arbitrarily; 'the choice will not play any role'. Covered by asm:setting (D is any strong gamma-LQG metric) and by the constant quantifier of thm:1.3; no proof uses a normalization
COVERAGE_STATUS: REVIEWED
EXTRACTOR: reviewer-A/sonnet
REVIEWER: reviewer-global/sonnet

ITEM: inv:heading:L570
KIND: heading
SOURCE: source/paper.txt#heading:L570@L570-L570
DISPOSITION: EXCLUDED
REASON: section heading, no mathematical content
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:heading:L573
KIND: heading
SOURCE: source/paper.txt#heading:L573@L573-L573
DISPOSITION: EXCLUDED
REASON: subsection heading
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:cite:L575:GHM15
KIND: citation
SOURCE: source/paper.txt#cite:L575:GHM15@L575-L575
DISPOSITION: EXCLUDED
REASON: attribution only; the specific GHM results are modeled where used (ghm15:lem3.15, ghm15:lem3.13)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:cite:L579:GHM15
KIND: citation
SOURCE: source/paper.txt#cite:L579:GHM15@L579-L579
DISPOSITION: EXCLUDED
REASON: attribution only ("very similar to [GHM15, Lemma 4.3]"); not used as an input of any proof
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:lemma:2.1
KIND: lemma
SOURCE: source/paper.txt#lemma:2.1@L582-L588
DISPOSITION: NODE lem:2.1
REASON: statement node
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.1
KIND: display
SOURCE: source/paper.txt#eq:2.1@L586-L586
DISPOSITION: NODE eq:2.1
REASON: definition of X^{alpha,zeta}
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:proof:L592
KIND: proof-region
SOURCE: source/paper.txt#proof:L592@L592-L602
DISPOSITION: NODE lem:2.1#thick-cover, lem:2.1#countable-stability
REASON: proof split into the inclusion and the countable-stability step
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.2
KIND: display
SOURCE: source/paper.txt#eq:2.2@L596-L596
DISPOSITION: NODE lem:2.1#thick-cover
REASON: inclusion (2.2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:lemma:2.2
KIND: lemma
SOURCE: source/paper.txt#lemma:2.2@L606-L614
DISPOSITION: NODE lem:2.2
REASON: statement node
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.3
KIND: display
SOURCE: source/paper.txt#eq:2.3@L614-L614
DISPOSITION: NODE eq:2.3
REASON: definition of m and M
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:cite:L618:GHM15
KIND: citation
SOURCE: source/paper.txt#cite:L618:GHM15@L618-L618
DISPOSITION: NODE lem:2.3#as-from-prob
REASON: cited input of Lemma 2.3 (edge to ghm15:lem3.15)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:lemma:2.3
KIND: lemma
SOURCE: source/paper.txt#lemma:2.3@L620-L624
DISPOSITION: NODE lem:2.3
REASON: statement node = GHM15 Lemma 3.15
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:cite:L620:GHM15
KIND: citation
SOURCE: source/paper.txt#cite:L620:GHM15@L620-L620
DISPOSITION: NODE lem:2.3
REASON: same citation as the statement header of Lemma 2.3
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:proof:L627
KIND: proof-region
SOURCE: source/paper.txt#proof:L627@L627-L647
DISPOSITION: NODE lem:2.2#apply-lem2.3, lem:2.2#combine
REASON: proof split into the application of Lemma 2.3 and the combination
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.4
KIND: display
SOURCE: source/paper.txt#eq:2.4@L631-L631
DISPOSITION: NODE lem:2.2#combine
REASON: estimate (2.4) from Lemma 2.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.5
KIND: display
SOURCE: source/paper.txt#eq:2.5@L636-L637
DISPOSITION: NODE lem:2.2#apply-lem2.3
REASON: added item: display (2.5) missing from the mechanical inventory
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:heading:L649
KIND: heading
SOURCE: source/paper.txt#heading:L649@L649-L649
DISPOSITION: EXCLUDED
REASON: subsection heading
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L650:reductions-2.2
KIND: proof-region
SOURCE: source/paper.txt#L650:reductions-2.2@L650-L659
DISPOSITION: NODE red:normalize
REASON: added item: standing reductions of Section 2.2 (conditioning on X, countable stability, Markov property, Weyl scaling)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:cite:L654:MS17
KIND: citation
SOURCE: source/paper.txt#cite:L654:MS17@L654-L654
DISPOSITION: EXCLUDED
REASON: R1 (whole plane, U = C): the reduction red:normalize compares h with a whole-plane GFF plus a continuous function directly (S1 section 5.5); the Markov-property comparison with a zero-boundary GFF that MS17 Prop 2.8 supplies is only needed for proper domains U (AUTO-20)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:lemma:2.4
KIND: lemma
SOURCE: source/paper.txt#lemma:2.4@L663-L669
DISPOSITION: NODE lem:2.4
REASON: statement node
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.6
KIND: display
SOURCE: source/paper.txt#eq:2.6@L665-L666
DISPOSITION: NODE lem:2.4
REASON: display (2.6) is the statement of Lemma 2.4
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:proof:L673
KIND: proof-region
SOURCE: source/paper.txt#proof:L673@L673-L677
DISPOSITION: NODE lem:2.4#instantiate, lem:2.4#general-centre, ext:dfg19-prop3.9
REASON: proof split into the DFG+19 Prop 3.9 application and the general-centre transfer
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:proof:L679
KIND: proof-region
SOURCE: source/paper.txt#proof:L679@L679-L846
DISPOSITION: NODE thm:1.5#proof-upper, thm:1.5#upper-params, thm:1.5#upper-euclid-cover, thm:1.5#upper-markov, thm:1.5#upper-independence, thm:1.5#upper-first-moment, thm:1.5#upper-second-moment, thm:1.5#upper-exponent, thm:1.5#upper-tail-2.10, thm:1.5#upper-cover-to-dim, thm:1.5#upper-limit
REASON: proof of the upper bound, split into its parameter choice, covers, Markov, factorization, two expectations, exponent, Borel-Cantelli and limit steps
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.7
KIND: display
SOURCE: source/paper.txt#eq:2.7@L690-L696
DISPOSITION: NODE thm:1.5#upper-params
REASON: threshold for l
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.8
KIND: display
SOURCE: source/paper.txt#eq:2.8@L699-L699
DISPOSITION: NODE thm:1.5#upper-cover-to-dim
REASON: claim dim^gamma X^{alpha,zeta} <= l
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.9
KIND: display
SOURCE: source/paper.txt#eq:2.9@L711-L711
DISPOSITION: NODE thm:1.5#upper-euclid-cover
REASON: Euclidean cover condition
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.10
KIND: display
SOURCE: source/paper.txt#eq:2.10@L723-L723
DISPOSITION: NODE thm:1.5#upper-tail-2.10
REASON: claim (2.10)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.11
KIND: display
SOURCE: source/paper.txt#eq:2.11@L765-L775
DISPOSITION: NODE thm:1.5#upper-markov
REASON: Markov bound
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.12
KIND: display
SOURCE: source/paper.txt#eq:2.12@L780-L782
DISPOSITION: NODE thm:1.5#upper-independence
REASON: summand and its factorization
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:cite:L787:DS11
KIND: citation
SOURCE: source/paper.txt#cite:L787:DS11@L787-L787
DISPOSITION: NODE ext:ds11-circleavg-indep
REASON: cited independence used in the factorization
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.13
KIND: display
SOURCE: source/paper.txt#eq:2.13@L804-L808
DISPOSITION: NODE thm:1.5#upper-first-moment
REASON: first expectation
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.14
KIND: display
SOURCE: source/paper.txt#eq:2.14@L811-L818
DISPOSITION: NODE thm:1.5#upper-second-moment
REASON: second expectation bound
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.15
KIND: display
SOURCE: source/paper.txt#eq:2.15@L825-L831
DISPOSITION: NODE thm:1.5#upper-second-moment
REASON: Gaussian tail bound
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:heading:L847
KIND: heading
SOURCE: source/paper.txt#heading:L847@L847-L847
DISPOSITION: EXCLUDED
REASON: subsection heading
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:proposition:2.5
KIND: proposition
SOURCE: source/paper.txt#proposition:2.5@L851-L855
DISPOSITION: NODE prop:2.5
REASON: frozen anchor (root)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.16
KIND: display
SOURCE: source/paper.txt#eq:2.16@L854-L854
DISPOSITION: NODE prop:2.5
REASON: display is the conclusion of Prop 2.5
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L856:thm1.5-lower-deduction
KIND: proof-region
SOURCE: source/paper.txt#L856:thm1.5-lower-deduction@L856-L857
DISPOSITION: NODE thm:1.5#proof-lower
REASON: added item: lower bound of Thm 1.5 as consequence of Prop 2.5 and (1.11)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L858:reductions-2.3
KIND: proof-region
SOURCE: source/paper.txt#L858:reductions-2.3@L858-L863
DISPOSITION: NODE prop:2.5#reduce-bounded
REASON: added item: reduction of Prop 2.5 to the whole-plane GFF and bounded X
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:lemma:2.6
KIND: lemma
SOURCE: source/paper.txt#lemma:2.6@L865-L870
DISPOSITION: NODE lem:2.6
REASON: statement node
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.17
KIND: display
SOURCE: source/paper.txt#eq:2.17@L870-L870
DISPOSITION: NODE lem:2.6
REASON: conclusion of Lemma 2.6
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:lemma:2.7
KIND: lemma
SOURCE: source/paper.txt#lemma:2.7@L876-L880
DISPOSITION: NODE lem:2.7
REASON: statement node
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.18
KIND: display
SOURCE: source/paper.txt#eq:2.18@L881-L881
DISPOSITION: NODE lem:2.7
REASON: conclusion of Lemma 2.7
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:proof:L885
KIND: proof-region
SOURCE: source/paper.txt#proof:L885@L885-L888
DISPOSITION: NODE lem:2.7#instantiate, lem:2.7#general-centre, ext:dfg19-prop3.1
REASON: proof split into the DFG+19 Prop 3.1 application and the general-centre transfer
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:proof:L889
KIND: proof-region
SOURCE: source/paper.txt#proof:L889@L889-L927
DISPOSITION: NODE lem:2.6#lattice-union-bound, lem:2.6#circleavg-continuity, lem:2.6#select-lattice-annulus, lem:2.6#conclude
REASON: proof of Lemma 2.6 split into union bound, continuity input, lattice and annulus choice, and the closing combination
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.19
KIND: display
SOURCE: source/paper.txt#eq:2.19@L893-L893
DISPOSITION: NODE lem:2.6#lattice-union-bound
REASON: union bound over lattice
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.20
KIND: display
SOURCE: source/paper.txt#eq:2.20@L903-L903
DISPOSITION: NODE lem:2.6#lattice-union-bound
REASON: union bound over n
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:cite:L904:GHM15
KIND: citation
SOURCE: source/paper.txt#cite:L904:GHM15@L904-L904
DISPOSITION: NODE lem:2.6#circleavg-continuity
REASON: cited continuity lemma (edge to ghm15:lem3.13)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:cite:L905:HMP10
KIND: citation
SOURCE: source/paper.txt#cite:L905:HMP10@L905-L905
DISPOSITION: NODE lem:2.6#circleavg-continuity
REASON: cited modulus (edge to hmp10:prop2.1)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.21
KIND: display
SOURCE: source/paper.txt#eq:2.21@L906-L908
DISPOSITION: NODE lem:2.6#circleavg-continuity
REASON: added item: display (2.21) missing from the mechanical inventory
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.22
KIND: display
SOURCE: source/paper.txt#eq:2.22@L916-L916
DISPOSITION: NODE lem:2.6#select-lattice-annulus
REASON: comparison (2.22)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:proof:L928
KIND: proof-region
SOURCE: source/paper.txt#proof:L928@L928-L1003
DISPOSITION: NODE prop:2.5, prop:2.5#quantum-cover, prop:2.5#holder-step, prop:2.5#apply-lem2.2, prop:2.5#apply-lem2.6, prop:2.5#exponent-chain, prop:2.5#claim-2.23, prop:2.5#limits
REASON: proof of the lower bound (this is the proof of Prop 2.5) split into its cover, Holder, two applications, exponent chain, claim and limits; the short deduction of the Thm 1.5 lower bound is item inv:L856:thm1.5-lower-deduction
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.23
KIND: display
SOURCE: source/paper.txt#eq:2.23@L936-L936
DISPOSITION: NODE prop:2.5#claim-2.23
REASON: claim (2.23)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.24
KIND: display
SOURCE: source/paper.txt#eq:2.24@L945-L945
DISPOSITION: NODE prop:2.5#quantum-cover
REASON: quantum cover condition
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.25
KIND: display
SOURCE: source/paper.txt#eq:2.25@L949-L949
DISPOSITION: NODE prop:2.5#quantum-cover
REASON: definition of r_i
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.26
KIND: display
SOURCE: source/paper.txt#eq:2.26@L958-L958
DISPOSITION: NODE prop:2.5#exponent-chain
REASON: claim (2.26)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.27
KIND: display
SOURCE: source/paper.txt#eq:2.27@L964-L964
DISPOSITION: NODE prop:2.5#quantum-cover
REASON: upper bound (2.27)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.28
KIND: display
SOURCE: source/paper.txt#eq:2.28@L982-L982
DISPOSITION: NODE prop:2.5#apply-lem2.2
REASON: lower bound on circle averages
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L973:holder-step
KIND: proof-region
SOURCE: source/paper.txt#L973:holder-step@L973-L978
DISPOSITION: NODE prop:2.5#holder-step
REASON: added item: Holder continuity input (DFG+19 Thm 1.7) for the Euclidean radii
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L1001:thm1.5-assembly
KIND: proof-region
SOURCE: source/paper.txt#L1001:thm1.5-assembly@L570-L1003
DISPOSITION: NODE thm:1.5#proof
REASON: added item: assembly of Section 2 into the proof of Theorem 1.5
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:heading:L1004
KIND: heading
SOURCE: source/paper.txt#inv-heading-L1004@L1004-L1004
DISPOSITION: EXCLUDED
REASON: section heading; no mathematical content
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1005:wlog-reduction
KIND: claim
SOURCE: source/paper.txt#inv-L1005-wlog-reduction@L1005-L1006
DISPOSITION: NODE red:normalize
REASON: WLOG X bounded deterministic and h normalized GFF; canonical shared node owned by slice B (spec §3)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:proof:L1009
KIND: proof-region
SOURCE: source/paper.txt#inv-proof-L1009@L1009-L1019
DISPOSITION: NODE thm:1.4#proof-upper, thm:1.4#upper-optimal-alpha, thm:1.4#upper-invert
REASON: proof of the upper bound split into the application of Theorem 1.5 at alpha* and the inversion (SOURCE_GAP S2-2.1)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:3.1
KIND: display
SOURCE: source/paper.txt#inv-eq-3.1@L1015-L1015
DISPOSITION: NODE thm:1.4#upper-optimal-alpha
REASON: (3.1) is the conclusion of the application at alpha*
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:lemma:3.1
KIND: lemma
SOURCE: source/paper.txt#inv-lemma-3.1@L1020-L1028
DISPOSITION: NODE lem:3.1
REASON: Lemma 3.1 statement
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:3.2
KIND: display
SOURCE: source/paper.txt#inv-eq-3.2@L1025-L1025
DISPOSITION: NODE lem:3.1, lem:3.1#q-to-one
REASON: (3.2) is the statement of Lemma 3.1 and the output of the q -> 1 step
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:proof:L1029
KIND: proof-region
SOURCE: source/paper.txt#inv-proof-L1029@L1029-L1066
DISPOSITION: NODE lem:3.1#independence, lem:3.1#moment-scaled, lem:3.1#variance-bound, lem:3.1#holder, lem:3.1#q-to-one
REASON: proof of Lemma 3.1 split into independence, moment bound, variance bound, Hölder, limit q->1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1030:DS11
KIND: citation
SOURCE: source/paper.txt#inv-cite-L1030-DS11@L1030-L1030
DISPOSITION: NODE ext:ds11-circleavg-indep
REASON: cited result is used in the proof (independence of circle average increments)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:3.3
KIND: display
SOURCE: source/paper.txt#inv-eq-3.3@L1044-L1044
DISPOSITION: NODE lem:3.1#moment-scaled
REASON: (3.3) is the conclusion of the moment-scaled step
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:3.4
KIND: display
SOURCE: source/paper.txt#inv-eq-3.4@L1061-L1061
DISPOSITION: NODE lem:3.1#holder
REASON: (3.4) is the conclusion of the Hölder step
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1047:variance-claim
KIND: claim
SOURCE: source/paper.txt#inv-L1047-variance-claim@L1047-L1048
DISPOSITION: NODE lem:3.1#variance-bound
REASON: unlabeled claim that Var h_1(z) is bounded on K (SOURCE_GAP S2-G2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:proof:L1067
KIND: proof-region
SOURCE: source/paper.txt#inv-proof-L1067@L1067-L1091
DISPOSITION: NODE thm:1.4#proof-lower, thm:1.4#lower-reduction, thm:1.4#lower-cover, thm:1.4#lower-expectation, thm:1.4#lower-markov-bc, thm:1.4#lower-content-to-dim, thm:1.4#lower-conclude, thm:1.4#lower-dgamma-bound
REASON: proof of the lower bound split by substantive step; lower-dgamma-bound is the repaired by-product (S2-P2, AUTO-11)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1004:assembly-thm1.4
KIND: proof-region
SOURCE: source/paper.txt#inv-L1004-assembly-thm1.4@L1004-L1091
DISPOSITION: NODE thm:1.4#proof
REASON: assembly of Section 3: both bounds under the WLOG reduction
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:heading:L1094
KIND: heading
SOURCE: source/paper.txt#inv-heading-L1094@L1094-L1094
DISPOSITION: EXCLUDED
REASON: section heading; no mathematical content
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1095:reduce-unit-square
KIND: claim
SOURCE: source/paper.txt#inv-L1095-reduce-unit-square@L1095-L1103
DISPOSITION: NODE thm:1.8#reduce-unit-square, thm:1.8#bounds-monotone
REASON: WLOG U=C, normalized h, X in [0,1]^2; uses monotonicity of the bounds (SOURCE_GAP S2-G4, S2-P5)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:heading:L1104
KIND: heading
SOURCE: source/paper.txt#inv-heading-L1104@L1104-L1104
DISPOSITION: EXCLUDED
REASON: subsection heading; no mathematical content
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1105:def-Dn
KIND: definition
SOURCE: source/paper.txt#inv-L1105-def-Dn@L1105-L1106
DISPOSITION: NODE def:Dn
REASON: definition of the dyadic squares D_n
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1106:sketch-quantum
KIND: proof-region
SOURCE: source/paper.txt#inv-L1106-sketch-quantum@L1106-L1115
DISPOSITION: EXCLUDED
REASON: strategy overview of the proof of (1.14); every step is covered at its place in the proof (nodes thm:1.8.quantum#*)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:lemma:4.1
KIND: lemma
SOURCE: source/paper.txt#inv-lemma-4.1@L1116-L1131
DISPOSITION: NODE lem:4.1
REASON: Lemma 4.1 statement including the empty-set case
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.1
KIND: display
SOURCE: source/paper.txt#inv-eq-4.1@L1124-L1124
DISPOSITION: NODE lem:4.1, lem:4.1#markov-count
REASON: (4.1) is the conclusion of Lemma 4.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:proof:L1133
KIND: proof-region
SOURCE: source/paper.txt#inv-proof-L1133@L1133-L1146
DISPOSITION: NODE lem:4.1#per-square, lem:4.1#markov-count, lem:4.1#empty
REASON: proof split into the DFG+19 application, the Markov count, the empty case
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.2
KIND: display
SOURCE: source/paper.txt#inv-eq-4.2@L1140-L1140
DISPOSITION: NODE lem:4.1#per-square
REASON: (4.2) is the conclusion of the per-square step
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:proof:L1148
KIND: proof-region
SOURCE: source/paper.txt#inv-proof-L1148@L1148-L1259
DISPOSITION: NODE thm:1.8.quantum#proof, thm:1.8.quantum#partition, thm:1.8.quantum#bc-closure, thm:1.8.quantum#dgamma-branch, thm:1.8.quantum#choose-x-ell, thm:1.8.quantum#dyadic-cover, thm:1.8.quantum#count-bound, thm:1.8.quantum#worst-case, thm:1.8.quantum#class-sum, thm:1.8.quantum#dominant-term, thm:1.8.quantum#sum-over-n, thm:1.8.quantum#cover-to-dimension, thm:1.8.quantum#limit-x-ell
REASON: proof of (1.14) split into Steps 1-4 with the repairs S2-F1, S2-P6, S2-P8..P11
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.3
KIND: display
SOURCE: source/paper.txt#inv-eq-4.3@L1151-L1151
DISPOSITION: NODE thm:1.8.quantum#partition
REASON: parameter partition
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.4
KIND: display
SOURCE: source/paper.txt#inv-eq-4.4@L1160-L1160
DISPOSITION: NODE thm:1.8.quantum#partition
REASON: class definition D_{n,k}
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.5
KIND: display
SOURCE: source/paper.txt#inv-eq-4.5@L1165-L1165
DISPOSITION: NODE thm:1.8.quantum#partition
REASON: class definition D_{n,K+1}
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.6
KIND: display
SOURCE: source/paper.txt#inv-eq-4.6@L1174-L1174
DISPOSITION: NODE thm:1.8.quantum#bc-closure
REASON: counting event closed under Borel-Cantelli
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.7
KIND: display
SOURCE: source/paper.txt#inv-eq-4.7@L1184-L1184
DISPOSITION: NODE thm:1.8.quantum#choose-x-ell
REASON: choice of ell
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1179:dgamma-branch
KIND: claim
SOURCE: source/paper.txt#inv-L1179-dgamma-branch@L1179-L1181
DISPOSITION: NODE thm:1.8.quantum#dgamma-branch
REASON: first branch of (1.14): dimγ X <= d_γ when dim0 X >= 2-γ^2/2 (SOURCE_GAP S2-P6)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.8
KIND: display
SOURCE: source/paper.txt#inv-eq-4.8@L1191-L1191
DISPOSITION: NODE thm:1.8.quantum#dyadic-cover
REASON: dyadic cover S(n_0)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.9
KIND: display
SOURCE: source/paper.txt#inv-eq-4.9@L1200-L1200
DISPOSITION: NODE thm:1.8.quantum#cover-to-dimension, thm:1.8.quantum#sum-over-n
REASON: claim (4.9): the sum tends to 0, and its consequence dimγ X <= ell
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.10
KIND: display
SOURCE: source/paper.txt#inv-eq-4.10@L1207-L1207
DISPOSITION: NODE thm:1.8.quantum#count-bound
REASON: count bound
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1208:worst-case-rearrangement
KIND: claim
SOURCE: source/paper.txt#inv-L1208-worst-case-rearrangement@L1208-L1209
DISPOSITION: NODE thm:1.8.quantum#worst-case
REASON: unlabeled claim that the sum is maximized by the 2^{xn} largest squares
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.11
KIND: display
SOURCE: source/paper.txt#inv-eq-4.11@L1214-L1214
DISPOSITION: NODE thm:1.8.quantum#class-sum
REASON: definition of k(x) and s_{k(x)}
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.12
KIND: display
SOURCE: source/paper.txt#inv-eq-4.12@L1225-L1225
DISPOSITION: NODE thm:1.8.quantum#class-sum
REASON: class-wise bound (repaired, SOURCE_GAP S2-F1)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.13
KIND: display
SOURCE: source/paper.txt#inv-eq-4.13@L1246-L1246
DISPOSITION: NODE thm:1.8.quantum#dominant-term
REASON: dominant-term bound
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.14
KIND: display
SOURCE: source/paper.txt#inv-eq-4.14@L1255-L1255
DISPOSITION: NODE thm:1.8.quantum#sum-over-n
REASON: summation over n
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:heading:L1261
KIND: heading
SOURCE: source/paper.txt#inv-heading-L1261@L1261-L1261
DISPOSITION: EXCLUDED
REASON: subsection heading; no mathematical content
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1262:sketch-euclid
KIND: proof-region
SOURCE: source/paper.txt#inv-L1262-sketch-euclid@L1262-L1278
DISPOSITION: EXCLUDED
REASON: strategy overview of the proof of (1.15); every step is covered at its place in the proof (nodes thm:1.8.euclid#*)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1279:def-Rm-parent
KIND: definition
SOURCE: source/paper.txt#inv-L1279-def-Rm-parent@L1279-L1284
DISPOSITION: NODE def:Rm
REASON: definition of the dyadic parent S' and of R_m
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.15
KIND: display
SOURCE: source/paper.txt#inv-eq-4.15@L1284-L1284
DISPOSITION: NODE def:Rm
REASON: (4.15) is the defining display of R_m
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1285:tiling-claim
KIND: claim
SOURCE: source/paper.txt#inv-L1285-tiling-claim@L1285-L1286
DISPOSITION: NODE def:Rm#covering
REASON: claim that R_m is a tiling: only the covering part is used; the tiling claim is false/unused (S2-F2, AUTO-9)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:lemma:4.2
KIND: lemma
SOURCE: source/paper.txt#inv-lemma-4.2@L1287-L1288
DISPOSITION: NODE lem:4.2
REASON: Lemma 4.2 statement
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:proof:L1289
KIND: proof-region
SOURCE: source/paper.txt#inv-proof-L1289@L1289-L1292
DISPOSITION: NODE lem:4.2, lem:4.2#boundary-distance
REASON: proof of Lemma 4.2; the length-space equality is the bridge step
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:lemma:4.3
KIND: lemma
SOURCE: source/paper.txt#inv-lemma-4.3@L1294-L1303
DISPOSITION: NODE lem:4.3
REASON: Lemma 4.3 statement including the empty-set case
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.16
KIND: display
SOURCE: source/paper.txt#inv-eq-4.16@L1301-L1301
DISPOSITION: NODE lem:4.3, lem:4.3#markov-count
REASON: (4.16) is the conclusion of Lemma 4.3
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:proof:L1304
KIND: proof-region
SOURCE: source/paper.txt#inv-proof-L1304@L1304-L1323
DISPOSITION: NODE lem:4.3#prob-all-scales, lem:4.3#route-paper, lem:4.3#paper-apply-lem3.21, lem:4.3#paper-axiomIV-extension, lem:4.3#route-direct, lem:4.3#direct-geometry, lem:4.3#direct-gaussian-tail, lem:4.3#direct-combine, lem:4.3#sum-scales, lem:4.3#markov-count, lem:4.3#empty
REASON: proof split: per-scale estimate (two routes, AUTO-12), summation, Markov, empty case
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.17
KIND: display
SOURCE: source/paper.txt#inv-eq-4.17@L1312-L1312
DISPOSITION: NODE lem:4.3#prob-all-scales
REASON: (4.17) per-scale bound
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1313:axiomIV-extension
KIND: claim
SOURCE: source/paper.txt#inv-L1313-axiomIV-extension@L1313-L1313
DISPOSITION: NODE lem:4.3#paper-axiomIV-extension
REASON: unlabeled claim 'easily seen with Axiom IV' (SOURCE_GAP S2-G6)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.18
KIND: display
SOURCE: source/paper.txt#inv-eq-4.18@L1320-L1320
DISPOSITION: NODE lem:4.3#sum-scales
REASON: expectation bound
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:proof:L1326
KIND: proof-region
SOURCE: source/paper.txt#inv-proof-L1326@L1326-L1451
DISPOSITION: NODE thm:1.8.euclid#proof, thm:1.8.euclid#partition, thm:1.8.euclid#bc-closure, thm:1.8.euclid#reduce-sum, thm:1.8.euclid#ball-cover, thm:1.8.euclid#assign-squares, thm:1.8.euclid#count-bound, thm:1.8.euclid#worst-case, thm:1.8.euclid#class-sum, thm:1.8.euclid#monotone, thm:1.8.euclid#dominant-term, thm:1.8.euclid#sum-over-m, thm:1.8.euclid#cover-to-dimension, thm:1.8.euclid#limit-ell-x
REASON: proof of (1.15) split into Steps 1-4 with the repairs S2-F1', S2-F3, S2-T8
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.19
KIND: display
SOURCE: source/paper.txt#inv-eq-4.19@L1329-L1329
DISPOSITION: NODE thm:1.8.euclid#partition
REASON: parameter partition
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.20
KIND: display
SOURCE: source/paper.txt#inv-eq-4.20@L1339-L1339
DISPOSITION: NODE thm:1.8.euclid#partition
REASON: class definition R_{m,k}
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.21
KIND: display
SOURCE: source/paper.txt#inv-eq-4.21@L1351-L1351
DISPOSITION: NODE thm:1.8.euclid#bc-closure
REASON: counting event closed under Borel-Cantelli
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.22
KIND: display
SOURCE: source/paper.txt#inv-eq-4.22@L1360-L1360
DISPOSITION: NODE thm:1.8.euclid#reduce-sum
REASON: choice of x
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.23
KIND: display
SOURCE: source/paper.txt#inv-eq-4.23@L1368-L1368
DISPOSITION: NODE thm:1.8.euclid#ball-cover
REASON: D_h-ball cover
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.24
KIND: display
SOURCE: source/paper.txt#inv-eq-4.24@L1382-L1382
DISPOSITION: NODE thm:1.8.euclid#cover-to-dimension, thm:1.8.euclid#sum-over-m
REASON: claim (4.24) and its consequence dim0 X <= x
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1373:square-assignment
KIND: claim
SOURCE: source/paper.txt#inv-L1373-square-assignment@L1373-L1381
DISPOSITION: NODE thm:1.8.euclid#assign-squares
REASON: assignment S_A and Lemma 4.2 application
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.25
KIND: display
SOURCE: source/paper.txt#inv-eq-4.25@L1399-L1399
DISPOSITION: NODE thm:1.8.euclid#count-bound
REASON: count bound (repaired, SOURCE_GAP S2-F3)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1407:eq4.26
KIND: display
SOURCE: source/paper.txt#inv-L1407-eq4.26@L1405-L1407
DISPOSITION: NODE thm:1.8.euclid#class-sum
REASON: definition of k(ell) and t_{k(ell)}; display (4.26) missing from the mechanical inventory
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.27
KIND: display
SOURCE: source/paper.txt#inv-eq-4.27@L1418-L1418
DISPOSITION: NODE thm:1.8.euclid#class-sum
REASON: class-wise bound (repaired, SOURCE_GAP S2-F1')
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1423:monotone-claim
KIND: claim
SOURCE: source/paper.txt#inv-L1423-monotone-claim@L1423-L1431
DISPOSITION: NODE thm:1.8.euclid#monotone
REASON: unlabeled claim that t -> 2t-(1-tξQ)^2/(2ξ^2 t)-xt is increasing (SOURCE_GAP S2-G12)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1435:eq4.28
KIND: display
SOURCE: source/paper.txt#inv-L1435-eq4.28@L1435-L1435
DISPOSITION: NODE thm:1.8.euclid#dominant-term
REASON: dominant-term bound (4.28); display missing from the mechanical inventory
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.29
KIND: display
SOURCE: source/paper.txt#inv-eq-4.29@L1448-L1448
DISPOSITION: NODE thm:1.8.euclid#sum-over-m
REASON: summation over m
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1362:limit-ell-x
KIND: claim
SOURCE: source/paper.txt#inv-L1362-limit-ell-x@L1362-L1363
DISPOSITION: NODE thm:1.8.euclid#limit-ell-x
REASON: final limiting argument in Step 2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1133:cite-DFG19-lem3.19
KIND: citation
SOURCE: source/paper.txt#inv-L1133-cite-DFG19-lem3.19@L1133-L1134
DISPOSITION: NODE ext:dfg19-lem3.19
REASON: cited result [DFG+19, Lemma 3.19] used with r=1, K=[0,1]^2; added citation item (not in the mechanical inventory)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1304:cite-DFG19-lem3.21
KIND: citation
SOURCE: source/paper.txt#inv-L1304-cite-DFG19-lem3.21@L1304-L1305
DISPOSITION: NODE ext:dfg19-lem3.21
REASON: cited result [DFG+19, Lemma 3.21] used by the paper's route; added citation item
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1034:gaussian-mgf
KIND: citation
SOURCE: source/paper.txt#inv-L1034-gaussian-mgf@L1034-L1034
DISPOSITION: NODE ext:standard-gaussian-mgf
REASON: named standard formula E[e^Z]=e^{Var(Z)/2} explicitly invoked
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1048:holder
KIND: citation
SOURCE: source/paper.txt#inv-L1048-holder@L1048-L1048
DISPOSITION: NODE ext:standard-holder-inequality
REASON: Hölder inequality explicitly invoked
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:ghm15:modification-convention
KIND: claim
SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-circle-cont@L1116-L1117
DISPOSITION: NODE aux:version-unique, ext:base-circleavg-version
REASON: "we henceforth assume ... a modification": the continuous version (ext:base-circleavg-version, AUTO-3) and its a.s. uniqueness (aux:version-unique, slice A; the E duplicate ghm15:version-unique is deleted)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:ghm15:lem3.13
KIND: lemma
SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-circle-cont@L1104-L1110
DISPOSITION: NODE ghm15:lem3.13
REASON: statement of the circle-average continuity modulus; two routes
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:ghm15:lem3.13-proof
KIND: proof-region
SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-circle-cont-proof@L1111-L1113
DISPOSITION: NODE ghm15:lem3.13#route-paper, ghm15:lem3.13#route-direct, ghm15:lem3.13#abscont-transfer, ghm15:lem3.13#exponent-matching, ghm15:lem3.13#incr-var, ghm15:lem3.13#incr-moment
REASON: source route (HMP + absolute continuity) and the adopted whole-plane route (modified KC with whole-plane moments)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:ghm15:lem3.14
KIND: lemma
SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-circle-shift@L1118-L1124
DISPOSITION: NODE ghm15:lem3.14
REASON: shifted-centre tail; consumed by the paper route of Lemma 3.15
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:ghm15:lem3.14-proof
KIND: proof-region
SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-circle-shift-proof@L1125-L1135
DISPOSITION: NODE ghm15:lem3.14#shift-continuity, ghm15:lem3.14#same-centre-bm
REASON: two-step proof: continuity on C~(C) and same-centre BM tail
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:ghm15:lem3.15
KIND: lemma
SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-gff-cont-spread@L1139-L1145
DISPOSITION: NODE ghm15:lem3.15
REASON: statement of the spread lemma (feeds lem:2.3)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:ghm15:lem3.15-proof-discrete
KIND: proof-region
SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-gff-cont-spread-proof@L1147-L1167
DISPOSITION: NODE ghm15:lem3.15#route-paper, ghm15:lem3.15#route-pairfree, ghm15:lem3.15#net, ghm15:lem3.15#paper-union, ghm15:lem3.15#pairfree-split, ghm15:lem3.15#pairfree-first-term, ghm15:lem3.15#pairfree-second-term, ghm15:lem3.15#pairfree-union
REASON: net and union bound over pairs (SOURCE_GAP S3-F1) beside the pair-free re-route (AUTO-16)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:ghm15:lem3.15-proof-interpolation
KIND: proof-region
SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-gff-cont-spread-proof@L1168-L1187
DISPOSITION: NODE ghm15:lem3.15#interpolate
REASON: zeta_n interpolation and the inclusion (eqn-bigcup-contain)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:ghm15:prop3.16
KIND: proposition
SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-local@L1191-L1229
DISPOSITION: EXCLUDED
REASON: quantum-mass lower bound mu_h(B_delta(w)); feeds no current root
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:ghm15:def-thick-points
KIND: definition
SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#sec-thick-pt-dim@L1233-L1246
DISPOSITION: NODE def:thickPts
REASON: T^alpha and T^hat^alpha (the thick-point set is def:thickPts of slice A; T^hat is not consumed); footnote on normalisation is exposition
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:ghm15:thm4.1
KIND: theorem
SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#thm-thick-intersect@L1248-L1254
DISPOSITION: NODE ghm15:thm4.1.lower
REASON: lower bound for alpha in [-2,2], whole plane (AUTO-17)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:ghm15:thm4.1-upper-emptiness
KIND: claim
SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#thm-thick-intersect@L1248-L1254
DISPOSITION: EXCLUDED
REASON: upper bound of the equality and the emptiness branch alpha^2/2 > dim A: excluded by AUTO-17 (not consumed)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:ghm15:thm4.1-closed-reduction
KIND: proof-region
SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#thm-thick-intersect@L1256-L1259
DISPOSITION: NODE ghm15:thm4.1.lower#reduce
REASON: reduction to closed A (compact K via Davies)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:ghm15:sec4-const-remark
KIND: claim
SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#thm-thick-intersect@L1259-L1260
DISPOSITION: NODE ghm15:lem4.2
REASON: a.s. constancy of dimension is Lemma 4.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:ghm15:lem4.2
KIND: lemma
SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-zero-one@L1261-L1263
DISPOSITION: NODE ghm15:lem4.2
REASON: zero-one law
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:ghm15:lem4.2-proof
KIND: proof-region
SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-zero-one@L1264-L1266
DISPOSITION: NODE ghm15:lem4.2#route-paper, ghm15:lem4.2#route-cm, ghm15:lem4.2#cm-shift, ghm15:lem4.2#cm-saturation
REASON: Hewitt-Savage route and the Cameron-Martin re-route (AUTO-18)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:ghm15:sec4.1-upper-intro
KIND: heading
SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#sec-thick-upper@L1270-L1274
DISPOSITION: EXCLUDED
REASON: upper bound section (AUTO-17: not consumed)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:ghm15:lem4.3
KIND: lemma
SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-uniform@L1276-L1283
DISPOSITION: EXCLUDED
REASON: upper-bound lemma (T-hat inside union of A_n); feeds no current root (AUTO-17); our Lemma 2.1 is proved separately by slice B
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:ghm15:lem4.3-proof
KIND: proof-region
SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-uniform@L1284-L1290
DISPOSITION: EXCLUDED
REASON: proof of upper-bound lemma 4.3; feeds no current root
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:ghm15:lem4.4
KIND: lemma
SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-upper@L1293-L1299
DISPOSITION: EXCLUDED
REASON: first-moment estimate for the upper bound; feeds no current root
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:ghm15:lem4.4-proof
KIND: proof-region
SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-upper@L1300-L1306
DISPOSITION: EXCLUDED
REASON: proof of Lemma 4.4; feeds no current root
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:ghm15:thm4.1-upper-proof
KIND: proof-region
SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#sec-thick-upper@L1310-L1336
DISPOSITION: EXCLUDED
REASON: proof of the upper bound of Theorem 4.1; excluded by AUTO-17
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:ghm15:lower-setup
KIND: proof-region
SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#sec-thick-lower@L1343-L1344
DISPOSITION: NODE ghm15:thm4.1.lower#reduce
REASON: WLOG A closed in [0,1]^2 (dyadic piece, rescaling)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:ghm15:def-perfect
KIND: definition
SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#def-perfect@L1345-L1355
DISPOSITION: NODE ghm15:def-perfect
REASON: events E_{z,j}, F_{z,j}, E^n, squares, D_n, D_n^*, perfect points
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:ghm15:perfect-contain
KIND: claim
SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#def-perfect@L1356-L1359
DISPOSITION: NODE hmp10:lem3.2
REASON: P^alpha subset T^alpha cap A, pathwise; cited [HMP, Lemma 3.2]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:ghm15:lem4.5
KIND: lemma
SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-1pt@L1363-L1369
DISPOSITION: NODE ghm15:lem4.5
REASON: one-point lower bound
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:ghm15:lem4.5-proof
KIND: proof-region
SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-1pt-proof@L1370-L1380
DISPOSITION: NODE ghm15:lem4.5#product, ghm15:lem4.5#cone-event
REASON: HMP Lemma A.3 applied per scale; Markov property product; cone event
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:ghm15:lem4.6
KIND: lemma
SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-2pt@L1384-L1393
DISPOSITION: NODE ghm15:lem4.6
REASON: two-point estimate (restatement of HMP Lemma 3.3)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:ghm15:lem4.6-remark
KIND: claim
SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-2pt@L1395-L1403
DISPOSITION: NODE ghm15:lem4.6#distance-form
REASON: distance form with o(abs(z-w)) error (S3-P10)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:ghm15:lower-frostman
KIND: proof-region
SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#lower-proof@L1406-L1419
DISPOSITION: NODE ghm15:thm4.1.lower#frostman-energy
REASON: Frostman measure, finite energy, splitting inequality
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:ghm15:lower-moments
KIND: proof-region
SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#lower-proof@L1421-L1445
DISPOSITION: NODE ghm15:thm4.1.lower#moments
REASON: definition of nu_n and the first two moments and expected energy
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:ghm15:lower-weak-limit
KIND: proof-region
SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#lower-proof@L1445-L1448
DISPOSITION: NODE hmp10:lem3.4, ghm15:thm4.1.lower#positive-prob
REASON: "usual argument": weak limit supported on P^alpha with finite energy
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:ghm15:lower-energy-dim
KIND: proof-region
SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#lower-proof@L1449-L1449
DISPOSITION: NODE ghm15:thm4.1.lower#energy-dim, ghm15:thm4.1.lower#positive-prob
REASON: Peres-Moerters Thm 4.27
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:ghm15:lower-zero-one-conclusion
KIND: proof-region
SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#lower-proof@L1449-L1450
DISPOSITION: NODE ghm15:lem4.2, ghm15:thm4.1.lower#conclude, ghm15:thm4.1.lower
REASON: positive probability upgraded to 1 and sup over d, b
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:ghm15:sec5-dimH-proof
KIND: heading
SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#sec-dimH@L1451-L1457
DISPOSITION: EXCLUDED
REASON: GHM section 5 proof of its Thm 1.2; not in the corpus slice, feeds no current root
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:hmp10:prop2.1
KIND: proposition
SOURCE: source/secondary/0902.3842/tex/aop498.tex#prop-holder@L626-L641
DISPOSITION: NODE hmp10:prop2.1
REASON: Holder modulus of the zero-boundary circle-average process
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:hmp10:prop2.1-proof
KIND: proof-region
SOURCE: source/secondary/0902.3842/tex/aop498.tex#prop-holder-proof@L643-L725
DISPOSITION: NODE hmp10:prop2.1#moment-bound, hmp10:lemA.4
REASON: covariance estimate, moments, then modified KC
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:hmp10:lemA.4
KIND: lemma
SOURCE: source/secondary/0902.3842/tex/aop498.tex#lem-kolm_centsov@L2143-L2169
DISPOSITION: NODE hmp10:lemA.4
REASON: modified Kolmogorov-Centsov lemma
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:hmp10:lemA.4-proof
KIND: proof-region
SOURCE: source/secondary/0902.3842/tex/aop498.tex#lem-kolm_centsov-proof@L2176-L2259
DISPOSITION: NODE hmp10:lemA.4#chaining
REASON: dyadic chaining with scale-dependent counts
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:hmp10:lem3.1-upper
KIND: lemma
SOURCE: source/secondary/0902.3842/tex/aop498.tex#lem-upper-bound@L869-L975
DISPOSITION: EXCLUDED
REASON: upper bound for the HMP thick-point dimension; GHM upper bound is EXCLUDED (AUTO-17); feeds no root
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:hmp10:prop-thick-bm
KIND: proposition
SOURCE: source/secondary/0902.3842/tex/aop498.tex#prop-thick-bm@L795-L815
DISPOSITION: EXCLUDED
REASON: Brownian-motion representation of thick points; thick points are defined through circle averages here; feeds no root
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:hmp10:prop-markov
KIND: proposition
SOURCE: source/secondary/0902.3842/tex/aop498.tex#prop-markov@L839-L848
DISPOSITION: NODE hmp10:lem3.3#annulus-indep
REASON: Markov property and independence of Brownian increments over disjoint annuli
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:hmp10:lem3.2
KIND: lemma
SOURCE: source/secondary/0902.3842/tex/aop498.tex#lem-perfect-subset-thick@L1025-L1027
DISPOSITION: NODE hmp10:lem3.2
REASON: perfect points are thick points
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:hmp10:lem3.2-proof
KIND: proof-region
SOURCE: source/secondary/0902.3842/tex/aop498.tex#lem-perfect-subset-thick-proof@L1029-L1053
DISPOSITION: NODE hmp10:lem3.2
REASON: summation o(t) and continuity in z
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:hmp10:lem3.3
KIND: lemma
SOURCE: source/secondary/0902.3842/tex/aop498.tex#lem-two-point@L1059-L1070
DISPOSITION: NODE hmp10:lem3.3
REASON: two-point estimate
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:hmp10:lem3.3-proof
KIND: proof-region
SOURCE: source/secondary/0902.3842/tex/aop498.tex#lem-two-point-proof@L1072-L1133
DISPOSITION: NODE hmp10:lem3.3, hmp10:lem3.3#annulus-indep
REASON: dropping events, independent families, multiplying back
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:hmp10:lem3.4
KIND: lemma
SOURCE: source/secondary/0902.3842/tex/aop498.tex#lem-lower-bound@L1137-L1144
DISPOSITION: NODE hmp10:lem3.4
REASON: weak-limit half only (positive probability of finite-energy measure on P(a))
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:hmp10:lem3.4-proof-weaklimit
KIND: proof-region
SOURCE: source/secondary/0902.3842/tex/aop498.tex#lem-lower-bound-proof@L1146-L1211
DISPOSITION: NODE hmp10:lem3.4
REASON: moment computations feeding G_n, Paley-Zygmund, compactness, support on P(a)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:hmp10:lem3.4-infinite-a0
KIND: proof-region
SOURCE: source/secondary/0902.3842/tex/aop498.tex#lem-lower-bound-proof@L1212-L1260
DISPOSITION: EXCLUDED
REASON: infinite Hausdorff measure via infinite divisibility and the a=0 Fubini case: not consumed (only dim >= b)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:hmp10:conformal-invariance
KIND: heading
SOURCE: source/secondary/0902.3842/tex/aop498.tex#sec-conformal@L1263-L1944
DISPOSITION: EXCLUDED
REASON: conformal invariance of thick points; feeds no root
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:hmp10:thm1-intro
KIND: heading
SOURCE: source/secondary/0902.3842/tex/aop498.tex#sec-intro@L123-L451
DISPOSITION: EXCLUDED
REASON: introduction and main theorems of HMP (thick-point dimension on zero-boundary domains); feeds no root except via the nodes above
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:hmp10:lemA.1-2
KIND: lemma
SOURCE: source/secondary/0902.3842/tex/aop498.tex#lem-sine-sum@L1945-L2031
DISPOSITION: EXCLUDED
REASON: Gaussian estimates for the conformal-invariance proof; feeds no root
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:hmp10:lemA.3
KIND: lemma
SOURCE: source/secondary/0902.3842/tex/aop498.tex#lem-bm_bound@L2033-L2045
DISPOSITION: NODE hmp10:lemA.3
REASON: BM tube with drift
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:hmp10:lemA.3-proof
KIND: proof-region
SOURCE: source/secondary/0902.3842/tex/aop498.tex#lem-bm_bound-proof@L2047-L2069
DISPOSITION: NODE hmp10:lemA.3#girsanov, hmp10:lemA.3#tube-constant
REASON: Girsanov and scaling
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:hmp10:lemA.5
KIND: lemma
SOURCE: source/secondary/0902.3842/tex/aop498.tex#lem-norm_asymp@L2071-L2086
DISPOSITION: EXCLUDED
REASON: Gaussian tail asymptotics used in conformal invariance; feeds no root
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:hmp10:appendix-area-distortion
KIND: lemma
SOURCE: source/secondary/0902.3842/tex/aop498.tex#lem-conf_area_error@L2088-L2140
DISPOSITION: EXCLUDED
REASON: area distortion under conformal maps; feeds no root
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:dfg19:thm1.7-holder
KIND: theorem
SOURCE: source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#thm-optimal-holder@L453-L458
DISPOSITION: NODE dfg19:thm1.7.holder
REASON: positive (Holder) halves of Thm 1.7
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:dfg19:thm1.7-sharpness
KIND: claim
SOURCE: source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#lem-no-holder@L2395-L2397
DISPOSITION: EXCLUDED
REASON: sharpness (no Holder exponent above xi(Q-2), resp. 1/(xi(Q+2))): AUTO and spec section 7; not consumed
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:dfg19:lem-no-holder-proof
KIND: proof-region
SOURCE: source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#lem-no-holder@L2398-L2420
DISPOSITION: EXCLUDED
REASON: proof of sharpness via alpha-LQG measure; not consumed
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:dfg19:thm1.7-values
KIND: claim
SOURCE: source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#thm-optimal-holder@L459-L464
DISPOSITION: EXCLUDED
REASON: numerical values for gamma = sqrt(8/3); the values are arithmetic checked by slice A in Cor 1.10; feeds no node here
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:dfg19:thm1.7-intuition
KIND: heading
SOURCE: source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#thm-optimal-holder@L466-L470
DISPOSITION: EXCLUDED
REASON: heuristic discussion of thick points; exposition
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:dfg19:prop3.18
KIND: proposition
SOURCE: source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#prop-holder-uniform@L2247-L2253
DISPOSITION: NODE ext:dfg19-prop3.18, dfg19:thm1.7.holder#apply-prop3.18
REASON: cited external input (base) and its instantiation (premises K, chi, chi', r = 1)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:dfg19:prop3.18-proof
KIND: proof-region
SOURCE: source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#prop-holder-uniform@L2255-L2386
DISPOSITION: NODE ext:dfg19-prop3.18
REASON: proved in DFG+19 from Lemmas 3.20 and 3.22; entire proof is part of the cited external
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:dfg19:lem3.20-3.22
KIND: lemma
SOURCE: source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#lem-holder-upper@L2317-L2382
DISPOSITION: NODE ext:dfg19-prop3.18
REASON: upper and inverse halves used inside Prop 3.18; subsumed by the external
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:dfg19:thm1.5
KIND: theorem
SOURCE: source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#thm-metric-scaling@L429-L436
DISPOSITION: NODE ext:dfg19-thm1.5
REASON: scaling constants c_r = r^(xi Q); external
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:dfg19:thm1.7-assembly
KIND: proof-region
SOURCE: source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#prop-holder-uniform@L2391-L2391
DISPOSITION: NODE dfg19:thm1.7.holder#borel-cantelli, dfg19:thm1.7.holder#countable-intersection, dfg19:thm1.7.holder#global-const, dfg19:thm1.7.holder#metric-to-euclid, dfg19:thm1.7.holder#reduce-normalized
REASON: DFG+19 combines Prop 3.18 with Borel-Cantelli implicitly; steps from S2 section 5.5
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:hmp10:def-perfect
KIND: definition
SOURCE: source/secondary/0902.3842/tex/aop498.tex#lower-bound-setup@L975-L1022
DISPOSITION: NODE ghm15:def-perfect
REASON: HMP perfect-point definitions (s_n, t_n, E_m, F_m, E^n(z), C_n(a), P(a)) in HMP normalisation sqrt(2a) = alpha; modelled once by ghm15:def-perfect (the GHM restatement); gamma_n and s_n at L1054-L1058 are used in hmp10:lem3.3
COVERAGE_STATUS: REVIEWED
EXTRACTOR: reviewer-E/sonnet
REVIEWER: reviewer-global/sonnet

ITEM: inv:ghm15:alpha-zero-branch
KIND: claim
SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#sec-thick-lower@L1345-L1345
DISPOSITION: NODE hmp10:lemA.3#alpha-zero
REASON: GHM says "Fix alpha > 0"; the alpha = 0 branch needed by Thm 1.5 (S3-P8) has no source text; the tube bound replaces the drifted bound (SOURCE_GAP S3-P8)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: reviewer-E/sonnet
REVIEWER: reviewer-global/sonnet

ITEM: inv:orch:ext:standard-hausdorff-measure
KIND: citation
SOURCE: external:standard#hausdorff-measure
DISPOSITION: NODE ext:standard-hausdorff-measure
REASON: external input invoked by a consumer proof: Hausdorff measure and dimension basics (monotonicity, countable stability, dimension via measure)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/opus-5.5/session-ffa92d9a
REVIEWER: reviewer-global/sonnet

ITEM: inv:orch:ext:standard-holder-dim
KIND: citation
SOURCE: external:standard#holder-dim
DISPOSITION: NODE ext:standard-holder-dim
REASON: external input invoked by a consumer proof: Hoelder/Lipschitz maps and Hausdorff dimension
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/opus-5.5/session-ffa92d9a
REVIEWER: reviewer-global/sonnet

ITEM: inv:orch:ext:base-gff-existence
KIND: citation
SOURCE: external:base#gff-existence
DISPOSITION: NODE ext:base-gff-existence
REASON: external input invoked by a consumer proof: Existence of a whole-plane GFF on a probability space (base library)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/opus-5.5/session-ffa92d9a
REVIEWER: reviewer-global/sonnet

ITEM: inv:orch:ext:base-circleavg-version
KIND: citation
SOURCE: external:base#circleavg-version
DISPOSITION: NODE ext:base-circleavg-version
REASON: external input invoked by a consumer proof: Jointly continuous circle-average version of a whole-plane GFF (base library, Kolmogorov-Centsov)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/opus-5.5/session-ffa92d9a
REVIEWER: reviewer-global/sonnet

ITEM: inv:orch:aux:nonvacuity
KIND: claim
SOURCE: source/paper.txt#thm1.3@L284-L285
DISPOSITION: NODE aux:nonvacuity
REASON: non-source root (AUTO-3 / non-vacuity): Non-vacuity: hypotheses of the anchors are jointly satisfiable for every gamma in (0,2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/opus-5.5/session-ffa92d9a
REVIEWER: reviewer-global/sonnet

ITEM: inv:orch:ext:standard-gaussian-tail
KIND: citation
SOURCE: external:standard#gaussian-tail
DISPOSITION: NODE ext:standard-gaussian-tail
REASON: external input invoked by a consumer proof: Standard Gaussian tail bound
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/opus-5.5/session-ffa92d9a
REVIEWER: reviewer-global/sonnet

ITEM: inv:orch:ext:standard-borel-cantelli
KIND: citation
SOURCE: external:standard#borel-cantelli
DISPOSITION: NODE ext:standard-borel-cantelli
REASON: external input invoked by a consumer proof: Borel-Cantelli lemma
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/opus-5.5/session-ffa92d9a
REVIEWER: reviewer-global/sonnet

ITEM: inv:orch:ext:standard-frostman-borel
KIND: citation
SOURCE: external:standard#frostman-borel-davies
DISPOSITION: NODE ext:standard-frostman-borel
REASON: external input invoked by a consumer proof: Frostman lemma for Borel sets with Davies capacitability (compact subset of positive Hausdorff measure and a Frostman measure on it)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/opus-5.5/session-ffa92d9a
REVIEWER: reviewer-global/sonnet

ITEM: inv:orch:ext:standard-mass-distribution
KIND: citation
SOURCE: external:standard#mass-distribution
DISPOSITION: NODE ext:standard-mass-distribution
REASON: external input invoked by a consumer proof: Mass distribution principle
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/opus-5.5/session-ffa92d9a
REVIEWER: reviewer-global/sonnet

ITEM: inv:orch:ext:standard-paley-zygmund
KIND: citation
SOURCE: external:standard#paley-zygmund
DISPOSITION: NODE ext:standard-paley-zygmund
REASON: external input invoked by a consumer proof: Paley-Zygmund inequality
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/opus-5.5/session-ffa92d9a
REVIEWER: reviewer-global/sonnet

ITEM: inv:orch:ext:standard-prokhorov
KIND: citation
SOURCE: external:standard#prokhorov-portmanteau
DISPOSITION: NODE ext:standard-prokhorov
REASON: external input invoked by a consumer proof: Prokhorov theorem and Portmanteau theorem (tightness, weak compactness, lower semicontinuity)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/opus-5.5/session-ffa92d9a
REVIEWER: reviewer-global/sonnet

ITEM: inv:orch:ext:standard-hewitt-savage
KIND: citation
SOURCE: external:standard#hewitt-savage
DISPOSITION: NODE ext:standard-hewitt-savage
REASON: external input invoked by a consumer proof: Hewitt-Savage zero-one law
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/opus-5.5/session-ffa92d9a
REVIEWER: reviewer-global/sonnet

ITEM: inv:orch:ext:base-zero-one-ratshift
KIND: citation
SOURCE: external:base#ZeroOneCM.ratShift
DISPOSITION: NODE ext:base-zero-one-ratshift
REASON: external input invoked by a consumer proof: Cameron-Martin zero-one law for centred Gaussian processes under rational shifts (base)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/opus-5.5/session-ffa92d9a
REVIEWER: reviewer-global/sonnet

ITEM: inv:orch:ext:standard-bm-tube
KIND: citation
SOURCE: external:standard#bm-tube
DISPOSITION: NODE ext:standard-bm-tube
REASON: external input invoked by a consumer proof: Positivity of Brownian motion tube and cone probabilities (support theorem)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/opus-5.5/session-ffa92d9a
REVIEWER: reviewer-global/sonnet

ITEM: inv:orch:ext:standard-girsanov-cm
KIND: citation
SOURCE: external:standard#girsanov-cameron-martin
DISPOSITION: NODE ext:standard-girsanov-cm
REASON: external input invoked by a consumer proof: Girsanov / Cameron-Martin theorem for Brownian motion with drift
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/opus-5.5/session-ffa92d9a
REVIEWER: reviewer-global/sonnet

ITEM: inv:orch:ext:ds11-circleavg-bm
KIND: citation
SOURCE: external:DS11#sec3.1-bm
DISPOSITION: NODE ext:ds11-circleavg-bm
REASON: external input invoked by a consumer proof: [DS11, Section 3.1]: t -> h_{e^-t}(z) - h_1(z) is a standard linear Brownian motion (continuous version)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/opus-5.5/session-ffa92d9a
REVIEWER: reviewer-global/sonnet

ITEM: inv:orch:ext:ds11-circleavg-cov
KIND: citation
SOURCE: external:DS11#sec3.1-covariance
DISPOSITION: NODE ext:ds11-circleavg-cov
REASON: external input invoked by a consumer proof: [DS11, Section 3.1]: covariance of circle averages Cov(h_r(z),h_s(w)) = -log max(r,s,abs(z-w)) (+ normalisation constant)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/opus-5.5/session-ffa92d9a
REVIEWER: reviewer-global/sonnet

ITEM: inv:orch:ext:standard-gaussian-moments
KIND: citation
SOURCE: external:standard#gaussian-moments
DISPOSITION: NODE ext:standard-gaussian-moments
REASON: external input invoked by a consumer proof: Absolute moments of a centred Gaussian: E abs(N(0,s^2))^alpha = c_alpha s^alpha
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/opus-5.5/session-ffa92d9a
REVIEWER: reviewer-global/sonnet

ITEM: inv:orch:ext:ig1-prop3.2
KIND: citation
SOURCE: external:MS16-ig1#prop3.2
DISPOSITION: NODE ext:ig1-prop3.2
REASON: external input invoked by a consumer proof: [IG1, Proposition 3.2]: mutual absolute continuity of whole-plane and zero-boundary GFF restricted to a smaller ball
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/opus-5.5/session-ffa92d9a
REVIEWER: reviewer-global/sonnet

ITEM: inv:orch:ext:ds11-wpgff-affine-invariance
KIND: citation
SOURCE: external:DS11#wpgff-affine-invariance
DISPOSITION: NODE ext:ds11-wpgff-affine-invariance
REASON: external input invoked by a consumer proof: Translation and scale invariance of the whole-plane GFF modulo additive constants
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/opus-5.5/session-ffa92d9a
REVIEWER: reviewer-global/sonnet

ITEM: inv:orch:ext:ds11-circleavg-cov-zero-boundary
KIND: citation
SOURCE: external:DS08#prop3.1-discussion-covariance
DISPOSITION: NODE ext:ds11-circleavg-cov-zero-boundary
REASON: external input invoked by a consumer proof: zero-boundary GFF circle-average covariance (added by reviewer-E, F2b)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/opus-5.5/session-ffa92d9a
REVIEWER: reviewer-global/sonnet

ITEM: inv:orch:ext:standard-bm-slln
KIND: citation
SOURCE: external:standard#bm-slln
DISPOSITION: NODE ext:standard-bm-slln
REASON: external input invoked by a consumer proof: strong law of large numbers for Brownian motion (added by reviewer-E, F17b)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/opus-5.5/session-ffa92d9a
REVIEWER: reviewer-global/sonnet
