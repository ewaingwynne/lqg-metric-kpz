# Slice A topology review (reviewer-A/sonnet)

SCOPE: slice A, paper §1.2-§1.4, source/paper.txt L200-L569 (EXTRACTOR extractor-A/sonnet). Spec: graph/EXTRACTION_SPEC.md; brief: graph/REVIEWER_BRIEF.md.
SPANS RE-READ: paper.txt L200-L569 in full (incl. footnotes 4 and 5, L557-L561); ERRATA.md R1-R7, AUTO-1..19; review/source-audit/S1.md (Cor 1.6/1.7/1.10/1.11, Remark 1.9, G12-G14, Q5-Q8); S2.md P5/P6; the statements (only) of the 20 frozen anchor/definition files owned by A and graph/anchor-table.md (all FROZEN_* fields and CONTRACT fields of the 20 A-owned anchors verified identical to the table; non-anchor nodes carry '-'); cross-slice records read as context: thm:1.4#lower-dgamma-bound (+reduction, content-to-dim), thm:1.4#proof, red:normalize, dfg19:thm1.7.holder, ghm15:thm4.1.lower, thm:1.5#proof, thm:1.8.*#proof.
MECHANICAL CHECKS (whole merged graph, run over DEPS/EDGE): all DEPS of A nodes resolve; DEPS and EDGE sets agree on every A node; no cycle anywhere; no ROUTES in slice A; TOPOLOGY_STATUS/REVIEWER/LEAN fields uniform; every A inventory id (graph/inventory.json) has a coverage item.
WRITER CHANGES CHECKED: asm:setting is a leaf (OK; consumers list def:1.1 and eq:1.5 where used); cor:1.6#select-root re-pointed to thm:1.4#lower-dgamma-bound (the node exists and is bounded-X/normalized only: see F1); copied STATEMENT/PROOF locators checked (three R2 anchors need a better PROOF_SOURCE: F9-F11; step nodes and steps/non-source roots with statement = proof locator are acceptable).

TALLY: nodes 56 = 42 PASS + 14 FAIL; coverage items 77 = 76 PASS + 1 FAIL; 3 new coverage items proposed (F16-F18); 0 missing nodes.

NON-FAILING NOTES FOR THE WRITER
- cor:1.7 does not depend on ghm15:thm4.1.lower although EXTRACTION_SPEC section 9 says Cor 1.7 consumes (1.11) with X = C. The paper's L372-L375 argument and S1 section 3 use only Cor 1.6 and (1.12) at X = C, alpha = gamma; (1.11) enters only inside thm:1.5#proof-lower. I agree with the extractor (a direct edge would be merely transitive); the spec sentence should be read as satisfied transitively.
- Mathematical spot checks passed: alpha* in [0,gamma]; alpha*/xi solves the KPZ quadratic; the (4+sqrt15)/6 and (3+2 sqrt2)/3 evaluations; 2 < 2/(xi Q) = 12/5 at gamma = sqrt(8/3); radicand 4-2Q xi s+xi^2 s^2 > 0 for all s (discriminant 4(Q^2 xi^2-4) < 0); all anchor statement fields match the Lean statements (quantifier order, a.s. scopes, R2/R3/R7 forms).
- Dependencies on the DFG+19 Holder theorem and the R2 reductions are free of cycles (rem:1.9 -> dfg19 only; aux:dimQ-finite -> rem:1.9; thm:1.4.det/thm:1.5.det -> aux:dimQ-finite).

## 1. Node verdicts

PASS def:1.1
PASS ext:dzz18-dgamma
PASS ext:dg18-dgamma
PASS eq:1.5
PASS asm:setting
PASS par:gamma-facts
FAIL ext:standard-hausdorff-measure: conclusion lacks dim_H of an interval (used by cor:1.10#rect-dim) (F5)
FAIL ext:standard-holder-dim: hypothesis a in (0,1] is unnecessary and blocks use with exponents >1 (F6)
PASS ext:base-gff-existence
PASS ext:base-circleavg-version
PASS ext:gm19c-thm1.2
PASS eq:1.8
PASS aux:ballcontent
PASS def:dimQ
PASS def:thickPts
PASS aux:circleAvgVersion#add-continuous
PASS aux:circleAvgVersion
PASS aux:version-unique
PASS aux:nonvacuity
PASS thm:1.3#reexport
PASS thm:1.3
PASS aux:dimQ-finite
PASS thm:1.4#indep-reduce
PASS thm:1.4.det
FAIL thm:1.4.indep: PROOF_SOURCE copied from statement; the R2 equivalence text is L317-L321 (F9)
PASS thm:1.5#indep-reduce
PASS thm:1.5.det
FAIL thm:1.5.indep: PROOF_SOURCE copied from statement; R2 text is L317-L321 (F10)
FAIL cor:1.6#alpha-star: omitted algebra not tagged SOURCE_GAP (S1-G14) (F12)
FAIL cor:1.6#select-root: missing bridge from the bounded/normalized a-priori bound to arbitrary Borel X and GFF-plus-continuous h; asm:setting not listed (F1)
PASS cor:1.6.det
PASS cor:1.6#indep-reduce
FAIL cor:1.6.indep: PROOF_SOURCE copied from statement; R2 text is L317-L321 (F11)
FAIL cor:1.7#apply-1.6: omitted algebra not tagged SOURCE_GAP (S1-G14) (F13)
FAIL cor:1.7#value-d: edge to cor:1.7#apply-1.6 unnecessary (conclusion is about T^gamma only; cor:1.7 consumes both); EDGE text has wrong Q-gamma (F2)
PASS cor:1.7
PASS thm:1.8.quantum
PASS thm:1.8.euclid
FAIL rem:1.9#exponents-countable: EDGE to par:gamma-facts claims exponents in (0,1], which par:gamma-facts does not give and is not needed (F7)
PASS rem:1.9#upper
PASS rem:1.9#lower
PASS rem:1.9
PASS eq:1.15#h-monotone
PASS cor:1.10#image-borel
FAIL cor:1.10#rect-dim: needs dim_H of an interval <= 1 (ext:standard-hausdorff-measure); gap G13 not tagged SOURCE_GAP (F4)
PASS cor:1.10#apply-1.15
PASS cor:1.10.rectifiable
PASS cor:1.10#geodesic-rectifiable
PASS cor:1.10.geodesic
PASS par:sqrt83-values
FAIL cor:1.10#sqrt83-arith: unnecessary dep on cor:1.10.rectifiable (pure arithmetic); missing SOURCE_GAP tag (F3)
PASS cor:1.10.sqrt83
PASS cor:1.11#boundary-borel
PASS cor:1.11#apply-1.15
FAIL cor:1.11#arith: omitted arithmetic not tagged SOURCE_GAP (S1-G14) (F14)
FAIL cor:1.11: statement uses Euclidean dimension but aux:ballcontent not listed (siblings cor:1.10.* list it) (F8)

## 2. Coverage verdicts

PASS inv:heading:L200
PASS inv:cite:L201:GM19c
PASS inv:cite:L206:GM19b
PASS inv:cite:L206:GM19c
PASS inv:definition:1.1
PASS inv:eq:1.4
PASS inv:eq:1.5
PASS inv:cite:L242:DG18
PASS inv:cite:L246:DDDF19
PASS inv:cite:L246:DG16
PASS inv:definition:1.2
PASS inv:eq:1.6
PASS inv:eq:1.7
PASS inv:cite:L282:DDDF19
PASS inv:theorem:1.3
PASS inv:cite:L286:GM19c
PASS inv:cite:L290:GM19c
PASS inv:cite:L293:GM19b
PASS inv:heading:L302
PASS inv:eq:1.8
PASS inv:theorem:1.4
PASS inv:eq:1.9
PASS inv:cite:L332:MS15
PASS inv:cite:L334:MS16a
PASS inv:cite:L337:DS11
PASS inv:cite:L340:HMP10
PASS inv:eq:1.10
PASS inv:cite:L345:GHM15
PASS inv:eq:1.11
PASS inv:theorem:1.5
PASS inv:eq:1.12
PASS inv:corollary:1.6
PASS inv:eq:1.13
PASS inv:corollary:1.7
PASS inv:cite:L379:GHM15
PASS inv:figure:1
PASS inv:cite:L397:Kah85
PASS inv:cite:L398:DS11
PASS inv:cite:L402:MS16d
PASS inv:theorem:1.8
PASS inv:eq:1.14
PASS inv:eq:1.15
PASS inv:cite:L449:HMP10
PASS inv:cite:L463:Aru15
PASS inv:cite:L465:MS16c
PASS inv:cite:L467:Aru15
PASS inv:cite:L468:Aru15
PASS inv:remark:1.9
PASS inv:eq:1.16
PASS inv:cite:L487:MQ18
PASS inv:corollary:1.10
PASS inv:eq:1.17
PASS inv:proof:L497
PASS inv:cite:L501:GP19
PASS inv:cite:L503:GP19
PASS inv:cite:L511:DG18
PASS inv:cite:L520:MS15
PASS inv:cite:L520:Bet15
PASS inv:corollary:1.11
PASS inv:remark:1.12
PASS inv:cite:L529:Gwy19
PASS inv:cite:L532:Gwy19
PASS inv:cite:L539:MS16d
PASS inv:heading:L545
PASS inv:cite:L548:GHM15
FAIL inv:cite:L558:Bet15: reason says 'outline and notation' but this is footnote 5, the support for the R3 hypothesis of cor:1.11 (F15)
PASS inv:L303:dimension-defs
PASS inv:L317:random-independent-X
PASS inv:L329:kpz-matching
PASS inv:L336:circleavg-notation
PASS inv:L372:cor1.7-proof
PASS inv:L448:optimality-claims
PASS inv:L481:strictness
PASS inv:L485:geodesic-motivation
PASS inv:L503:sqrt83-value
PASS inv:L513:ball-boundary-bound
PASS inv:L546:outline

## 3. Fixes

### F1 cor:1.6#select-root

The a-priori bound `thm:1.4#lower-dgamma-bound` is for bounded deterministic X and a normalized field; cor:1.6.det needs it for every deterministic Borel X and a GFF plus continuous function. The passage is the `red:normalize` reduction (countable stability over X intersect B_n, Weyl scaling) plus countable stability; list them. Keep the existing three EDGE lines and add the following.

```
DEPS: thm:1.4#lower-dgamma-bound, red:normalize, ext:standard-hausdorff-measure, asm:setting, par:gamma-facts, cor:1.6#alpha-star
EDGE: thm:1.4#lower-dgamma-bound | source/paper.txt#cor1.6@L365-L370 | a.s. dim^gamma_H X<=d_gamma for bounded deterministic X with normalized h (the a-priori bound of the proof of Thm 1.4)
EDGE: red:normalize | source/paper.txt#cor1.6@L365-L370 | transfer of the bound from bounded X and normalized h to arbitrary Borel X and h = GFF plus continuous function
EDGE: ext:standard-hausdorff-measure | source/paper.txt#cor1.6@L365-L370 | countable stability: dim^gamma_H X = sup_n dim^gamma_H (X cap B_n(0)) <= d_gamma
EDGE: asm:setting | source/paper.txt#cor1.6@L365-L370 | setting
EDGE: par:gamma-facts | source/paper.txt#cor1.6@L367-L370 | d_gamma=gamma/xi<Q/xi because gamma<2<Q
EDGE: cor:1.6#alpha-star | source/paper.txt#cor1.6@L367-L370 | the two roots are alpha*/xi and (2Q-alpha*)/xi
NOTE: SOURCE_GAP: S1-section-3 / S2-P6 (the paper calls Cor 1.6 immediate from Thms 1.4 and 1.5, but (1.9) determines s = dim^gamma_H X only up to two roots; the a.s. bound s<=d_gamma for arbitrary Borel X cannot come from Cor 1.7, which is circular, so it comes from the a-priori bound thm:1.4#lower-dgamma-bound (slice C, AUTO-11, bounded normalized case) extended by red:normalize and countable stability).
```

### F2 cor:1.7#value-d

Delete the EDGE line(s) to `cor:1.7#apply-1.6` (the conclusion is only dim^gamma T^gamma = d_gamma; cor:1.7 already lists both steps). Also correct the par:gamma-facts EDGE text: Q-gamma = (4-gamma^2)/(2*gamma), not 2*(4-gamma^2)/(2*gamma).

```
DEPS: thm:1.5.det, par:gamma-facts
EDGE: thm:1.5.det | source/paper.txt#cor1.7@L372-L375 | (1.12) with X=C and alpha=gamma
EDGE: par:gamma-facts | source/paper.txt#cor1.7@L372-L375 | Q-gamma=(4-gamma^2)/(2*gamma)>0 and (2-gamma^2/2)*2*gamma/(4-gamma^2)=gamma
NOTE: SOURCE_GAP: S1-G14 (closed-form evaluation of (1.12) at X=C, alpha=gamma, not displayed in the paper; checked in S1 section 3). EXTRACTION_SPEC lists (1.11) with X=C as an input of Cor 1.7; the paper's argument (L372-L375) uses only Cor 1.6 and (1.12), so no edge to ghm15:thm4.1.lower is added (it is below thm:1.5.det).
```

### F3 cor:1.10#sqrt83-arith

Delete the EDGE line(s) to `cor:1.10.rectifiable` (the node is arithmetic on par:sqrt83-values; cor:1.10.sqrt83 already consumes cor:1.10.rectifiable directly).

```
DEPS: par:sqrt83-values
EDGE: par:sqrt83-values | source/paper.txt#cor1.10@L503-L506 | the parameter values xi=1/sqrt6, Q=5/sqrt6 substituted into xi*(Q-xi+sqrt(xi^2-2*Q*xi+4))
NOTE: SOURCE_GAP: S1-G14 (arithmetic (4+sqrt15)/6 stated at L504-L506 without display; checked in S1 section 3). Overlaps the pre-marked exposition range L503-L512 only for the frozen range L503-L506.
```

### F4 cor:1.10#rect-dim

```
DEPS: def:1.1, def:dimQ, ext:standard-holder-dim, ext:standard-hausdorff-measure, asm:setting
EDGE: def:1.1 | source/paper.txt#cor1.10@L497-L498 | D_h-length of a curve and D_h-rectifiable
EDGE: def:dimQ | source/paper.txt#cor1.10@L497-L498 | dimension in the metric space (X,D_h)
EDGE: ext:standard-holder-dim | source/paper.txt#cor1.10@L497-L498 | Lipschitz images do not raise dimension
EDGE: ext:standard-hausdorff-measure | source/paper.txt#cor1.10@L497-L498 | the Euclidean dimension of the parameter interval [0,len] is <= 1
EDGE: asm:setting | source/paper.txt#cor1.10@L497-L498 | D_h a length-type metric with finite values
NOTE: SOURCE_GAP: S1-G13 (the paper's one-line proof asserts that the D_h-Hausdorff dimension of a rectifiable curve 'is 1'; the arc-length reparametrization as a 1-Lipschitz surjection [0,len] -> image and the Lipschitz-image dimension bound are made explicit here; only <=1 is needed, constant paths have dimension 0).
```

### F5 ext:standard-hausdorff-measure

```
SOURCE_CONCLUSION: H^Delta is an outer measure; dimension is monotone and countably stable; dim_H X = inf{Delta : H^Delta(X)=0}; dim_H C = 2; dim_H of an interval of R is 1 (<=1 suffices)
```

### F6 ext:standard-holder-dim

The Holder-image bound holds for every exponent a > 0 (Mathlib `HolderOnWith.dimH_image_le`); the restriction to (0,1] is unnecessary and would exclude exponents 1/(xi(Q+2)) > 1 if that occurs.

```
SOURCE_HYPOTHESES: f:(X,d)->(Y,d') locally Hoelder with exponent a>0 on a set A
SOURCE_CONCLUSION: dim_H f(A) <= dim_H A / a (local version via countable stability)
```

### F7 rem:1.9#exponents-countable

DEPS unchanged; replace only the par:gamma-facts EDGE text.

```
EDGE: par:gamma-facts | source/paper.txt#rem1.9@L471-L477 | xi(Q-2)>0 and 1/(xi(Q+2))>0, so the exponent ranges are nonempty (no restriction to exponents <=1 is needed, see ext:standard-holder-dim)
```

### F8 cor:1.11

```
DEPS: asm:setting, def:dimQ, aux:ballcontent, cor:1.11#apply-1.15, cor:1.11#arith
EDGE: asm:setting | source/paper.txt#cor1.11@L523-L527 | setting at gamma=sqrt(8/3)
EDGE: def:dimQ | source/paper.txt#cor1.11@L520-L527 | quantum dimension of the boundary
EDGE: aux:ballcontent | source/paper.txt#cor1.11@L523-L527 | Euclidean dimension of the boundary via dimH (AUTO-2)
EDGE: cor:1.11#apply-1.15 | source/paper.txt#cor1.11@L520-L527 | Theorem 1.8 bound
EDGE: cor:1.11#arith | source/paper.txt#cor1.11@L523-L527 | value h(2)
```

### F9 thm:1.4.indep

```
PROOF_SOURCE: source/paper.txt#L317@L317-L321
```

### F10 thm:1.5.indep

```
PROOF_SOURCE: source/paper.txt#L317@L317-L321
```

### F11 cor:1.6.indep

```
PROOF_SOURCE: source/paper.txt#L317@L317-L321
```

### F12 cor:1.6#alpha-star

```
NOTE: SOURCE_GAP: S1-G14 (the paper calls Cor 1.6 an 'immediate corollary' and does not display this algebra: radicand Q^2-2x >= Q^2-4 >= 0, alpha* in [0,gamma], x-alpha*^2/2 = alpha*(Q-alpha*) >= 0 so the max is inactive, alpha*/xi solves the KPZ quadratic). Closed-form check in S1 section 3 (Cor 1.6).
```

### F13 cor:1.7#apply-1.6

```
NOTE: SOURCE_GAP: S1-G14 (the paper's one-line argument at L372-L374 leaves undisplayed that alpha*(2)=Q-sqrt(Q^2-4)=Q-(2/gamma-gamma/2)=gamma, using gamma<2); checked in S1 section 3.
```

### F14 cor:1.11#arith

```
NOTE: SOURCE_GAP: S1-G14 (the value (3+2 sqrt2)/3 is stated at L528 without display; arithmetic checked in S1 section 3; the Mathematica comment at tex:L527 uses the inverse form and is consistent).
```

### F15 inv:cite:L558:Bet15

```
ITEM: inv:cite:L558:Bet15
KIND: citation
SOURCE: source/paper.txt#cite-L558-Bet15@L558-L558
DISPOSITION: EXCLUDED
REASON: footnote 5 (L557-L561): [Bet15, Theorem 3] gives quantum dimension 2 w.r.t. the internal metric, hence at most 2 w.r.t. D_h; by R3 its consequence is a hypothesis of cor:1.11 (dim^gamma of the boundary <= 2), not a node
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
```

### F16 new inv:L557:footnote-5

```
ITEM: inv:L557:footnote-5
KIND: footnote
SOURCE: source/paper.txt#L557@L557-L561
DISPOSITION: EXCLUDED
REASON: footnote 5 to Cor 1.11 (internal-metric quantum dimension 2 implies dimension at most 2 w.r.t. D_h; lower bound unwritten): by R3 this is the hypothesis dim^gamma(boundary) <= 2 of cor:1.11, not a node; the pre-marked range L545-L569 does not cover it as an outline item
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
```

### F17 new inv:L553:notation

```
ITEM: inv:L553:notation
KIND: paragraph
SOURCE: source/paper.txt#L553@L553-L556
DISPOSITION: EXCLUDED
REASON: Section 1.4 basic notation (N, discrete intervals, O and o, neighbourhoods B_r(X), L565-L567); notation is tracked in CONVENTIONS (pre-marked L545-L569); no proof depends on it as a claim
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
```

### F18 new inv:L295:constant-choice

```
ITEM: inv:L295:constant-choice
KIND: paragraph
SOURCE: source/paper.txt#L295@L295-L301
DISPOSITION: EXCLUDED
REASON: the gamma-LQG metric is fixed only up to a deterministic multiplicative constant, chosen arbitrarily; 'the choice will not play any role'. Covered by asm:setting (D is any strong gamma-LQG metric) and by the constant quantifier of thm:1.3; no proof uses a normalization
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
```
