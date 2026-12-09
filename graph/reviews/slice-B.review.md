# Slice B topology review (reviewer-B/sonnet)

Reviewer: reviewer-B/sonnet. Scope: paper §2, source/paper.txt L570-L1003 (re-read in full), plus TeX
source/arxiv-src/metric-kpz-final.tex for (2.3), Lemma 2.3, (2.21)-(2.22) and the L848-L862 lattice choice;
graph/EXTRACTION_SPEC.md, graph/INVENTORY.md, graph/anchor-table.md and the statement of
LQGMetricKPZ/Frozen/Anchors/prop_2_5.lean (statement only). Records reviewed: the 50 nodes and 59 coverage items
with EXTRACTOR extractor-B/sonnet. Cross-slice IDs checked to exist: ghm15:lem3.13, ghm15:lem3.15, ghm15:thm4.1.lower,
hmp10:prop2.1, dfg19:thm1.7.holder, def:dimQ, def:thickPts, aux:ballcontent, asm:setting. Locators where the
orchestrator copied STATEMENT_SOURCE into PROOF_SOURCE (or vice versa) were checked line by line: none is wrong.
The anchor node prop:2.5 matches anchor-table.md in all FROZEN_* fields and in its source statement (alpha in [-2,2], a.s.,
every Borel X, dim^gamma >= dim^0/(xi(Q-alpha))).

Tally: nodes 41 PASS / 9 FAIL; coverage items 58 PASS / 1 FAIL.
Fixes: F1-F9 (nodes), F10 (coverage). No new nodes needed. All source gaps found were already recorded as SOURCE_GAP
notes by the extractor; the failures are missing direct edges, one transitive edge, one wrong NOTE, one wrong coverage
disposition.

## 1. Node verdicts

PASS eq:2.1
PASS lem:2.1#thick-cover
PASS lem:2.1#countable-stability
PASS lem:2.1
PASS eq:2.3
PASS lem:2.3#as-from-prob
PASS lem:2.3
PASS lem:2.2#apply-lem2.3
PASS lem:2.2#combine
FAIL lem:2.2: DEPS contains lem:2.2#apply-lem2.3, already consumed through lem:2.2#combine (merely transitive) (Fix F1)
FAIL red:normalize: reduction applies countable stability to dim^gamma and dim^0 but lists neither def:dimQ nor aux:ballcontent (cf. lem:2.1#countable-stability) (Fix F2)
PASS ext:ms17-prop2.8
PASS lem:2.4#instantiate
PASS lem:2.4#general-centre
PASS lem:2.4
PASS thm:1.5#upper-params
PASS thm:1.5#upper-euclid-cover
PASS thm:1.5#upper-markov
PASS thm:1.5#upper-independence
PASS ext:ds11-circleavg-indep
FAIL thm:1.5#upper-first-moment: premise l in (0,4 d_gamma/gamma^2) of Lemma 2.4 is discharged only by thm:1.5#upper-params; edge missing (Fix F3)
PASS thm:1.5#upper-second-moment
PASS ext:standard-gaussian-tail
FAIL thm:1.5#upper-exponent: concludes (2.11) <= eps + eps^-1 sum r_i^x <= 2 eps using (2.9); edge to thm:1.5#upper-euclid-cover missing (Fix F4)
PASS thm:1.5#upper-tail-2.10
PASS ext:standard-borel-cantelli
PASS thm:1.5#upper-cover-to-dim
PASS thm:1.5#upper-limit
PASS thm:1.5#proof-upper
PASS ext:dfg19-prop3.9
PASS ext:dfg19-prop3.1
PASS lem:2.7#instantiate
PASS lem:2.7#general-centre
PASS lem:2.7
PASS lem:2.6#lattice-union-bound
PASS lem:2.6#circleavg-continuity
FAIL lem:2.6#select-lattice-annulus: NOTE wrongly calls abs(1/n - r) <= 4r a source typo; TeX L851 has 4r^2 (pdftotext lost the superscript); SOURCE_CONCLUSION is right (Fix F9)
PASS lem:2.6#conclude
PASS lem:2.6
PASS prop:2.5#reduce-bounded
PASS prop:2.5#quantum-cover
PASS prop:2.5#holder-step
FAIL prop:2.5#apply-lem2.2: z_i within r_i of X^{alpha,zeta} comes from (2.25) and the cover in prop:2.5#quantum-cover; edge missing (Fix F5)
FAIL prop:2.5#apply-lem2.6: hypothesis r_i < delta^{chi/l} <= eps is supplied by prop:2.5#holder-step; edge missing (Fix F6)
FAIL prop:2.5#exponent-chain: m_{alpha,zeta} used directly in the exponent; edge to eq:2.3 missing (Fix F7)
FAIL prop:2.5#claim-2.23: statement uses m (eq:2.3) and the Euclidean cover by B_{r_i}(z_i) of X^{alpha,zeta} from prop:2.5#quantum-cover; both edges missing (Fix F8)
PASS prop:2.5#limits
PASS prop:2.5
PASS thm:1.5#proof-lower
PASS thm:1.5#proof

## 2. Coverage verdicts

PASS inv:heading:L570
PASS inv:heading:L573
PASS inv:cite:L575:GHM15
PASS inv:cite:L579:GHM15
PASS inv:lemma:2.1
PASS inv:eq:2.1
PASS inv:proof:L592
PASS inv:eq:2.2
PASS inv:lemma:2.2
PASS inv:eq:2.3
PASS inv:cite:L618:GHM15
PASS inv:lemma:2.3
PASS inv:cite:L620:GHM15
PASS inv:proof:L627
PASS inv:eq:2.4
PASS inv:eq:2.5
PASS inv:heading:L649
PASS inv:L650:reductions-2.2
PASS inv:cite:L654:MS17
PASS inv:lemma:2.4
PASS inv:eq:2.6
PASS inv:proof:L673
PASS inv:proof:L679
PASS inv:eq:2.7
PASS inv:eq:2.8
PASS inv:eq:2.9
PASS inv:eq:2.10
PASS inv:eq:2.11
PASS inv:eq:2.12
PASS inv:cite:L787:DS11
PASS inv:eq:2.13
PASS inv:eq:2.14
PASS inv:eq:2.15
PASS inv:heading:L847
PASS inv:proposition:2.5
PASS inv:eq:2.16
PASS inv:L856:thm1.5-lower-deduction
PASS inv:L858:reductions-2.3
PASS inv:lemma:2.6
PASS inv:eq:2.17
PASS inv:lemma:2.7
PASS inv:eq:2.18
PASS inv:proof:L885
PASS inv:proof:L889
PASS inv:eq:2.19
PASS inv:eq:2.20
PASS inv:cite:L904:GHM15
PASS inv:cite:L905:HMP10
PASS inv:eq:2.21
PASS inv:eq:2.22
FAIL inv:proof:L928: DISPOSITION lists thm:1.5#proof-lower, whose source is L856-L857 (it is covered by inv:L856:thm1.5-lower-deduction), not L928-L1003 (Fix F10)
PASS inv:eq:2.23
PASS inv:eq:2.24
PASS inv:eq:2.25
PASS inv:eq:2.26
PASS inv:eq:2.27
PASS inv:eq:2.28
PASS inv:L973:holder-step
PASS inv:L1001:thm1.5-assembly

Observations that did not need a fix (all already carry SOURCE_GAP notes or are harmless): (a) lem:2.3 states "for each rho"
simultaneously while GHM Lemma 3.15 gives fixed rho (S1-P5, noted; only rho = zeta^2 is used). (b) thm:1.5#upper-limit uses
"m, M -> alpha" from eq:2.3 only via thm:1.5#upper-params (acceptable). (c) Lemmas 2.1-2.4, 2.6, 2.7 are stated for the pure
whole-plane GFF while their DEPS cite asm:setting (GFF plus continuous function); the premise is discharged at the two
consumers thm:1.5#proof-upper and prop:2.5#reduce-bounded through red:normalize, so no change. (d) inv:L1001:thm1.5-assembly has
ID L1001 but SOURCE span L570-L1003; cosmetic. (e) Outline/strategy paragraphs L736-L749 and L964-L972 have no coverage item;
they are exposition and need none. (f) External IDs introduced in slice B: ext:ms17-prop2.8, ext:ds11-circleavg-indep,
ext:standard-gaussian-tail, ext:standard-borel-cantelli, ext:dfg19-prop3.9, ext:dfg19-prop3.1 (ext:ds11-circleavg-indep is
also cited by slice C; orchestrator to dedupe).

## 3. Fixes

### F1 lem:2.2

Delete the EDGE line(s) to `lem:2.2#apply-lem2.3`.

```
DEPS: asm:setting, eq:2.1, eq:2.3, lem:2.2#combine
```

### F2 red:normalize

```
DEPS: asm:setting, ext:ms17-prop2.8, ext:standard-hausdorff-measure, aux:ballcontent, def:dimQ
EDGE: asm:setting | source/paper.txt#sec2.2-reductions@L651-L658 | h is a GFF plus continuous function; Axiom III (Weyl) for the random continuous part
EDGE: ext:ms17-prop2.8 | source/paper.txt#sec2.2-reductions@L654-L656 | Markov property of whole-plane GFF cited to compare with zero-boundary GFF
EDGE: ext:standard-hausdorff-measure | source/paper.txt#sec2.2-reductions@L652-L653 | countable stability to reduce X to a bounded or compact piece
EDGE: aux:ballcontent | source/paper.txt#sec2.2-reductions@L652-L653 | countable stability of the Euclidean dimension (paper ball-content dimension, AUTO-2)
EDGE: def:dimQ | source/paper.txt#sec2.2-reductions@L652-L653 | countable stability of the quantum dimension dim^gamma_H
```

### F3 thm:1.5#upper-first-moment

```
DEPS: lem:2.4, thm:1.5#upper-params
EDGE: lem:2.4 | source/paper.txt#proof-upper-eq2.13@L803-L810 | Lemma 2.4 with p = l; O_r(r^{xi Q l}) absorbed into r^{o_delta(1)}
EDGE: thm:1.5#upper-params | source/paper.txt#proof-upper-eq2.13@L803-L805 | the chosen l lies in (0,4 d_gamma/gamma^2), the range of p in Lemma 2.4
```

### F4 thm:1.5#upper-exponent

```
DEPS: thm:1.5#upper-independence, thm:1.5#upper-first-moment, thm:1.5#upper-second-moment, thm:1.5#upper-params, thm:1.5#upper-euclid-cover
EDGE: thm:1.5#upper-independence | source/paper.txt#proof-upper-exponent@L833-L838 | (2.12) equals the product of the two expectations
EDGE: thm:1.5#upper-first-moment | source/paper.txt#proof-upper-exponent@L833-L838 | (2.13) exponent xi Q l
EDGE: thm:1.5#upper-second-moment | source/paper.txt#proof-upper-exponent@L833-L838 | (2.14)-(2.15) exponents -l xi M and (m^2 and M^2)/2
EDGE: thm:1.5#upper-params | source/paper.txt#proof-upper-exponent@L840-L844 | choice of x makes the exponent strictly larger than x
EDGE: thm:1.5#upper-euclid-cover | source/paper.txt#proof-upper-exponent@L842-L844 | (2.9) with delta <= eps^2 bounds eps^-1 sum r_i^x by eps
```

### F5 prop:2.5#apply-lem2.2

```
DEPS: lem:2.2, prop:2.5#holder-step, prop:2.5#quantum-cover
EDGE: lem:2.2 | source/paper.txt#prop2.5-eq2.28@L978-L983 | lower bound of Lemma 2.2 at scale r_i < delta
EDGE: prop:2.5#holder-step | source/paper.txt#prop2.5-eq2.28@L978-L979 | r_i < delta^{chi/l} makes the Lemma 2.2 threshold applicable
EDGE: prop:2.5#quantum-cover | source/paper.txt#prop2.5-eq2.28@L978-L983 | each quantum ball meets X^{alpha,zeta} and r_i (2.25) is its Euclidean radius, so z_i is within r_i of X^{alpha,zeta}
```

### F6 prop:2.5#apply-lem2.6

```
DEPS: lem:2.6, prop:2.5#quantum-cover, prop:2.5#holder-step
EDGE: lem:2.6 | source/paper.txt#prop2.5-lem2.6@L984-L986 | lower bound of D_h(boundary B_{r_i}, boundary B_{r_i/2}) uniform over all centres and radii
EDGE: prop:2.5#quantum-cover | source/paper.txt#prop2.5-lem2.6@L988-L990 | (2.27) upper bound by tilde r_i
EDGE: prop:2.5#holder-step | source/paper.txt#prop2.5-lem2.6@L984-L986 | r_i < delta^{chi/l} <= eps places the radii inside the range of Lemma 2.6
```

### F7 prop:2.5#exponent-chain

```
DEPS: prop:2.5#apply-lem2.2, prop:2.5#apply-lem2.6, prop:2.5#quantum-cover, eq:2.3
EDGE: prop:2.5#apply-lem2.2 | source/paper.txt#prop2.5-exponent@L992-L997 | (2.28) lower bound on h_{r_i}(z_i)
EDGE: prop:2.5#apply-lem2.6 | source/paper.txt#prop2.5-exponent@L988-L1000 | tilde r_i >= r_i^{xi Q + zeta} e^{xi h}
EDGE: prop:2.5#quantum-cover | source/paper.txt#prop2.5-exponent@L996-L1000 | sum of tilde r_i^l < delta from (2.24)
EDGE: eq:2.3 | source/paper.txt#prop2.5-exponent@L991-L997 | m_{alpha,zeta} in the exponent xi(Q-m)+zeta
```

### F8 prop:2.5#claim-2.23

```
DEPS: prop:2.5#exponent-chain, prop:2.5#quantum-cover, aux:ballcontent, eq:2.3
EDGE: prop:2.5#exponent-chain | source/paper.txt#prop2.5-claim@L1000-L1003 | (2.26) for every eps gives the Euclidean content of X^{alpha,zeta} at exponent (xi(Q-m)+zeta) l is zero
EDGE: prop:2.5#quantum-cover | source/paper.txt#prop2.5-claim@L1000-L1003 | the balls B_{r_i}(z_i) with sum of r_i powers small cover X^{alpha,zeta} (quantum balls lie in them)
EDGE: aux:ballcontent | source/paper.txt#prop2.5-claim@L1000-L1003 | translation of small sums of powers of Euclidean radii into dim^0 bound (carrier change D_h to Euclidean)
EDGE: eq:2.3 | source/paper.txt#prop2.5-claim@L932-L936 | m_{alpha,zeta} in the claim (2.23)
```

### F9 lem:2.6#select-lattice-annulus

```
NOTE: SOURCE_GAP: S1-G7/F3: the crossing argument (about 150 lines) that an annulus inclusion B_{7/(8n)}(z') minus B_{5/(8n)}(z') in B_r(z) minus B_{r/2}(z) forces D_h(boundary B_r(z), boundary B_{r/2}(z)) >= D_h(boundary B_{7/(8n)}(z'), boundary B_{5/(8n)}(z')) is stated without proof (D_h is a length metric); the choice of n and z' has abs(1/n - r) <= 4r^2 in the TeX (paper.txt L911 shows 4r only because pdftotext drops the superscript); annulus inclusion checked for r < 0.0276 (S1 5.6).
```

### F10 inv:proof:L928

```
DISPOSITION: NODE prop:2.5, prop:2.5#quantum-cover, prop:2.5#holder-step, prop:2.5#apply-lem2.2, prop:2.5#apply-lem2.6, prop:2.5#exponent-chain, prop:2.5#claim-2.23, prop:2.5#limits
REASON: proof of the lower bound (this is the proof of Prop 2.5) split into its cover, Holder, two applications, exponent chain, claim and limits; the short deduction of the Thm 1.5 lower bound is item inv:L856:thm1.5-lower-deduction
```
