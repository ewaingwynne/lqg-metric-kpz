# Slice C topology review (reviewer-C/sonnet)

Reviewer: reviewer-C/sonnet. Scope: paper §3-§4, source/paper.txt L1004-L1457 (re-read in full), plus
graph/EXTRACTION_SPEC.md, graph/INVENTORY.md and graph/inventory.json (slice C), graph/anchor-table.md (slice C owns no
anchor; all 72 C records carry `-` in every FROZEN_* field, correct), review/source-audit/S2.md (§3, §4.1-4.4, §5.1-5.4),
DFG+19 TeX L2262-2278 and L2335-2346 (for ext:dfg19-lem3.19 / lem3.21), and the B/A records that C cites (thm:1.5#proof-lower,
lem:2.4, red:normalize, aux:ballcontent, def:dimQ, par:gamma-facts, ext:ds11-circleavg-indep, ext:standard-*, ext:dfg19-prop3.1).
Records reviewed: the 72 nodes and 69 coverage items with EXTRACTOR extractor-C/sonnet. Structural lint (my own pass): every DEPS/ROUTES
ID has exactly one EDGE and vice versa, no stray `|`, every cited ID resolves, no cycle, all FROZEN_* are `-`.
Orchestrator edits checked: the DS11 external is correctly the canonical ext:ds11-circleavg-indep (B-owned, resolves); the
PROOF_SOURCE = STATEMENT_SOURCE copies are correct wherever the statement span is the paper's own proof span (checked node by node);
the S2.md locators for the AUTO-12 direct route are correct for direct-geometry and direct-gaussian-tail (S2.md L159-L160) but
too short for direct-combine and route-direct (the g-monotonicity / sum / uniformity text is S2.md L161) -- F11, F12.
Lemma 4.3 AND/OR: correct. `lem:4.3#prob-all-scales` lists the shared premises in DEPS (AND), lists both route nodes in ROUTES
(OR, "one route suffices"), each route has `ROUTE_FOR: lem:4.3#prob-all-scales`, and each route's own steps are reachable only
through that route (paper side: route-paper -> axiomIV-extension -> apply-lem3.21 -> ext:dfg19-lem3.21; direct side: route-direct ->
direct-combine -> {ext:dfg19-prop3.1, direct-geometry, direct-gaussian-tail -> ext:standard-gaussian-tail}). sum-scales consumes the
step, not a route. The extractor correctly keeps the literal route with SOURCE_GAP S2-G6 instead of dropping it.

Tally: nodes 56 PASS / 16 FAIL; coverage items 69 PASS / 0 FAIL.
Fixes: F1-F16 (all on existing nodes, no new nodes or items). All source gaps found (S2-F1, F1', F2, F3, G1, G2, G4-G8, G12, P2,
P5, P6, P8-P13, T-typos) are already recorded as SOURCE_GAP notes; the failures are: missing direct edges to the definition nodes
(def:dimQ, aux:ballcontent), to par:gamma-facts where a parameter premise is discharged, to thm:1.8#bounds-monotone where its
continuity is used, one merely transitive edge, and wrong PROOF_SOURCE / EDGE locators.

Advisory (PASS, no action): assembly nodes thm:1.4#proof-upper, thm:1.4#proof-lower, thm:1.8.quantum#proof and
thm:1.8.euclid#proof list a constituent (upper-optimal-alpha, lower-reduction, bc-closure) that is also consumed by a listed
step; I kept these because each is used directly by the assembly's own text (choice of alpha*, opening equivalence, the X-free a.s.
event fixed before X), unlike lem:4.3 -> sum-scales (F10).
Also advisory: the "premise discharged at the consumer" structure for the pair (x, ell) / (ell, x) is sound: dominant-term and
sum-over-n are conditional on the admissible pair, and the discharge happens at limit-x-ell / limit-ell-x via choose-x-ell /
reduce-sum.

## 1. Node verdicts

FAIL thm:1.4#upper-optimal-alpha: applies the Theorem 1.5 lower bound whose premise is alpha in [-2,2]; the node itself says Q^2-2dim0 X >= 0 and alpha* in [-2,2] are needed, but no edge discharges them (par:gamma-facts, which states Q^2-2x >= 0 for x in [0,2]) (Fix F1)
FAIL thm:1.4#upper-invert: dimγ(X cap T) <= dimγ X and the manipulation of dimγ X is about the quantum-dimension definition; def:dimQ not listed (Fix F2)
PASS thm:1.4#proof-upper
PASS lem:3.1#independence
PASS lem:3.1#moment-scaled
PASS lem:3.1#variance-bound
PASS lem:3.1#holder
PASS lem:3.1#q-to-one
PASS lem:3.1
PASS thm:1.4#lower-reduction
PASS thm:1.4#lower-cover
PASS thm:1.4#lower-expectation
PASS thm:1.4#lower-markov-bc
FAIL thm:1.4#lower-content-to-dim: converts small D_h-diameter sums into dimγ X <= ell; lists aux:ballcontent but not def:dimQ (the object bounded) (Fix F3)
PASS thm:1.4#lower-dgamma-bound
PASS thm:1.4#lower-conclude
PASS thm:1.4#proof-lower
PASS thm:1.4#proof
PASS def:Dn
FAIL thm:1.8#bounds-monotone: radicands 4-2x and 4-2Q xi ell+xi^2 ell^2, Q>2 and the identity at the threshold are parameter facts of par:gamma-facts / used for the continuity claim; no edge (Fix F4)
FAIL thm:1.8#reduce-unit-square: applies countable stability of dim^0 and dim^gamma (dim(X) = sup_j dim(X_j)) but lists neither def:dimQ nor aux:ballcontent (same defect that B's red:normalize was failed for) (Fix F5)
PASS lem:4.1#per-square
PASS lem:4.1#markov-count
PASS lem:4.1#empty
PASS lem:4.1
FAIL thm:1.8.quantum#partition: its NOTE requires zeta < xi(Q-2) so that s_0 > 0; that is par:gamma-facts (xi(Q-2) > 0), not discharged by an edge (Fix F6)
PASS thm:1.8.quantum#bc-closure
FAIL thm:1.8.quantum#dgamma-branch: uses monotonicity dimγ X <= dimγ [0,1]^2 of the quantum dimension; def:dimQ not listed (Fix F7)
FAIL thm:1.8.quantum#choose-x-ell: concludes "it suffices ... since x -> dim0 X and ell -> bound is continuous on [0,2-γ^2/2)", i.e. uses the continuity claim proved in thm:1.8#bounds-monotone; edge missing (Fix F8)
PASS thm:1.8.quantum#dyadic-cover
PASS thm:1.8.quantum#count-bound
PASS thm:1.8.quantum#worst-case
PASS thm:1.8.quantum#class-sum
PASS thm:1.8.quantum#dominant-term
PASS thm:1.8.quantum#sum-over-n
FAIL thm:1.8.quantum#cover-to-dimension: PROOF_SOURCE L1258 ("Therefore, (4.9) holds") is the end of the sum-over-n step, not where (4.9) => dimγ X <= ell is asserted (L1197-L1203); the sum-over-n EDGE locator has the same defect; def:dimQ not listed (Fix F9)
PASS thm:1.8.quantum#limit-x-ell
PASS thm:1.8.quantum#proof
PASS def:Rm
PASS def:Rm#covering
PASS lem:4.2#boundary-distance
PASS lem:4.2
PASS lem:4.3#prob-all-scales
PASS lem:4.3#route-paper
PASS lem:4.3#paper-apply-lem3.21
PASS lem:4.3#paper-axiomIV-extension
PASS lem:4.3#direct-geometry
PASS lem:4.3#direct-gaussian-tail
FAIL lem:4.3#direct-combine: PROOF_SOURCE S2.md L159-L160 omits L161 (monotonicity of g, the sum over n <= tm, uniformity of o(m)), which the node's own conclusion and NOTE use (Fix F11)
FAIL lem:4.3#route-direct: same PROOF_SOURCE span defect (should be S2.md L159-L161) (Fix F12)
PASS lem:4.3#sum-scales
PASS lem:4.3#markov-count
PASS lem:4.3#empty
FAIL lem:4.3: DEPS contains lem:4.3#sum-scales, already consumed through lem:4.3#markov-count (merely transitive; (4.16) and the empty case are the lemma's direct consumers) (Fix F10)
PASS thm:1.8.euclid#partition
PASS thm:1.8.euclid#bc-closure
FAIL thm:1.8.euclid#reduce-sum: the reduction chooses ell < 2/(xi Q) and x subject to (4.22) with a real square root (radicand positive for ell < 2/(xi Q)) and uses continuity of ell -> h(ell) (proved in thm:1.8#bounds-monotone); neither par:gamma-facts nor thm:1.8#bounds-monotone is listed (Fix F13)
FAIL thm:1.8.euclid#ball-cover: dimγ X < ell gives D_h-ball covers (definition of the quantum dimension); lists aux:ballcontent but not def:dimQ (Fix F14)
PASS thm:1.8.euclid#assign-squares
PASS thm:1.8.euclid#count-bound
PASS thm:1.8.euclid#worst-case
FAIL thm:1.8.euclid#class-sum: t_{k(ell)} = 1/(xi(Q-ell xi+sqrt(4-2 ell xi Q+ell^2 xi^2))) + o(1) < 1/(xi Q) needs the radicand-positivity / xi Q < 2 facts of par:gamma-facts; not discharged (Fix F15)
PASS thm:1.8.euclid#monotone
PASS thm:1.8.euclid#dominant-term
PASS thm:1.8.euclid#sum-over-m
FAIL thm:1.8.euclid#cover-to-dimension: concludes dim0 X <= x via H^x(X)=0 / content but lists no aux:ballcontent (its quantum twin, the dyadic-cover and lower-cover nodes all do: carrier change dimH <-> content); PROOF_SOURCE L1451 and the sum-over-m EDGE locator point to the end of the sum step instead of where (4.24) => dim0 X <= x is asserted (L1383-L1387) (Fix F16)
PASS thm:1.8.euclid#limit-ell-x
PASS thm:1.8.euclid#proof
PASS ext:dfg19-lem3.19
PASS ext:dfg19-lem3.21
PASS ext:standard-holder-inequality
PASS ext:standard-gaussian-mgf

Source-statement fields were reconstructed independently for every lemma/assembly node (Lemma 3.1, Lemma 4.1, Lemma 4.2, Lemma 4.3,
the four #proof assemblies, def:Dn, def:Rm): no premise dropped, no proof ingredient added as hypothesis, quantifier order
(p, K, z, r; s, zeta, alpha, n; t, zeta, alpha, m) and constant scopes correct; the repaired ranges and exponents (ell in
(0,4 d_γ/γ^2) AUTO-11, 2^{ell(m+1)} AUTO-10, class-sum repair AUTO-8, "R_m covers" AUTO-9) sit in SOURCE_GAP-marked step nodes only,
never in Lemma 3.1/4.1/4.3 statements. The formulas (3.1)-(3.4), (4.1)-(4.29) in the SOURCE_CONCLUSION fields match the paper
text (the dgamma and radicand algebra checked, including (2-γ^2/2)/(xi(Q-γ)) = d_γ and h(2/(xi Q)) = 2). Externals ext:dfg19-lem3.19
(L2264-2275) and ext:dfg19-lem3.21 (L2337-2344) match the DFG+19 TeX.

## 2. Coverage verdicts

Every ITEM of slice C was re-checked against paper.txt L1004-L1457 and graph/inventory.json (48 inventory items of slice C: all
present, none missing; 21 extra items added by the extractor for unlabeled claims, displays (4.26), (4.28), the two DFG+19
citations, DS11, Gaussian mgf, Hölder, the L1004 assembly: all justified). No substantive claim or proof paragraph of L1004-L1457
is missing from the inventory. The two EXCLUDED strategy overviews (L1106-L1115, L1262-L1278) contain no claim not proved at its
place; the dispositions of all other items name existing nodes. The nodes touched by F1-F16 keep their coverage dispositions.

PASS inv:heading:L1004
PASS inv:L1005:wlog-reduction
PASS inv:proof:L1009
PASS inv:eq:3.1
PASS inv:lemma:3.1
PASS inv:eq:3.2
PASS inv:proof:L1029
PASS inv:cite:L1030:DS11
PASS inv:eq:3.3
PASS inv:eq:3.4
PASS inv:L1047:variance-claim
PASS inv:proof:L1067
PASS inv:L1004:assembly-thm1.4
PASS inv:heading:L1094
PASS inv:L1095:reduce-unit-square
PASS inv:heading:L1104
PASS inv:L1105:def-Dn
PASS inv:L1106:sketch-quantum
PASS inv:lemma:4.1
PASS inv:eq:4.1
PASS inv:proof:L1133
PASS inv:eq:4.2
PASS inv:proof:L1148
PASS inv:eq:4.3
PASS inv:eq:4.4
PASS inv:eq:4.5
PASS inv:eq:4.6
PASS inv:eq:4.7
PASS inv:L1179:dgamma-branch
PASS inv:eq:4.8
PASS inv:eq:4.9
PASS inv:eq:4.10
PASS inv:L1208:worst-case-rearrangement
PASS inv:eq:4.11
PASS inv:eq:4.12
PASS inv:eq:4.13
PASS inv:eq:4.14
PASS inv:heading:L1261
PASS inv:L1262:sketch-euclid
PASS inv:L1279:def-Rm-parent
PASS inv:eq:4.15
PASS inv:L1285:tiling-claim
PASS inv:lemma:4.2
PASS inv:proof:L1289
PASS inv:lemma:4.3
PASS inv:eq:4.16
PASS inv:proof:L1304
PASS inv:eq:4.17
PASS inv:L1313:axiomIV-extension
PASS inv:eq:4.18
PASS inv:proof:L1326
PASS inv:eq:4.19
PASS inv:eq:4.20
PASS inv:eq:4.21
PASS inv:eq:4.22
PASS inv:eq:4.23
PASS inv:eq:4.24
PASS inv:L1373:square-assignment
PASS inv:eq:4.25
PASS inv:L1407:eq4.26
PASS inv:eq:4.27
PASS inv:L1423:monotone-claim
PASS inv:L1435:eq4.28
PASS inv:eq:4.29
PASS inv:L1362:limit-ell-x
PASS inv:L1133:cite-DFG19-lem3.19
PASS inv:L1304:cite-DFG19-lem3.21
PASS inv:L1034:gaussian-mgf
PASS inv:L1048:holder

## 3. Fixes

Edge text must not contain `|` except as separator; existing EDGE lines not mentioned stay unchanged. For each DEPS change the
full new DEPS line is given.

### F1 thm:1.4#upper-optimal-alpha

```
DEPS: asm:setting, red:normalize, thm:1.5#proof-lower, par:gamma-facts
EDGE: par:gamma-facts | source/paper.txt#thm-1.4-upper-optimal-alpha@L1009-L1016 | Q^2-2 dim0 X >= 0 for dim0 X <= 2, so alpha* = Q - sqrt(Q^2-2 dim0 X) is defined and lies in the alpha range [-2,2] required by Theorem 1.5
```

### F2 thm:1.4#upper-invert

```
DEPS: thm:1.4#upper-optimal-alpha, thm:1.4#lower-dgamma-bound, ext:standard-hausdorff-measure, def:dimQ
EDGE: def:dimQ | source/paper.txt#thm-1.4-upper-invert@L1017-L1017 | dimγ is the Hausdorff dimension of (X,D_h); monotonicity dimγ(X cap T) <= dimγ X is applied to this quantity
```

### F3 thm:1.4#lower-content-to-dim

```
DEPS: thm:1.4#lower-markov-bc, aux:ballcontent, ext:standard-hausdorff-measure, def:dimQ
EDGE: def:dimQ | source/paper.txt#thm-1.4-lower-content-to-dim@L1090-L1091 | the conclusion dimγ X <= ell is a statement about the quantum dimension of the frozen definition
```

### F4 thm:1.8#bounds-monotone

```
DEPS: asm:setting, par:gamma-facts
EDGE: par:gamma-facts | source/paper.txt#thm-1.8-bounds-monotone@L1098-L1100 | Q>2, xi(Q-2)>0 and positivity of the radicands 4-2x (x<2) and 4-2Q xi ell+xi^2 ell^2 (ell<2/(xi Q)) make both bounds real-valued and continuous
```

### F5 thm:1.8#reduce-unit-square

```
DEPS: asm:setting, red:normalize, thm:1.8#bounds-monotone, ext:standard-hausdorff-measure, def:dimQ, aux:ballcontent
EDGE: def:dimQ | source/paper.txt#thm-1.8-reduce-unit-square@L1096-L1100 | dimγ(X) = sup_j dimγ(X cap (z_j+[0,1]^2)) for the quantum dimension of the frozen definition
EDGE: aux:ballcontent | source/paper.txt#thm-1.8-reduce-unit-square@L1096-L1100 | dim0 as the paper ball-content dimension identified with dimH (AUTO-2) for the same countable-stability step
```

### F6 thm:1.8.quantum#partition

```
DEPS: def:Dn, asm:setting, par:gamma-facts
EDGE: par:gamma-facts | source/paper.txt#thm-1.8.quantum-partition@L1148-L1155 | xi(Q-2)>0, so that s_0 = xi(Q-2)-zeta > 0 for zeta < xi(Q-2) and the partition lies in (0,xi Q]
```

### F7 thm:1.8.quantum#dgamma-branch

```
DEPS: thm:1.4#lower-dgamma-bound, ext:standard-hausdorff-measure, def:dimQ
EDGE: def:dimQ | source/paper.txt#thm-1.8.quantum-dgamma-branch@L1179-L1181 | monotonicity dimγ X <= dimγ [0,1]^2 of the quantum dimension of the frozen definition
```

### F8 thm:1.8.quantum#choose-x-ell

```
DEPS: thm:1.8.quantum#dgamma-branch, asm:setting, thm:1.8#bounds-monotone
EDGE: thm:1.8#bounds-monotone | source/paper.txt#thm-1.8.quantum-choose-x-ell@L1186-L1188 | continuity of x -> x/(xi(Q-sqrt(4-2x))) on [0,2-γ^2/2) lets x -> dim0 X and ell -> the bound
```

### F9 thm:1.8.quantum#cover-to-dimension

Delete the EDGE line(s) to `thm:1.8.quantum#sum-over-n` (replaced below with the consumer's locator).

```
PROOF_SOURCE: source/paper.txt#thm-1.8.quantum-cover-to-dimension@L1197-L1203
DEPS: thm:1.8.quantum#sum-over-n, thm:1.8.quantum#dyadic-cover, aux:ballcontent, ext:standard-hausdorff-measure, def:dimQ
EDGE: thm:1.8.quantum#sum-over-n | source/paper.txt#thm-1.8.quantum-cover-to-dimension@L1197-L1203 | (4.9): the sums over S(n_0) tend to 0, which is what implies dimγ X <= ell
EDGE: def:dimQ | source/paper.txt#thm-1.8.quantum-cover-to-dimension@L1197-L1203 | the conclusion dimγ X <= ell concerns the quantum dimension of the frozen definition
```

### F10 lem:4.3

Delete the EDGE line(s) to `lem:4.3#sum-scales`.

```
DEPS: asm:setting, red:normalize, def:Dn, def:Rm, lem:4.3#markov-count, lem:4.3#empty
```

### F11 lem:4.3#direct-combine

```
PROOF_SOURCE: review/source-audit/S2.md#g6@L159-L161
```

### F12 lem:4.3#route-direct

```
PROOF_SOURCE: review/source-audit/S2.md#g6@L159-L161
```

### F13 thm:1.8.euclid#reduce-sum

```
DEPS: asm:setting, ext:standard-hausdorff-measure, par:gamma-facts, thm:1.8#bounds-monotone
EDGE: par:gamma-facts | source/paper.txt#thm-1.8.euclid-reduce-sum@L1356-L1360 | xi Q < 2 and positivity of the radicand 4-2Q xi ell+xi^2 ell^2 for ell < 2/(xi Q), so (4.22) is a real condition with h(ell) < 2
EDGE: thm:1.8#bounds-monotone | source/paper.txt#thm-1.8.euclid-reduce-sum@L1360-L1363 | continuity of ell -> h(ell) lets ell -> dimγ X and x -> h(ell)
```

### F14 thm:1.8.euclid#ball-cover

```
DEPS: aux:ballcontent, thm:1.8.euclid#reduce-sum, def:dimQ
EDGE: def:dimQ | source/paper.txt#thm-1.8.euclid-ball-cover@L1364-L1368 | ell > dimγ X gives the D_h-ball covers (4.23) by definition of the quantum dimension
```

### F15 thm:1.8.euclid#class-sum

```
DEPS: thm:1.8.euclid#worst-case, thm:1.8.euclid#bc-closure, thm:1.8.euclid#partition, par:gamma-facts
EDGE: par:gamma-facts | source/paper.txt#thm-1.8.euclid-class-sum@L1405-L1407 | real radicand and t_{k(ell)} < 1/(xi Q) for ell < 2/(xi Q) in the formula (4.26) for t_{k(ell)}
```

### F16 thm:1.8.euclid#cover-to-dimension

Delete the EDGE line(s) to `thm:1.8.euclid#sum-over-m` (replaced below with the consumer's locator).

```
PROOF_SOURCE: source/paper.txt#thm-1.8.euclid-cover-to-dimension@L1378-L1387
DEPS: thm:1.8.euclid#sum-over-m, thm:1.8.euclid#assign-squares, thm:1.8.euclid#bc-closure, ext:standard-hausdorff-measure, aux:ballcontent
EDGE: thm:1.8.euclid#sum-over-m | source/paper.txt#thm-1.8.euclid-cover-to-dimension@L1382-L1387 | (4.24): sum |S|^x -> 0, which is what implies dim0 X <= x
EDGE: aux:ballcontent | source/paper.txt#thm-1.8.euclid-cover-to-dimension@L1383-L1387 | carrier change: covers with sum diam^x -> 0 give dim0 X <= x for the paper ball-content dimension identified with dimH (AUTO-2)
```
