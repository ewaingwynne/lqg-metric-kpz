# Global root-closure review (reviewer-global/sonnet)

Scope: the whole merged `DEPGRAPH.md` (252 nodes, 20 frozen anchors, 18 roots, 566 edges) and `DEPGRAPH_COVERAGE.md` (298 items).
I extracted and reviewed no slice. I did not read `Internal/`, `Infrastructure/`, `review/plans/`, `tools/ref/`, proof bodies, `STATUS.md`,
`RESULTS.md` or any Lean status, and I ran no Lean. Frozen files were read for their statements only.

Re-read:
- the PDF transcript `source/paper.txt` (statements, L284-L569, L849-L1003 for the Prop 2.5 chain);
- the TeX `source/arxiv-src/metric-kpz-final.tex` L340-L1356, i.e. every proof of Sections 2-4;
- GHM15 `brownian_motion_kpz.tex` L1085-L1170 and L1340-L1400;
- HMP10 `aop498.tex` L626-L700;
- `ERRATA.md`, `graph/EXTRACTION_SPEC.md`, `graph/anchor-table.md`, `graph/GLOBAL_REVIEW_NOTES.md`, the slice-review brief;
- `S1.md` §F1/G1/G2/P12, `S2.md` §4.3/G6, `S3.md` §4.4 and F1;
- the generated dashboard of `DEPGRAPH.md`.

Mechanical checks, run by a script over the parsed graph:

| check | result |
|---|---|
| root identity | all 18 theorem roots and 2 definition anchors: `FROZEN_*`, `CONTRACT_*` equal the manifest (path, export, abi sha256, contract id/version); none duplicated |
| non-anchor `FROZEN_*` fields | 232 non-anchors, every `FROZEN_*` is `-` |
| reachability | every node is in the closure of some root; nothing is unreachable |
| cycles | none |
| `DEPS`/`ROUTES` vs `EDGE:` lines | same id sets in every record |
| `EDGE` format | exactly two `|` separators in every edge |
| coverage dispositions | every `NODE` disposition resolves to a node; every node is named by a coverage item |
| `EDGE` locators | against each consumer's statement and proof range: 35 of 566 lie outside both ranges; I looked at each, and they point to the definition or setting sentence being used (e.g. `asm:setting` at L574-L576, `red:normalize` at L650-L659) |

Convention for §1. A root line reports the root record (the four source-statement fields against the source as modified by the rulings, quantifier order,
carriers, AND/OR) and its backward closure. All 18 root records match the source and the Lean statements. Roots are marked FAIL only because a record
in their closure fails in §2 or §3 (reason and Fix are given), so no root's own statement is in doubt.

Tally.
- §1: 4 PASS, 14 FAIL (all 14 closure-only).
- §2: 54 records, 52 PASS, 2 FAIL.
- Fixes: F1-F11.
- No unreachable node. No FROZEN-field violation. No wrong quantifier order, no dropped premise, no strengthened or weakened conclusion in any root.
- The graph should not be published until F1-F11 are applied. All are one-record edits and none changes a route.

## 1. Root verdicts

PASS thm:1.3 (L284-L285; ∃D and uniqueness up to one constant C chosen before (P,h), matching the Lean `∃ C, 0<C ∧ ∀ P h, ... ∀ᵐ ω ∀ u v`; deliberately does not consume `asm:setting`, and the NOTE says so)
FAIL thm:1.4.det: closure contains the failing records of F1, F2, F5, F7, F8 (via `lem:3.1`, `thm:1.5#proof-lower` -> `prop:2.5`); the root record, the quantifier "a.s., X deterministic Borel" and the finiteness conjunct (via `aux:dimQ-finite` -> `rem:1.9`, acyclic) are correct (Fix F1, F2, F5, F7, F8)
FAIL thm:1.4.indep: same closure as thm:1.4.det via `thm:1.4#indep-reduce`; "P'-a.e. ω', then P-a.s." matches Lean (Fix F1, F2, F5, F7, F8)
FAIL thm:1.5.det: closure contains F1, F3, F4, F7, F8 (upper-bound chain and `prop:2.5` chain); α fixed before the a.s. quantifier, `aux:version-unique` and `aux:dimQ-finite` present (Fix F1, F3, F4, F7, F8)
FAIL thm:1.5.indep: same closure via `thm:1.5#indep-reduce` (Fix F1, F3, F4, F7, F8)
FAIL cor:1.6.det: closure = thm:1.4.det + thm:1.5.det + `cor:1.6#select-root` (which uses `thm:1.4#lower-dgamma-bound` and `red:normalize`) (Fix F1, F2, F3, F4, F5, F7, F8)
FAIL cor:1.6.indep: same closure via `cor:1.6#indep-reduce` (Fix F1, F2, F3, F4, F5, F7, F8)
FAIL cor:1.7: closure = cor:1.6.det + thm:1.5.det (Fix F1, F2, F3, F4, F5, F7, F8)
FAIL thm:1.8.quantum: closure contains `lem:3.1` through `thm:1.4#lower-dgamma-bound` (the d_γ branch) and `thm:1.8#reduce-unit-square` (Fix F2, F5, F9)
FAIL thm:1.8.euclid: closure contains `lem:4.3#direct-gaussian-tail` and `thm:1.8#reduce-unit-square` (Fix F6, F9)
PASS rem:1.9 (L471-L480; closure `rem:1.9#exponents-countable` -> `dfg19:thm1.7.holder` -> `ext:dfg19-prop3.18`/`ext:dfg19-thm1.5` + Borel-Cantelli; both Hölder directions and the exponent comparison match the anchor; no cycle with `aux:dimQ-finite`)
FAIL cor:1.10.rectifiable: closure contains thm:1.8.euclid (Fix F6, F9); records re-checked and correct: `cor:1.10#rect-dim`, `#image-borel`, `eq:1.15#h-monotone`, and 1 < 2/(ξQ) from `par:gamma-facts`
FAIL cor:1.10.geodesic: via cor:1.10.rectifiable (Fix F6, F9)
FAIL cor:1.10.sqrt83: via cor:1.10.rectifiable; the d=4 hypothesis enters through `par:sqrt83-values`, so R3 is respected (Fix F6, F9)
FAIL cor:1.11: via thm:1.8.euclid; with ξQ = 5/6, 2 < 12/5 and h(2) = (3+2√2)/3 (re-derived), R3/R7 respected (Fix F6, F9)
FAIL prop:2.5: closure contains F1, F7, F8 and F10 (Fix F1, F7, F8, F10). Statement (all Borel X simultaneously, α fixed, every version H) matches paper.txt L851-L855 and the claim 2.23 chain.
PASS aux:circleAvgVersion (non-source root; `ext:base-circleavg-version` + `#add-continuous`)
PASS aux:nonvacuity (non-source root; thm:1.3 existence + `ext:base-gff-existence` (f = 0) + aux:circleAvgVersion)

## 2. Reviewer-added records and orchestrator-changed records

Records with PROPOSED status (3 nodes, 27 coverage items), then the orchestrator changes O1-O5 of `GLOBAL_REVIEW_NOTES.md`.

### 2.1 PROPOSED nodes

PASS ext:ds08-circleavg-cov-zero-boundary (HMP10 aop498.tex L652-L665 cites "the discussion after Proposition 3.1 of [DS08]" for ξ_r^z = τ_r^z − ψ_r^z; the sole consumer `hmp10:prop2.1#moment-bound` has the edge at L652-L665. The DS08 label is the arXiv version of the paper that the rest of the graph calls DS11; harmless, see §5 U2.)
PASS hmp10:lemA.3#alpha-zero (Lemma A.3 with μ = 0 is exactly P(max_{[0,T]} |B| ≤ √T), which equals P(max_{[0,1]} |B| ≤ 1) > 0 for every T by Brownian scaling. DEPS `ext:standard-bm-tube` suffices. Consumers `ghm15:lem4.5#product` and `hmp10:lem3.3` both list it; `ghm15:thm4.1.lower#moments` reaches both, so the α = 0 case of thm:1.5 is reached. P(E^n(z)) ≥ c^n·P(F) = ε_n^{o(1)} since n/log n! → 0.)
PASS ext:standard-bm-slln (needed for P(F_{z,n+1}) ≥ c, which is the event |B_t| ≤ t + 1 for all t ≥ 0: support theorem on [0,T0] plus B_t/t → 0; consumer `ghm15:lem4.5#cone-event` has the edge at GHM L1376-L1377)

### 2.2 PROPOSED coverage items

PASS inv:L557:footnote-5 (paper.txt L557-L561 re-read: Bet15 consequence; R3 makes it a hypothesis of cor:1.11, correct exclusion)
PASS inv:L553:notation (L552-L556 and L564-L566, all inside the pre-marked L545-L569; the item range omits the "N" line L552 and B_r(X) at L564-L566, harmless)
PASS inv:L295:constant-choice (paper.txt L295-L301 re-read; the arbitrary constant is covered by the constant quantifier of thm:1.3)
PASS inv:hmp10:def-perfect (HMP perfect-point definitions modelled by `ghm15:def-perfect`; HMP's γ_l is defined in `hmp10:lem3.3` itself, and the normalisation α = √(2a) is recorded)
PASS inv:ghm15:alpha-zero-branch (GHM L1345 "Fix α > 0"; the α = 0 branch has no source text, SOURCE_GAP S3-P8 in the node)
PASS inv:orch:ext:standard-hausdorff-measure
PASS inv:orch:ext:standard-holder-dim
PASS inv:orch:ext:base-gff-existence
PASS inv:orch:ext:base-circleavg-version
PASS inv:orch:aux:nonvacuity
PASS inv:orch:ext:standard-gaussian-tail
PASS inv:orch:ext:standard-borel-cantelli
PASS inv:orch:ext:standard-frostman-borel
PASS inv:orch:ext:standard-mass-distribution
PASS inv:orch:ext:standard-paley-zygmund
PASS inv:orch:ext:standard-prokhorov
PASS inv:orch:ext:standard-hewitt-savage
PASS inv:orch:ext:base-zero-one-ratshift
PASS inv:orch:ext:standard-bm-tube
PASS inv:orch:ext:standard-girsanov-cm
PASS inv:orch:ext:ds11-circleavg-bm
PASS inv:orch:ext:ds11-circleavg-cov
PASS inv:orch:ext:standard-gaussian-moments
PASS inv:orch:ext:ig1-prop3.2
PASS inv:orch:ext:ds11-wpgff-affine-invariance
FAIL inv:orch:ext:ds08-circleavg-cov-zero-boundary: its SOURCE `external:ds08#circleavg-cov-zero-boundary` differs from the node's STATEMENT_SOURCE `external:DS08#prop3.1-discussion-covariance` (Fix F11)
PASS inv:orch:ext:standard-bm-slln

For each `inv:orch:*` item I checked: the node exists, the SOURCE equals the node's STATEMENT_SOURCE (except the ds08 item), the KIND is valid, and the node has at least one consumer.

### 2.3 O1: deleted records and re-pointed consumers

PASS ghm15:version-unique (deleted): `aux:version-unique` (slice A) states the same a.s. agreement of continuous versions with the same quantifiers.
PASS ext:standard-kolmogorov-centsov (deleted): no node needs it. The KC chaining is `hmp10:lemA.4#chaining`, a step with no external deps.
PASS ghm15:lem3.13 (DEPS now asm:setting, ext:base-circleavg-version, aux:version-unique; routes paper/direct; statement "R, r fixed before C" matches GHM L1104-L1110)
PASS ghm15:thm4.1.lower#reduce (aux:version-unique present; the reduction is invariant under the version choice)
PASS ghm15:lem4.2#cm-shift (aux:version-unique, ext:base-circleavg-version)
PASS ghm15:lem4.2 (asm:setting, aux:version-unique, OR of route-paper (Hewitt-Savage) and route-cm; the consumed form "positive probability ⇒ a.s." is implied by both)
PASS inv:ghm15:modification-convention (disposition `aux:version-unique, ext:base-circleavg-version`; the item text no longer refers to the deleted node)

### 2.4 O2: cross-slice edits

PASS thm:1.5#proof-lower (`red:normalize` added at L856-L857; (1.11) is for the normalized pure field and deterministic bounded X). Sufficiency of not adding `aux:version-unique`: the transfer from an arbitrary version H to the canonical one is performed inside `ghm15:thm4.1.lower#reduce`, `ghm15:lem3.13`, `thm:1.5.det` and `thm:1.5.indep`, which are reached from the roots; no additional edge is needed.
PASS lem:2.6#circleavg-continuity (edge `hmp10:prop2.1` removed; paper.txt L904-L908 says "(2.21) see GHM Lemma 3.13, which itself follows from [HMP10, Prop 2.1]", an explanation of the cited lemma, and the proof consumes only `ghm15:lem3.13`. `hmp10:prop2.1` stays reachable through `ghm15:lem3.13#route-paper`.)
FAIL lem:2.3: decision "do not add `red:normalize` to `lem:2.3`" is correct, since paper.txt L574 fixes h as the pure whole-plane GFF with h_1(0) = 0. Every chain from a GFF-plus-continuous root reaches `lem:2.3` only through a record that also depends on `red:normalize` (thm:1.5#proof-upper, prop:2.5#reduce-bounded in `prop:2.5#limits`, thm:1.5#proof-lower, thm:1.4#proof*), so this part PASSES. But `SOURCE_HYPOTHESES: setting of Section 2.1` is ambiguous and `EDGE: asm:setting ... | setting` cites the GFF-plus-continuous `asm:setting` as the carrier. (Fix F1)
PASS rem:1.9#exponents-countable: decision "do not list the global-constant child directly" is acceptable. The parent `dfg19:thm1.7.holder` has the children `#global-const`, `#metric-to-euclid` and `#countable-intersection` as DEPS, so the closure is complete; the localisation is made explicit in the node's NOTE. Listing the child is optional and not required for correctness.

### 2.5 O3: mechanical edits

PASS thm:1.8.euclid#cover-to-dimension (edge text `sum abs(S)^x`; the record has no `|` inside any EDGE)
PASS (coverage KIND edits of inv:L557:footnote-5, inv:L553:notation, inv:L295:constant-choice: `claim`/`definition`/`claim` are valid template kinds; verdicts in §2.2)
PASS (the two items added for reviewer-E's externals; see §2.2 for `inv:orch:ext:ds08-...` (FAIL, F11) and `inv:orch:ext:standard-bm-slln` (PASS))

### 2.6 O4: AUTO-16 pair-free route and its consumers

Mathematics checked against GHM L1139-L1187 and S3 §4.4. For δ ≤ ε, L = log δ^{-1}, net spacing δ^{1/(1-r)} and |z−w| ≤ 2δ, the net points satisfy |z'−w'| ≤ 4δ and

|h_δ(w) − h_{δ^{1-r}}(z)| ≤ [|h_δ(w)−h_δ(w')| + |h_{δ^{1-r}}(z')−h_{δ^{1-r}}(z)|] + |h_δ(w')−h_δ(z')| + |h_δ(z')−h_{δ^{1-r}}(z')|,

where the bracket is ≤ 2C on C̃(C) (the net-replacement step), the third term is the first-term event and the fourth is the second-term event.

- First term: Var ≤ 2·4δ/δ = 8. P(|·| ≥ ½√(10r)·L) ≤ 2exp(−(10r/4)L²/16) = δ^{cL}, superpolynomial against a net of size ≤ δ^{-8}. ✔
- Second term: P(|B_{rL}| ≥ √(10r)·L) ≤ 2δ^{(10r)/(2r)} = 2δ^5. The net has size ≲ δ^{-2/(1-r)} ≤ δ^{-4} on r < ½, so the failure is ≲ δ^{5-2/(1-r)} with 5−2/(1−r) > 1. This is ≪ δ strictly for r < ½. ✔
- Thresholds add to (½ + 1)√(10r)·L + 2C ≤ 2√(10r)·L for δ small (C fixed first). This is the paper's discrete event C'_δ and is the hypothesis of `#interpolate`. ✔
- Interpolation (re-derived): ζ_n = n^{-q}, the first limit needs q < (1−r)/r, the second q < 1/r, summability q > 1; the window is non-empty iff r < ½. The additive slack from 2√(10r)·L to 3√(10r)·L absorbs C·o_ε(1) (an additive constant, not a multiple of L). ✔ With the original 3√(10r) in the pair-free split there is no slack, so reviewer-E's change is necessary.
- The step `#net` carries C = O(1) for the same r in C̃(C,R,r): at scale δ^{1-r} the modulus gives δ^{r/2} ≤ 1. ✔

PASS ghm15:lem3.15#net
PASS ghm15:lem3.15#paper-union (literal route; `SOURCE_GAP: S3-F1` is exposed: false as written for r > 1/3)
PASS ghm15:lem3.15#pairfree-split (pure triangle inequality; DEPS `-` is acceptable, below the step threshold, but it is kept as a node to carry the 4δ hypothesis)
PASS ghm15:lem3.15#pairfree-first-term (½√(10r), variance ≤ 8 from `ghm15:lem3.13#incr-var`)
PASS ghm15:lem3.15#pairfree-second-term (a = √(10r), exponent 5 > 2/(1−r); the same-centre BM tail from `ghm15:lem3.14#same-centre-bm` with C = 0)
PASS ghm15:lem3.15#pairfree-union (threshold (½ + 1)√(10r) + 2C ≤ 2√(10r); DEPS split, first-term, second-term, net)
PASS ghm15:lem3.15#route-paper (concludes only the discrete-good event; carries SOURCE_GAP S3-F1)
PASS ghm15:lem3.15#route-pairfree (concludes only the discrete-good event; adopted route AUTO-16)
PASS ghm15:lem3.15#interpolate (its hypothesis is the discrete-good event with probability ≪ δ; it is an AND-premise of the lemma, since it sits in the lemma's DEPS and not in either route)
PASS ghm15:lem3.15 (DEPS `asm:setting, ghm15:lem3.13, ghm15:lem3.15#interpolate`; ROUTES `route-paper, route-pairfree` as OR. The lemma needs interpolate ∧ (route-paper ∨ route-pairfree), which is exactly the encoding. The conclusion 3√(10r) and "R, r fixed before ε" match GHM L1139-L1145.)
PASS ghm15:lem4.5#product (uses hmp10:lemA.3 for α > 0 and `hmp10:lemA.3#alpha-zero` for α = 0, B ↦ −B for α < 0)
PASS hmp10:lem3.3 (`hmp10:lemA.3#alpha-zero` listed; a = 0 gives factor C^l)

### 2.7 O5: orchestrator coverage items

All 22 `inv:orch:*` items are in §2.2.

## 3. Other findings

3.1 Unreachable nodes: none (252 of 252 in some root closure). Non-anchor `FROZEN_*` fields: all `-`. Exclusions: all 78 re-read; each is exposition, an attribution-only citation, an R3 hypothesis, or a result that feeds no root (GHM upper bound, `hmp10:lem3.1-upper`, DFG sharpness), and none contributes an obligation.

3.2 Cross-slice modelling gaps (the cause of §1 FAILs). Three cited properties of the whole-plane GFF circle averages are used by slices B/C but are not listed as dependencies. They are recorded as externals owned by slices E/B, so the graph under-reports the external boundary.

(a) Law of h under translation/scaling modulo additive constants (`ext:ds11-wpgff-affine-invariance`): used at paper.txt L674-L677 (Lemma 2.4 "translation invariance of the law of h (modulo additive constant)"), L886-L888 (Lemma 2.7), L1011-L1013 and L1095-L1100 (Section 4 reduction to [0,1]²). These records cite only `asm:setting` ("Axiom IV, translation invariance of whole-plane GFF modulo constants"), but it is a theorem about the GFF, not an assumption or an axiom. Only slice E's `ghm15:thm4.1.lower#reduce` lists it. (F7, F8, F9)

(b) The Brownian/Gaussian structure of circle-average increments (`ext:ds11-circleavg-bm`), cited in paper.txt L337 "[DS11 §3.1] for basic properties". `lem:3.1#independence` concludes "h_1(z) − h_{2r}(z) is centred Gaussian with variance log r^{-1} − log 2" and cites only `ext:ds11-circleavg-indep`. `thm:1.5#upper-second-moment` needs Var(h_{2r}(z) − h_1(z)) = log(2r)^{-1} (the S1-F1/F2 repair). (F2, F3, F6)

(c) Covariance of circle averages (`ext:ds11-circleavg-cov`) is needed for the uniform bound on Var(h_1(z)) over a compact (`lem:3.1#variance-bound`; the note says "needs continuity of the increment covariance") and for Var(h_{2^{-n}}(z) − h_1(0)) = n·log 2 + O(1) uniformly on [0,1]² (`lem:4.3#direct-gaussian-tail`, AUTO-12). Both cite only `asm:setting`. (F5, F6)

(d) The S1-F1 repair of (2.12) (`thm:1.5#upper-independence`) uses z ↦ h_1(z) continuous on compacts, which needs the continuous version `ext:base-circleavg-version`. It is not a dependency of that record. (F4)

3.3 `lem:2.6` conclusion is stated "with probability tending to 1 as ε → 0" (paper.txt L865-L870), but `prop:2.5#apply-lem2.6` and `prop:2.5#exponent-chain` use "a.s., δ small". The passage (monotone events in ε, countable union over bounded balls U) is exactly the unstated argument that `lem:2.3#as-from-prob` makes a SOURCE_GAP step for Lemma 2.3, and is unmarked here. (F10, note only. A new step is not required: the argument is one line, so a SOURCE_GAP note on `lem:2.6` suffices.)

3.4 Observations that need no fix:
- `ext:ms17-prop2.8` (Markov property) is cited by `red:normalize` as in the paper (L654-L656); its NOTE says it is not needed under R1. It is an external leaf with a single consumer. Keeping it is faithful to the source (see U1).
- `red:normalize` SOURCE_CONCLUSION speaks of Thm 1.5/Prop 2.5; the §3/§4 consumers (lem:3.1, lem:4.1, lem:4.3, `thm:1.8#reduce-unit-square`) use only the "h normalized" part (Weyl with random constant, S1-G1), and `thm:1.8#reduce-unit-square` has its own SOURCE_GAP for the all-X quantifiers. Edges and chains are correct.
- `thm:1.3` does not list `asm:setting` (spec §4 says every root does). The node's NOTE explains why: the statement quantifies over all γ, D, h, so listing a fixed γ, D, h would be wrong. Accepted.
- thm:1.4 range check: F(ℓ) = ξQℓ − ξ²ℓ²/2 satisfies F(d_γ) = F(4d_γ/γ²) = 2 and F > 2 strictly between, F increasing up to ℓ = Qd_γ/γ < 4d_γ/γ². So the repaired range (0, 4d_γ/γ²) of AUTO-11 supports both "dim^γ ≤ d_γ" and the root-selection in `cor:1.6#select-root` (smaller root α*/ξ ≤ γ/ξ = d_γ < Q/ξ).
- AUTO-12 re-route (`lem:4.3#route-direct`): g(n) = (m − nξQ)²/(2ξ²n) is decreasing in n on n ≤ tm < m/(ξQ), so the sum over n ≤ tm is dominated by n = ⌊tm⌋; route-paper and route-direct are alternatives for `lem:4.3#prob-all-scales` (consumed by `#sum-scales`). The structure is correct.
- Cor 1.10/1.11 arithmetic re-derived: h(1) = (4+√15)/6; ξQ = 5/6 so 2 < 12/5 and h(2) = (3+2√2)/3.

## 4. Fixes

### F1 lem:2.3
```
SOURCE_HYPOTHESES: h a whole-plane GFF with the additive constant fixed by h_1(0) = 0 (paper.txt L574; the pure normalized field, not the GFF-plus-continuous field of asm:setting) with its jointly continuous circle-average version; rho in (0,1/2); X bounded Borel. Every consumer chain from a GFF-plus-continuous root reaches this lemma through red:normalize.
DEPS: asm:setting, ghm15:lem3.15, lem:2.3#as-from-prob
EDGE: asm:setting | source/paper.txt#sec2.1-setting@L574-L576 | field part only: the whole-plane GFF h with h_1(0)=0 of Section 2.1; the continuous part of asm:setting is removed by red:normalize before this lemma is used
EDGE: ghm15:lem3.15 | source/paper.txt#lem2.3-intro@L617-L618 | "immediate consequence of [GHM15, Lemma 3.15]"
EDGE: lem:2.3#as-from-prob | source/paper.txt#lem2.3-intro@L617-L618 | passage from probability to almost sure with random delta
```

### F2 lem:3.1#independence
```
DEPS: ext:ds11-circleavg-indep, ext:ds11-circleavg-bm, asm:setting, red:normalize
EDGE: ext:ds11-circleavg-indep | source/paper.txt#lem-3.1-independence@L1029-L1030 | circle-average increment independent of the field minus its circle average inside the ball [DS11, Section 3.1]
EDGE: ext:ds11-circleavg-bm | source/paper.txt#lem-3.1-independence@L1029-L1030 | t -> h_{e^-t}(z) - h_1(z) is a standard Brownian motion, so h_1(z)-h_{2r}(z) is centred Gaussian with variance log(r^-1) - log 2
EDGE: asm:setting | source/paper.txt#lem-3.1-independence@L1030-L1033 | Axioms II (locality) and III (Weyl scaling) of the LQG metric, with a random additive constant h_{2r}(z)
EDGE: red:normalize | source/paper.txt#lem-3.1-independence@L1029-L1029 | normalization h_1(0)=0 and whole-plane GFF law
```

### F3 thm:1.5#upper-second-moment
```
DEPS: eq:2.3, ext:standard-gaussian-tail, ext:ds11-circleavg-bm
EDGE: eq:2.3 | source/paper.txt#proof-upper-eq2.14@L811-L822 | m, M bound the exponential on the event and enter the tail
EDGE: ext:standard-gaussian-tail | source/paper.txt#proof-upper-eq2.15@L823-L831 | Gaussian tail bound for the centred part of h_{2r_i}(z_i)/log(1/2r_i)
EDGE: ext:ds11-circleavg-bm | source/paper.txt#proof-upper-eq2.15@L823-L831 | in the S1-F1/F2 repair the Gaussian is a = h_{2r}(z)-h_1(z), a Brownian increment of variance log(2r)^-1
```

### F4 thm:1.5#upper-independence
```
DEPS: ext:ds11-circleavg-indep, asm:setting, ext:base-circleavg-version
EDGE: ext:ds11-circleavg-indep | source/paper.txt#proof-upper-eq2.12@L787-L788 | cited independence of circle average and lateral field
EDGE: asm:setting | source/paper.txt#proof-upper-eq2.12@L788-L792 | Axioms II and III: internal metric is a measurable function of (h - h_{2r_i}(z_i)) on B_{2r_i}(z_i)
EDGE: ext:base-circleavg-version | source/paper.txt#proof-upper-eq2.12@L787-L792 | S1-F1 repair: z -> h_1(z) is continuous on compacts, so sup of abs(h_1(z)) over B_1(X) is a.s. finite and absorbed into o_delta(1)
```

### F5 lem:3.1#variance-bound
```
DEPS: asm:setting, red:normalize, ext:ds11-circleavg-cov
EDGE: asm:setting | source/paper.txt#lem-3.1-variance-bound@L1047-L1048 | h is a whole-plane GFF so circle averages are jointly Gaussian
EDGE: red:normalize | source/paper.txt#lem-3.1-variance-bound@L1047-L1048 | normalization h_1(0)=0 makes h_1(z) a centred Gaussian increment
EDGE: ext:ds11-circleavg-cov | source/paper.txt#lem-3.1-variance-bound@L1047-L1048 | covariance of circle averages, continuous in z, gives Var(h_1(z)) bounded uniformly on compact K
```

### F6 lem:4.3#direct-gaussian-tail
```
DEPS: red:normalize, asm:setting, ext:standard-gaussian-tail, ext:ds11-circleavg-bm, ext:ds11-circleavg-cov
EDGE: red:normalize | source/paper.txt#lem-4.3-direct-gaussian-tail@L1304-L1312 | h_1(0)=0 a.s., so the Gaussian is h_{2^{-n}}(z)-h_1(0)
EDGE: asm:setting | source/paper.txt#lem-4.3-direct-gaussian-tail@L1304-L1312 | the whole-plane GFF h of the setting
EDGE: ext:standard-gaussian-tail | source/paper.txt#lem-4.3-direct-gaussian-tail@L1304-L1312 | Gaussian upper tail bound
EDGE: ext:ds11-circleavg-bm | source/paper.txt#lem-4.3-direct-gaussian-tail@L1304-L1312 | h_{2^{-n}}(z)-h_1(z) is a Brownian increment of variance n log 2
EDGE: ext:ds11-circleavg-cov | source/paper.txt#lem-4.3-direct-gaussian-tail@L1304-L1312 | covariance gives Var(h_1(z)) bounded uniformly in z in [0,1]^2, hence Var(h_{2^{-n}}(z)-h_1(0)) = n log 2 + O(1)
```

### F7 lem:2.4#general-centre
```
DEPS: lem:2.4#instantiate, asm:setting, ext:ds11-wpgff-affine-invariance
EDGE: lem:2.4#instantiate | source/paper.txt#proof-lem2.4-centre@L674-L677 | case z = 0
EDGE: asm:setting | source/paper.txt#proof-lem2.4-centre@L674-L677 | Axiom IV (translation) and Weyl scaling for the metric
EDGE: ext:ds11-wpgff-affine-invariance | source/paper.txt#proof-lem2.4-centre@L674-L677 | translation invariance of the law of h modulo additive constant: h(.+z)-h_{2r}(z) has the law of h-h_{2r}(0)
```

### F8 lem:2.7#general-centre
```
DEPS: lem:2.7#instantiate, asm:setting, ext:ds11-wpgff-affine-invariance
EDGE: lem:2.7#instantiate | source/paper.txt#proof-lem2.7-centre@L886-L888 | case z = 0
EDGE: asm:setting | source/paper.txt#proof-lem2.7-centre@L886-L888 | Axiom IV (translation) for the metric
EDGE: ext:ds11-wpgff-affine-invariance | source/paper.txt#proof-lem2.7-centre@L886-L888 | translation invariance of the law of h modulo additive constant, uniform in z
```

### F9 thm:1.8#reduce-unit-square
```
DEPS: asm:setting, red:normalize, thm:1.8#bounds-monotone, ext:standard-hausdorff-measure, def:dimQ, aux:ballcontent, ext:ds11-wpgff-affine-invariance
EDGE: asm:setting | source/paper.txt#thm-1.8-reduce-unit-square@L1095-L1100 | Axioms III (Weyl) and IV (translation, dilation) for a countable family of translations
EDGE: red:normalize | source/paper.txt#thm-1.8-reduce-unit-square@L1095-L1096 | normalization of h (Weyl with random constants, S1-G1)
EDGE: thm:1.8#bounds-monotone | source/paper.txt#thm-1.8-reduce-unit-square@L1098-L1100 | dim(X) = sup_j dim(X_j) and monotone bounds give the claim for X from the claims for X_j
EDGE: ext:standard-hausdorff-measure | source/paper.txt#thm-1.8-reduce-unit-square@L1096-L1100 | countable stability of dimension for the pieces z_j+[0,1]^2
EDGE: def:dimQ | source/paper.txt#thm-1.8-reduce-unit-square@L1096-L1100 | dimγ(X) = sup_j dimγ(X cap (z_j+[0,1]^2)) for the quantum dimension of the frozen definition
EDGE: aux:ballcontent | source/paper.txt#thm-1.8-reduce-unit-square@L1096-L1100 | dim0 as the paper ball-content dimension identified with dimH (AUTO-2) for the same countable-stability step
EDGE: ext:ds11-wpgff-affine-invariance | source/paper.txt#thm-1.8-reduce-unit-square@L1096-L1100 | each translate h(.+z_j) minus its additive constant is again a normalized whole-plane GFF (translation and scale invariance of the law modulo constants)
```

### F10 lem:2.6
```
NOTE: SOURCE_GAP: P-to-a.s. (not stated in the source): the conclusion is in probability, but the events {(2.17) holds for all z in U and r in (0,eps]} increase as eps decreases, so a.s. there is a random eps; taking U = B_n(0) for n in N gives a.s. for every bounded U. Consumers prop:2.5#apply-lem2.6 and prop:2.5#exponent-chain use this a.s. form (same argument as lem:2.3#as-from-prob).
```

### F11 inv:orch:ext:ds08-circleavg-cov-zero-boundary
```
SOURCE: external:DS08#prop3.1-discussion-covariance
```

## 5. Unresolved questions

U1. `ext:ms17-prop2.8` is cited by the paper for the Markov-property coupling with a zero-boundary GFF, but under R1 (U = ℂ) the Weyl reduction in `red:normalize` does not need it (S1 §5.5, and the node's NOTE). Should the external stay on the boundary (faithful to the source, one more leaf for the Lean side to discharge or ignore), or be removed together with its coverage item?

U2. `ext:ds08-*` (HMP's label) and `ext:ds11-*` are the same Duplantier-Sheffield paper (arXiv 2008, Invent. Math. 2011). Do you want one canonical external family (rename ds08 to ds11 and keep the "zero-boundary" distinction in the title)?

U3. (1.11) for α < 0 and α = 0 has no source text. GHM Thm 4.1 is stated and proved for α > 0 and zero-boundary only, and the paper cites it for α ∈ [−2,2] and the whole plane. The graph models both extensions as in-project steps (`#reduce`, `hmp10:lemA.3#alpha-zero`, AUTO-17). Is that the intended reading of the paper's citation?

U4. In the paper the proof of Lemma 2.2 applies Lemma 2.3 with ρ = ζ² for ζ ∈ (0,1), but Lemma 2.3 holds only for ρ < 1/2 (AUTO-16 keeps (0,1/2)). The graph records "ζ < 1/√2" (S1-P6a) in the hypotheses, and only ζ → 0 matters. No fix inside the graph is needed. Please confirm the author is content with the repaired range in the frozen text, since the paper statement as printed is ambiguous.
