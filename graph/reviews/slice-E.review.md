# Slice E topology review (reviewer-E/sonnet)

Reviewer: reviewer-E/sonnet. Scope: slice E, the secondary inputs: the `ghm15:*`, `hmp10:*` and `dfg19:thm1.7.holder*` records plus the E-owned `ext:*` leaves. Their sources are the pinned secondary papers `source/secondary/1512.01223/tex/brownian_motion_kpz.tex` (GHM15), `source/secondary/0902.3842/tex/aop498.tex` (HMP10) and `source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex` (DFGPS).

Spans re-read:
- GHM15 L1100-L1190 (Lemmas 3.13-3.15) and L1228-L1460 (Thm 4.1, Lemma 4.2, perfect points, Lemmas 4.5/4.6, lower-bound proof).
- HMP10 L595-L730 (Prop 2.1), L836-L850 (Markov property), L975-L1070 (perfect points, Lemma 3.2, Lemma 3.3 statement), L1134-L1150 (Lemma 3.4 statement), L2030-L2072 (Lemma A.3) and L2140-L2262 (Lemma A.4).
- DFGPS L425-L470 (Thm 1.5, Thm 1.7), L2240-L2260 and L2376-L2397 (Prop 3.18 and its proof).
- Source audits: S3.md in full for §2, §3.4, §3.5, §4.1-4.4, §5 and findings P7/P8/P11; S2.md §5.5.
- Also `graph/EXTRACTION_SPEC.md`, `ERRATA.md` (AUTO-16..18), and `graph/reviews/slice-B.review.md` for context.
- The merged `DEPGRAPH.md` and `DEPGRAPH_COVERAGE.md`: all 73 records with `EXTRACTOR: extractor-E/sonnet` (57 non-external, 16 externals) and all 66 coverage items by `extractor-E/sonnet`.
- All consumer edges from the A/B/C slices into E nodes (see §4).

Mechanical checks (scripted, all pass):
- Every DEPS/ROUTES target resolves to an existing node.
- Every DEPS/ROUTES entry has exactly one EDGE line, and no EDGE line lacks a DEPS/ROUTES entry.
- Every `ROUTE_FOR` is matched by the target's ROUTES.
- All FROZEN_* fields are `-` (no E node is an anchor).
- All EDGE locators have the form `path#anchor@Lx-Ly`.

Locator audit, as requested:
- `review/source-audit/S3.md#sec3.4@L116-L159` and `#sec3.5@L160-L174` are exact section ranges, and the content is the right one: §3.5 is the CM zero-one route, §3.4 steps 5-8 are the distance form, moments, weak limit and energy.
- `review/source-audit/S2.md#sec5.5@L199-L206` is correct for steps (1)-(4) (L207 is only Q1).
- Where an actual source text exists, the PROOF_SOURCE should be the source text and not the audit. This is wrong for `ghm15:thm4.1.lower#moments` and `#positive-prob` (GHM L1421-L1449 exists) and for `dfg19:thm1.7.holder#apply-prop3.18` / the theorem node (DFG L2391). It is also wrong for all five `pairfree-*` nodes and `route-pairfree`, whose PROOF_SOURCE points at GHM L1157-L1164 (the paper's literal union bound, which does not contain the triangle split). The correct locator is `S3.md#sec4.4@L233-L235`.
- Orchestrator-copied STATEMENT_SOURCE-into-PROOF_SOURCE cases not listed in this section's Fixes are right.

Tally: nodes 47 PASS / 26 FAIL (73 reviewed); coverage items 64 PASS / 2 FAIL (66 reviewed). Fixes: F1-F5, F7-F23, F25-F32 (F6 and F24 are unused numbers; F8 is a duplicate-node recommendation). Two new externals (`ext:standard-bm-slln`, `ext:ds08-circleavg-cov-zero-boundary`), one new step (`hmp10:lemA.3#alpha-zero`), two new coverage items, and one external to delete (`ext:standard-kolmogorov-centsov`).

Most important failures:
1. `ghm15:version-unique` duplicates `aux:version-unique` (finding in F8).
2. The AUTO-16 pair-free route has inconsistent constants. Its discrete-good event uses 3 sqrt(10r) while the interpolation (and the paper's own discrete event) needs a strictly smaller threshold (2 sqrt(10r)). The first-term and second-term thresholds also do not add up to the stated total. The route nodes also claim to conclude the whole lemma (F10-F16).
3. The alpha = 0 branch (needed by Thm 1.5 at alpha = 0) has no node. HMP Lemma A.3 and Lemma 3.3 are stated for mu, a > 0 (F4, F5, F18).
4. `ghm15:lem4.5#cone-event` cites Borel-Cantelli for what is the a.s. law of large numbers for BM (F17).
5. `hmp10:prop2.1#moment-bound` uses a whole-plane covariance external for a zero-boundary field. `ext:ds11-circleavg-cov` states a covariance formula that is false for intersecting circles (F2, F26).
6. The CM zero-one route (AUTO-18) needs a measurable witness event G that `ghm15:thm4.1.lower#positive-prob` does not export (F21, F23).
7. `dfg19:thm1.7.holder#metric-to-euclid` drops the localisation of D_h-balls into a compact set (S1-G8). The theorem record's SOURCE_CONCLUSION adds proof-level consequences to the DFGPS statement (F25, F28).
8. Both DFG-side edges and `hmp10:lem3.4` are mislabelled (F3, F27, F7).

## 1. Node verdicts

PASS hmp10:lemA.4
FAIL hmp10:lemA.4#chaining: the proof is written out in full, so the dependency on `ext:standard-kolmogorov-centsov` is unnecessary (the source calls it a template), and the quantifiers drop zeta > 1/alpha, gamma < beta/alpha which the chaining sum needs (Fix F1)
PASS hmp10:prop2.1
FAIL hmp10:prop2.1#moment-bound: the source field is the zero-boundary GFF (Green function and harmonic extension psi), but the dependency `ext:ds11-circleavg-cov` is stated for the whole-plane field: carrier mismatch (Fix F2)
PASS hmp10:lemA.3#girsanov
PASS hmp10:lemA.3#tube-constant
PASS hmp10:lemA.3
FAIL hmp10:lem3.2: conclusion is in HMP normalisation (B(z,t)/t -> sqrt(2a)) but the consumer needs membership in `def:thickPts` (H(eps,z)/log eps^-1 -> alpha); no dependency on `def:thickPts` (Fix F3)
FAIL hmp10:lem3.3: hypotheses say a in (0,2], but the alpha = 0 case (Thm 1.5 at alpha = 0, S3-P8) needs a = 0; the dropped-event lower bounds then come from the new tube bound, not from Lemma A.3 (Fix F4)
PASS hmp10:lem3.3#annulus-indep
FAIL hmp10:lem3.4: the record's hypotheses and conclusion (moment bounds on nu_n, P(G)>0, weak limit) are the proof of the lemma, not its statement (HMP states P[nu_{2-a}(T^C(a;U))=infinity]=1). The proof-level ingredients are presented as hypotheses of a "lemma" (Fix F7)
FAIL ghm15:version-unique: duplicates `aux:version-unique` (slice A). Spurious dependency on `ext:base-circleavg-version` (uniqueness needs no existence) and narrower hypotheses (pure GFF) (Fix F8)
PASS ghm15:lem3.13#exponent-matching
PASS ghm15:lem3.13#abscont-transfer
PASS ghm15:lem3.13#incr-var
PASS ghm15:lem3.13#incr-moment
PASS ghm15:lem3.13#route-paper
PASS ghm15:lem3.13#route-direct
FAIL ghm15:lem3.13: DEPS point at the duplicate `ghm15:version-unique` (Fix F9)
PASS ghm15:lem3.14#same-centre-bm
PASS ghm15:lem3.14#shift-continuity
PASS ghm15:lem3.14
PASS ghm15:lem3.15#net
PASS ghm15:lem3.15#paper-union
FAIL ghm15:lem3.15#pairfree-split: PROOF_SOURCE (GHM L1157-L1164, the literal union-bound text) does not contain the split; hypotheses should be net points (Fix F10)
FAIL ghm15:lem3.15#pairfree-first-term: threshold (3/2) sqrt(10r) plus second-term threshold 3 sqrt(10r) is 4.5 sqrt(10r), not the discrete threshold of the lemma; Var <= 8 is for net pairs at distance <= 4 delta but the hypotheses say |z-w| <= 2 delta; wrong PROOF_SOURCE (Fix F11)
FAIL ghm15:lem3.15#pairfree-second-term: a = 3 sqrt(10r) is the constant of the final lemma, but the discrete-good event must be strictly below it (the paper's discrete event uses 2 sqrt(10r)) or the interpolation cannot absorb the additive C o(1) (Fix F12)
FAIL ghm15:lem3.15#pairfree-union: conclusion states the 3 sqrt(10r) threshold for C'_delta; this is inconsistent with the interpolation step and with the first/second-term thresholds (Fix F13)
FAIL ghm15:lem3.15#route-paper: SOURCE_CONCLUSION "as ghm15:lem3.15" but the route yields only the discrete-good estimate; interpolation and Lemma 3.13 are separate DEPS of the lemma (Fix F14)
FAIL ghm15:lem3.15#route-pairfree: same conclusion defect; PROOF_SOURCE should be the audit S3 section 4.4 (Fix F15)
FAIL ghm15:lem3.15#interpolate: the discrete-good hypothesis does not state its threshold (2 sqrt(10r)); that slack is what absorbs C o_eps(1) (Fix F16)
PASS ghm15:lem3.15
PASS ghm15:def-perfect
FAIL ghm15:lem4.5#cone-event: cites `ext:standard-borel-cantelli` for "B_t/t -> 0 a.s.", which is the strong law for Brownian motion, not Borel-Cantelli; wrong external (Fix F17)
FAIL ghm15:lem4.5#product: alpha = 0 is in scope but the factors for alpha = 0 are not supplied by `hmp10:lemA.3` (mu > 0 only) (Fix F18)
PASS ghm15:lem4.5
PASS ghm15:lem4.6
PASS ghm15:lem4.6#distance-form
FAIL ghm15:thm4.1.lower#reduce: DEPS point at the duplicate `ghm15:version-unique` (Fix F19)
PASS ghm15:thm4.1.lower#frostman-energy
FAIL ghm15:thm4.1.lower#moments: PROOF_SOURCE should be the GHM text L1421-L1445 (it exists), not the audit (Fix F20)
PASS ghm15:thm4.1.lower#energy-dim
FAIL ghm15:thm4.1.lower#positive-prob: (a) EDGE to `hmp10:lem3.2` cites L1356-L1359 (where perfect-contain is produced), but the use site is L1449; (b) the conclusion does not export the measurable event G = limsup G_n that the CM zero-one route needs; (c) PROOF_SOURCE (Fix F21)
FAIL ghm15:lem4.2#cm-shift: DEPS point at the duplicate `ghm15:version-unique` (Fix F22)
PASS ghm15:lem4.2#cm-saturation
PASS ghm15:lem4.2#route-paper
PASS ghm15:lem4.2#route-cm
FAIL ghm15:lem4.2: the consumed form is stated without the measurable-witness hypothesis the CM route needs (premise G of `#cm-saturation` is not discharged anywhere in DEPS); DEPS point at the duplicate `ghm15:version-unique` (Fix F23)
PASS ghm15:thm4.1.lower#conclude
PASS ghm15:thm4.1.lower
FAIL dfg19:thm1.7.holder#apply-prop3.18: EDGE locators cite where the producers are stated (thm-metric-scaling, prop-holder-uniform), not the consumer use site; PROOF_SOURCE L2384-L2386 is the proof of Prop 3.18 itself, not the passage from Prop 3.18 to Thm 1.7 (L2391) (Fix F27)
PASS dfg19:thm1.7.holder#reduce-normalized
PASS dfg19:thm1.7.holder#borel-cantelli
PASS dfg19:thm1.7.holder#countable-intersection
PASS dfg19:thm1.7.holder#global-const
FAIL dfg19:thm1.7.holder#metric-to-euclid: radius-form claims a ball statement but derives only u,v in K_j; the localisation "D_h-balls of small radius around K_j stay in K_{j+1}" (S1-G8; D_h-bounded implies Euclid-bounded) is missing and the consumer `prop:2.5#holder-step` relies on it (Fix F28)
FAIL dfg19:thm1.7.holder: SOURCE_CONCLUSION adds derived consequences (C_j, delta_j, eps-form) to the DFGPS statement, which says only that the identity map and its inverse are locally Holder for every exponent below xi(Q-2), resp. 1/(xi(Q+2)); hypotheses say "strong" where the source says weak (Fix F25)
PASS ext:dfg19-prop3.18
PASS ext:dfg19-thm1.5
PASS ext:standard-frostman-borel
PASS ext:standard-mass-distribution
FAIL ext:standard-kolmogorov-centsov: becomes an orphan once F1 removes its only consumer (feeds no root; delete) (Fix F1)
PASS ext:standard-paley-zygmund
PASS ext:standard-prokhorov
PASS ext:standard-hewitt-savage
PASS ext:base-zero-one-ratshift
PASS ext:standard-bm-tube
PASS ext:standard-girsanov-cm
PASS ext:ds11-circleavg-bm
FAIL ext:ds11-circleavg-cov: the stated formula Cov(h_r(z),h_s(w)) = -log max(r,s,abs(z-w)) is false for intersecting circles (abs(r-s) < abs(z-w) < r+s), which is exactly the regime of `ghm15:lem3.13#incr-var` (r=s=delta, abs(z-w) <= 4 delta) (Fix F26)
PASS ext:standard-gaussian-moments
PASS ext:ig1-prop3.2
PASS ext:ds11-wpgff-affine-invariance

## 2. Coverage verdicts

FAIL inv:ghm15:modification-convention: the disposition should be `aux:version-unique` (plus `ext:base-circleavg-version`), not `ghm15:version-unique` (Fix F30)
PASS inv:ghm15:lem3.13
PASS inv:ghm15:lem3.13-proof
PASS inv:ghm15:lem3.14
PASS inv:ghm15:lem3.14-proof
PASS inv:ghm15:lem3.15
PASS inv:ghm15:lem3.15-proof-discrete
PASS inv:ghm15:lem3.15-proof-interpolation
PASS inv:ghm15:prop3.16
PASS inv:ghm15:def-thick-points
PASS inv:ghm15:thm4.1
PASS inv:ghm15:thm4.1-upper-emptiness
PASS inv:ghm15:thm4.1-closed-reduction
PASS inv:ghm15:sec4-const-remark
PASS inv:ghm15:lem4.2
PASS inv:ghm15:lem4.2-proof
PASS inv:ghm15:sec4.1-upper-intro
PASS inv:ghm15:lem4.3
PASS inv:ghm15:lem4.3-proof
PASS inv:ghm15:lem4.4
PASS inv:ghm15:lem4.4-proof
PASS inv:ghm15:thm4.1-upper-proof
PASS inv:ghm15:lower-setup
PASS inv:ghm15:def-perfect
PASS inv:ghm15:perfect-contain
PASS inv:ghm15:lem4.5
PASS inv:ghm15:lem4.5-proof
PASS inv:ghm15:lem4.6
PASS inv:ghm15:lem4.6-remark
PASS inv:ghm15:lower-frostman
PASS inv:ghm15:lower-moments
PASS inv:ghm15:lower-weak-limit
PASS inv:ghm15:lower-energy-dim
PASS inv:ghm15:lower-zero-one-conclusion
PASS inv:ghm15:sec5-dimH-proof
PASS inv:hmp10:prop2.1
PASS inv:hmp10:prop2.1-proof
PASS inv:hmp10:lemA.4
PASS inv:hmp10:lemA.4-proof
PASS inv:hmp10:lem3.1-upper
PASS inv:hmp10:prop-thick-bm
PASS inv:hmp10:prop-markov
PASS inv:hmp10:lem3.2
PASS inv:hmp10:lem3.2-proof
PASS inv:hmp10:lem3.3
PASS inv:hmp10:lem3.3-proof
PASS inv:hmp10:lem3.4
PASS inv:hmp10:lem3.4-proof-weaklimit
PASS inv:hmp10:lem3.4-infinite-a0
PASS inv:hmp10:conformal-invariance
PASS inv:hmp10:thm1-intro
PASS inv:hmp10:lemA.1-2
PASS inv:hmp10:lemA.3
PASS inv:hmp10:lemA.3-proof
PASS inv:hmp10:lemA.5
PASS inv:hmp10:appendix-area-distortion
PASS inv:dfg19:thm1.7-holder
PASS inv:dfg19:thm1.7-sharpness
PASS inv:dfg19:lem-no-holder-proof
PASS inv:dfg19:thm1.7-values
PASS inv:dfg19:thm1.7-intuition
PASS inv:dfg19:prop3.18
PASS inv:dfg19:prop3.18-proof
PASS inv:dfg19:lem3.20-3.22
PASS inv:dfg19:thm1.5
FAIL inv:dfg19:thm1.7-assembly: SOURCE L2384-L2386 is the proof of Prop 3.18 and overlaps `inv:dfg19:prop3.18-proof` (L2255-L2386) with a different disposition; the passage from Prop 3.18 to Thm 1.7 is the single sentence at L2391 (Fix F30)
NEW inv:hmp10:def-perfect: missing item for the HMP definitions (E_m, F_m, n-perfect, C_n(a), P(a), s_n, t_n, gamma_n) at aop498.tex L975-L1058, which `ghm15:def-perfect` models; no inventory item covers them (Fix F31)
NEW inv:ghm15:alpha-zero-branch: GHM says "Fix alpha > 0" (L1345); the alpha = 0 case needed by Thm 1.5 has no source text and no item (Fix F32)

Missing-claim check: the following unit has no coverage item and no node, and each is an exclusion by AUTO-17 or spec §7 anyway: GHM section 5 (item `inv:ghm15:sec5-dimH-proof`), HMP Lemmas A.1/A.2/A.5, the conformal-invariance section.

## 3. Fixes

### F1 hmp10:lemA.4#chaining

The proof (HMP L2176-L2259) is written out in full, including the counting 2^((i+1)(d+1)-T), the moment sum O(2^(-i beta)) and the telescoping. "Almost exactly the same as the usual proof" is a pointer to the template, not an invoked theorem, and the standard theorem does not imply the scale-dependent statement. So remove the dependency. The sum over T converges only for alpha*zeta > 1 and the sum of 2^(gamma i) K_i only for gamma < beta/alpha, so state them. Delete the EDGE line(s) to `ext:standard-kolmogorov-centsov`. Then `ext:standard-kolmogorov-centsov` has no consumer: delete its record (it feeds no root).

```
SOURCE_QUANTIFIERS: alpha,beta fixed; zeta > 1/alpha; gamma in (0,beta/alpha); T, n, i natural numbers; pairs a,b in dyadic grid R_n^T
DEPS: -
NOTE: Source asserts "almost exactly the same as the usual proof" and then writes it out; the quantitative scale-dependent count (2^((i+1)(d+1)-T) pairs, 2^((T-i)(d+1+beta)) normalisation) is the substantive step. zeta > 1/alpha makes the sum over T converge; gamma < beta/alpha makes sum 2^(gamma i) K_i converge in L^alpha. No external is invoked.
```

### F2 hmp10:prop2.1#moment-bound

The field in the source statement and proof is the zero-boundary GFF on a bounded smooth domain: the covariance is G(x,y) with the harmonic extension psi_r^z (HMP L652-L690). `ext:ds11-circleavg-cov` is the whole-plane normalised statement. Introduce a separate external for the zero-boundary covariance (complete record below) and re-point.

```
DEPS: ext:ds08-circleavg-cov-zero-boundary, ext:standard-gaussian-moments
EDGE: ext:ds08-circleavg-cov-zero-boundary | source/secondary/0902.3842/tex/aop498.tex#prop-holder-proof@L652-L665 | covariance of zero-boundary circle averages is xi_r^z = tau_r^z - psi_r^z (DS08 discussion after Prop 3.1); harmonic extension derivatives O(1/r) by the maximum principle
EDGE: ext:standard-gaussian-moments | source/secondary/0902.3842/tex/aop498.tex#prop-holder-proof@L718-L725 | second moment bound upgrades to alpha-th moment by Gaussianity
```

### F2b new ext:ds08-circleavg-cov-zero-boundary

```
NODE: ext:ds08-circleavg-cov-zero-boundary
KIND: external
TITLE: [DS08, discussion after Prop 3.1]: Green-function covariance of circle averages of a zero-boundary GFF on a bounded smooth domain U: E F(z,r)F(w,s) = (eta(z,r), -Delta^-1 eta(w,s)) with -Delta^-1 eta(z,r)(y) = -log max(r,abs(z-y)) - psi_r^z(y)
STATEMENT_SOURCE: external:DS08#prop3.1-discussion-covariance
PROOF_SOURCE: -
CONTRACT_ID: E.ext_ds08_circleavg_cov_zero_boundary
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: U bounded domain with smooth boundary; F zero-boundary GFF on U; circles D(z,r), D(w,s) contained in U
SOURCE_QUANTIFIERS: as stated in the cited source
SOURCE_CONCLUSION: Cov(F(z,r),F(w,s)) = integral of xi_s^w over the circle of radius r around z, with xi_r^z = tau_r^z - psi_r^z, tau_r^z(y) = -log max(r,abs(z-y)), psi_r^z the harmonic extension of tau_r^z from the boundary
CONSTANT_SCOPE: as in the cited source
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: reviewer-E/sonnet (proposed)
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Only needed on the paper route of ghm15:lem3.13 (via hmp10:prop2.1). Not in the base (no zero-boundary GFF there). The route-direct avoids it.
```

### F3 hmp10:lem3.2

Add `def:thickPts` and state the conclusion in the normalisation the consumers use. The HMP lemma gives B(z,t)/t -> sqrt(2a) where B(z,t) = sqrt(2 pi) F(z,e^-t) in HMP normalisation; GHM normalises so that alpha = sqrt(2a) and the version is H.

```
SOURCE_CONCLUSION: z is an a-thick point in the HMP normalisation: lim_{t->infinity} B(z,t)/t = sqrt(2a); in the GHM normalisation alpha = sqrt(2a) this is z in thickPts(H, alpha), i.e. lim_{eps->0} H(eps,z)/log eps^-1 = alpha
DEPS: ext:base-circleavg-version, ghm15:def-perfect, def:thickPts
EDGE: ext:base-circleavg-version | source/secondary/0902.3842/tex/aop498.tex#lem-perfect-subset-thick-proof@L1031-L1053 | spatial continuity of the circle-average version in z at fixed t is used to pass z_{n_k} -> z
EDGE: ghm15:def-perfect | source/secondary/0902.3842/tex/aop498.tex#lem-perfect-subset-thick-proof@L1031-L1040 | definitions of E_m, F_m, E^n(z), P(a)
EDGE: def:thickPts | source/secondary/0902.3842/tex/aop498.tex#lem-perfect-subset-thick-proof@L1049-L1053 | the final line concludes membership in the thick-point set; this is the carrier the consumers (thm:1.5 lower bound) use
```

### F4 hmp10:lem3.3

```
SOURCE_HYPOTHESES: z,w in H=[0,1]^2; l with w in S(z,s_l)\S(z,s_{l+1}); n>=l; a in [0,2] (alpha in [-2,2]; a=0 uses the tube bound hmp10:lemA.3#alpha-zero); E^n the perfect-point events
DEPS: hmp10:lem3.3#annulus-indep, hmp10:lemA.3, hmp10:lemA.3#alpha-zero, ghm15:def-perfect
EDGE: hmp10:lem3.3#annulus-indep | source/secondary/0902.3842/tex/aop498.tex#lem-two-point-proof@L1076-L1085 | independence of the retained families after dropping E_j(w), j in {l-1,l,l+1}, and E_i(z), i<=l+1
EDGE: hmp10:lemA.3 | source/secondary/0902.3842/tex/aop498.tex#lem-two-point-proof@L1086-L1100 | lower bounds P(E_m) >= C exp((a/2) sqrt(log m))/m^a for the dropped events when a>0
EDGE: hmp10:lemA.3#alpha-zero | source/secondary/0902.3842/tex/aop498.tex#lem-two-point-proof@L1086-L1100 | for a=0 the dropped events have probability >= c, giving the factor C^l
EDGE: ghm15:def-perfect | source/secondary/0902.3842/tex/aop498.tex#lem-two-point@L1059-L1070 | definitions of E^n(z), S_l(z) (same events as GHM, up to the normalisation alpha = sqrt(2a))
```

### F5 new hmp10:lemA.3#alpha-zero

```
NODE: hmp10:lemA.3#alpha-zero
KIND: step
TITLE: alpha = 0 tube bound: P(max_{0<=t<=T} abs(B(t)) <= sqrt T) >= c > 0 for T >= 1 (replaces Lemma A.3 when mu = 0)
STATEMENT_SOURCE: source/secondary/0902.3842/tex/aop498.tex#lem-bm_bound@L2033-L2045
PROOF_SOURCE: review/source-audit/S3.md#P8@L289-L289
CONTRACT_ID: E.hmp10_lemA_3_alpha_zero
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: B standard BM; T >= 1
SOURCE_QUANTIFIERS: T >= 1 fixed; c absolute
SOURCE_CONCLUSION: P(max_{0<=t<=T} abs(B(t)) <= sqrt T) >= c := P(max_{[0,1]} abs(B) <= 1) > 0 (Brownian scaling is monotone in T since the barrier sqrt T grows)
CONSTANT_SCOPE: c absolute
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:standard-bm-tube
ROUTES: -
ROUTE_FOR: -
EDGE: ext:standard-bm-tube | review/source-audit/S3.md#P8@L289-L289 | positivity of the BM tube probability; scaling removes T
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: reviewer-E/sonnet (proposed)
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-P8. GHM says "Fix alpha > 0" and HMP A.3 needs mu > 0, but Thm 1.5 is needed at alpha = 0 (Cor 1.6 at dim^0 X = 0 only trivially). HMP treats a = 0 only via Fubini for Lebesgue measure, which does not cover Borel A. Not in the source.
```

### F7 hmp10:lem3.4

The HMP lemma states P[nu_{2-a}(T^C(a;U)) = infinity] = 1 (for the HMP perfect points); what GHM uses is the first half of its proof (HMP L1146-L1211). Make the record a step with the proof lines as source so the statement fields are not a re-statement of an HMP theorem.

```
KIND: step
TITLE: Weak-limit argument inside the proof of HMP Lemma 3.4: positive probability of a finite-energy measure supported on the perfect points (the usual argument cited by GHM L1445)
STATEMENT_SOURCE: source/secondary/0902.3842/tex/aop498.tex#lem-lower-bound-proof@L1146-L1211
PROOF_SOURCE: source/secondary/0902.3842/tex/aop498.tex#lem-lower-bound-proof@L1146-L1211
NOTE: SOURCE_GAP: S3-G-A7 (GHM L1445 and HMP cite "the usual argument"; Paley-Zygmund + reverse Fatou + Prokhorov + Portmanteau, 400-600 lines). This record is NOT the HMP Lemma 3.4 statement (which is P[nu_{2-a}(T)=infinity]=1 and is not used); it is the weak-limit sub-argument of its proof; the hypotheses are the moment bounds of nu_n, which are discharged by ghm15:thm4.1.lower#moments at the consumer. The a=0 Fubini case and the infinite Hausdorff measure part are EXCLUDED. Conclusion exports a measurable event G = limsup G_n with P(G)>0 on which nu exists (needed by ghm15:lem4.2#cm-saturation). The ID is kept for the existing edges.
```

### F8 ghm15:version-unique

Finding: `ghm15:version-unique` duplicates `aux:version-unique`.

- Statements. `aux:version-unique` (slice A): H, H' two circle-average versions of an h that is a GFF plus a continuous function, each continuous in (eps,z) for every omega and equal a.s. to circleAvg at each fixed (eps,z). Conclusion: a.s. H = H' for all (eps,z) simultaneously, and hence thickPts agrees for every alpha.
- Strictly more general. `ghm15:version-unique` is the same lemma for a pure whole-plane GFF, so it is a special case (f = 0). Its dependency on `ext:base-circleavg-version` is spurious: uniqueness does not need existence.
- Better placed. `aux:version-unique` is already consumed by the Thm 1.5 anchors (DEPS of `thm:1.5.det` and `thm:1.5.indep`) and carries the thickPts conclusion that GHM's T^alpha identification needs (S3 section 5).
- Neither has a source proof. The HMP citation (L643-L646) is about two modifications that both satisfy the Holder estimate; the argument of S1-Q2/AUTO-3 (rational points + continuity, about 20-40 lines) is in neither text.

Recommendation: keep `aux:version-unique`, delete the E record, and re-point all four E consumers (F9 `ghm15:lem3.13`, F19 `ghm15:thm4.1.lower#reduce`, F22 `ghm15:lem4.2#cm-shift`, F23 `ghm15:lem4.2`) and coverage item `inv:ghm15:modification-convention` (F29) to `aux:version-unique`. Slice A could add `review/source-audit/S3.md#sec2@L75-L83` and `S1.md` Q2 to the PROOF_SOURCE of `aux:version-unique`, since the paper.txt locator L336-L338 contains no proof.

```
NOTE: DUPLICATE of aux:version-unique (slice A, strictly more general, already consumed by thm:1.5.det/indep). Delete this record after the E consumers are re-pointed to aux:version-unique.
```

### F9 ghm15:lem3.13

```
DEPS: asm:setting, ext:base-circleavg-version, aux:version-unique
EDGE: asm:setting | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-circle-cont@L1104-L1110 | whole-plane GFF h of the setting (field part only; continuous part f does not enter)
EDGE: ext:base-circleavg-version | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-circle-cont@L1104-L1106 | the modification is the jointly continuous circle-average version (AUTO-3)
EDGE: aux:version-unique | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-circle-cont@L1104-L1106 | the bound for one continuous version transfers to any other (a.s. equal)
```

(ROUTES and the two route EDGE lines are unchanged.)

### F10 ghm15:lem3.15#pairfree-split

```
PROOF_SOURCE: review/source-audit/S3.md#sec4.4@L233-L235
SOURCE_HYPOTHESES: z,w with abs(z-w)<=2 delta in B_R(0); applied at net points z', w' with abs(z'-w')<=4 delta
NOTE: Adopted route AUTO-16 / S3 section 4.4 (ii); not in the source text (the GHM L1157-L1164 is the literal union bound).
```

### F11 ghm15:lem3.15#pairfree-first-term

Taking the net pair distance abs(z'-w') <= 2 delta + 2 delta^(1/(1-r)) <= 4 delta gives Var <= 2 (4 delta)/delta = 8. The first-term threshold must be consistent with the other two terms. Take (1/2) sqrt(10r) log delta^-1.

```
TITLE: Same-scale term at net pairs: P(abs(h_delta(w')-h_delta(z')) >= (1/2) sqrt(10 r) log delta^-1) is superpolynomially small (variance <= 8)
PROOF_SOURCE: review/source-audit/S3.md#sec4.4@L233-L235
SOURCE_HYPOTHESES: net points z', w' in S_delta with abs(z'-w') <= 4 delta; z',w' in B_R(0)
SOURCE_CONCLUSION: Var(h_delta(w')-h_delta(z')) <= 2(4 delta)/delta = 8, so P(abs(...) >= (1/2) sqrt(10r) log delta^-1) <= 2 exp(-(10 r/4)(log delta^-1)^2/16); union over the polynomially many net pairs is << delta
EDGE: ghm15:lem3.13#incr-var | review/source-audit/S3.md#sec4.4@L235-L235 | increment variance bound with abs(r-s)=0 and abs(z'-w')<=4 delta
EDGE: ext:standard-gaussian-tail | review/source-audit/S3.md#sec4.4@L235-L235 | Gaussian tail with variance 8
```

### F12 ghm15:lem3.15#pairfree-second-term

```
TITLE: Same-centre term at net points: P(abs(h_delta(z')-h_{delta^(1-r)}(z')) >= a log delta^-1) <= 2 delta^(a^2/(2r)) with a = sqrt(10 r), exponent 5 > 2/(1-r)
PROOF_SOURCE: review/source-audit/S3.md#sec4.4@L233-L235
SOURCE_HYPOTHESES: z' in net; a = sqrt(10 r)
SOURCE_CONCLUSION: P(abs(B_{r log delta^-1}) >= sqrt(10r) log delta^-1) <= 2 delta^5; sum over the net (size delta^(-2/(1-r))) is <= delta^(5-2/(1-r)) << delta because 2/(1-r) < 4 for r < 1/2
NOTE: Adopted route AUTO-16 / S3 section 4.4 (ii). S3 uses a = 3 sqrt(10r) (exponent 45); that constant leaves no slack: the discrete threshold must be strictly below the lemma's 3 sqrt(10r) (the paper's discrete event uses 2 sqrt(10r)), because ghm15:lem3.15#interpolate adds C o_eps(1) (an additive constant, not a multiple of log delta^-1). Same-centre term uses ghm15:lem3.14#same-centre-bm with C=0.
```

### F13 ghm15:lem3.15#pairfree-union

```
TITLE: Pair-free union bound over the net S_delta (size delta^(-2/(1-r))) and net pairs: failure << delta; threshold (1/2 + 1) sqrt(10r) + 2C <= 2 sqrt(10r) for delta small
PROOF_SOURCE: review/source-audit/S3.md#sec4.4@L233-L235
SOURCE_CONCLUSION: P((C_delta')^c and C~(C)) << delta where C_delta' = { abs(h_delta(w)-h_{delta^(1-r)}(z)) <= 2 sqrt(10 r) log delta^-1 for all abs(z-w)<=2 delta in B_R(0) } (the paper's discrete event); threshold = (1/2) sqrt(10r) + sqrt(10r) from the two terms plus 2C from the net replacement, which is <= 2 sqrt(10r) log delta^-1 for delta small (depending on r, C)
EDGE: ghm15:lem3.15#pairfree-split | review/source-audit/S3.md#sec4.4@L235-L235 | decomposition at net points
EDGE: ghm15:lem3.15#pairfree-first-term | review/source-audit/S3.md#sec4.4@L235-L235 | same-scale term
EDGE: ghm15:lem3.15#pairfree-second-term | review/source-audit/S3.md#sec4.4@L235-L235 | same-centre term
EDGE: ghm15:lem3.15#net | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-gff-cont-spread-proof@L1151-L1154 | passage from the net to all points of B_R(0) on C~(C)
```

### F14 ghm15:lem3.15#route-paper

```
SOURCE_CONCLUSION: discrete-good event: P((C_delta')^c and C~(C)) << delta for C_delta' = { abs(h_delta(w)-h_{delta^(1-r)}(z)) <= 2 sqrt(10 r) log delta^-1 for all abs(z-w)<=2 delta in B_R(0) } (the hypothesis of ghm15:lem3.15#interpolate; the lemma follows by combining it with the interpolation and ghm15:lem3.13)
```

### F15 ghm15:lem3.15#route-pairfree

```
PROOF_SOURCE: review/source-audit/S3.md#sec4.4@L233-L235
SOURCE_CONCLUSION: discrete-good event: P((C_delta')^c and C~(C)) << delta for C_delta' as in ghm15:lem3.15#route-paper (the hypothesis of ghm15:lem3.15#interpolate)
EDGE: ghm15:lem3.15#pairfree-union | review/source-audit/S3.md#sec4.4@L235-L235 | discrete-good event (C_delta') with failure probability << delta
```

### F16 ghm15:lem3.15#interpolate

```
SOURCE_HYPOTHESES: discrete-good events C_delta' (threshold 2 sqrt(10 r) log delta^-1, as in the paper's eqn-discrete-good) with P((C_delta')^c and C~(C)) << delta; C~(C) with P -> 1 as C -> infinity. The slack 3 sqrt(10 r) - 2 sqrt(10 r) is what absorbs the additive C o_eps(1) of the interpolation
```

### F17 ghm15:lem4.5#cone-event

The event F_{z,n+1} says abs(B_t) <= t+1 for all t >= 0. Its positivity needs the tube bound on [0,T0] (support theorem), the Markov property, and the strong law B_t/t -> 0 almost surely (so that sup over t >= T0 of abs(B_t)/t < 1 has probability > 1/2 for T0 large). That is not Borel-Cantelli. Introduce `ext:standard-bm-slln` (record below).

```
DEPS: ext:ds11-circleavg-bm, ext:standard-bm-tube, ext:standard-bm-slln
EDGE: ext:ds11-circleavg-bm | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-1pt-proof@L1371-L1372 | log-scale circle average is a standard BM; the event only concerns increments after time t_{n+1}
EDGE: ext:standard-bm-tube | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-1pt-proof@L1376-L1377 | positivity of a cone/tube event on [0,T0] by the support theorem, combined with the Markov property
EDGE: ext:standard-bm-slln | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-1pt-proof@L1376-L1377 | almost sure B_t/t -> 0 controls the tail beyond T0
```

### F17b new ext:standard-bm-slln

```
NODE: ext:standard-bm-slln
KIND: external
TITLE: Strong law for Brownian motion: B_t/t -> 0 almost surely as t -> infinity
STATEMENT_SOURCE: external:standard#bm-slln
PROOF_SOURCE: -
CONTRACT_ID: E.ext_standard_bm_slln
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: B standard Brownian motion
SOURCE_QUANTIFIERS: as stated in the cited source
SOURCE_CONCLUSION: P(lim_{t->infinity} B_t/t = 0) = 1
CONSTANT_SCOPE: as in the cited source
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: reviewer-E/sonnet (proposed)
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Used for P(F_{z,n+1}) >= c in ghm15:lem4.5#cone-event (the extractor mislabelled this as Borel-Cantelli). Time inversion t B_{1/t} is a BM, so the statement follows from continuity at 0; may also be proved in the project via the base BM.
```

### F18 ghm15:lem4.5#product

```
DEPS: hmp10:lemA.3, hmp10:lemA.3#alpha-zero, ghm15:lem4.5#cone-event, ext:ds11-circleavg-bm
EDGE: hmp10:lemA.3 | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-1pt-proof@L1372-L1375 | each factor for alpha>0: P(E_{z,j}) >= (eps_{j+1}/eps_j)^(alpha^2/2+o_j(1)) with T=log eps_{j+1}^-1 - log eps_j^-1 = log(j+1), mu=alpha
EDGE: hmp10:lemA.3#alpha-zero | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-1pt-proof@L1372-L1375 | each factor for alpha=0 (S3-P8): P(E_{z,j}) >= c; alpha<0 follows by B -> -B
EDGE: ghm15:lem4.5#cone-event | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-1pt-proof@L1375-L1377 | factor P(F_{n+1})
EDGE: ext:ds11-circleavg-bm | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-1pt-proof@L1371-L1377 | Markov property / independent increments of the BM over disjoint time intervals
```

### F19 ghm15:thm4.1.lower#reduce

```
DEPS: ext:standard-frostman-borel, ext:standard-hausdorff-measure, ext:ds11-wpgff-affine-invariance, aux:version-unique
EDGE: ext:standard-frostman-borel | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#thm-thick-intersect@L1256-L1258 | replaces [Peres, Thm B.2.5] (closed subset of Hausdorff dimension >= d) by Davies: compact subset of positive H^d measure
EDGE: ext:standard-hausdorff-measure | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#sec-thick-lower@L1343-L1344 | countable stability: one of countably many dyadic unit-square pieces has positive H^d measure
EDGE: ext:ds11-wpgff-affine-invariance | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#sec-thick-lower@L1343-L1344 | translation (and scaling) invariance of the normalised whole-plane GFF modulo constants; thick points unchanged by constants
EDGE: aux:version-unique | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#sec-thick-lower@L1343-L1344 | invariance of T^alpha under the transformations needs the version to be canonical
```

### F20 ghm15:thm4.1.lower#moments

```
PROOF_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#lower-proof@L1421-L1445
NOTE: S3-P4 (closed squares make E nu_n(A)=2 when mu charges grid lines), S3-T2 (display typo dnu_n should be dmu in the diagonal term of E I_b(nu_n)); S3 section 3.4 step 6 (S3.md L146-L149; G-A6b, 500-800 lines with the splitting). The source computation is GHM L1421-L1445; the audit supplies the repairs.
```

### F21 ghm15:thm4.1.lower#positive-prob

```
PROOF_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#lower-proof@L1445-L1449
SOURCE_CONCLUSION: there is a measurable event G (= limsup G_n of hmp10:lem3.4) with P(G)>0 on which, pathwise and deterministically in omega (steps 3-8 use only continuity of H), dim_H(T^alpha cap K') >= b; in particular P(dim_H(T^alpha cap K') >= b) > 0 (outer measure)
EDGE: hmp10:lem3.2 | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#lower-proof@L1449-L1449 | P^alpha subset T^alpha pathwise, and K' closed gives P^alpha subset K' (eqn-perfect-contain), used for the energy-dimension step
```

(The other EDGE lines are unchanged.)

### F22 ghm15:lem4.2#cm-shift

```
DEPS: aux:version-unique, ext:base-circleavg-version
EDGE: aux:version-unique | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-zero-one@L1264-L1266 | identifies the continuous version of h+f with H_h + continuous part
EDGE: ext:base-circleavg-version | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-zero-one@L1264-L1266 | continuous version for the field and for continuous functions (circleAverage of a continuous function is continuous)
```

### F23 ghm15:lem4.2

`ghm15:lem4.2#cm-saturation` takes a measurable G with P(G) > 0 on which dim >= b holds deterministically. That witness is produced by `ghm15:thm4.1.lower#positive-prob` (F21), not by the generic lemma. State the consumed form with the witness, so both routes (Hewitt-Savage gives a.s. constancy, which implies it) prove the same SOURCE_CONCLUSION and the premise is discharged at the single application in `ghm15:thm4.1.lower`.

```
SOURCE_CONCLUSION: there are deterministic constants a,a^ >= 0 with dim_H(T^alpha cap A) = a and dim_H(T^^alpha cap A) = a^ almost surely (source shape); consumed form (AUTO-18): for each b, if G is a measurable event with P(G)>0 on which dim_H(T^alpha cap A) >= b holds for every omega in G, then dim_H(T^alpha cap A) >= b almost surely (outer-measure a.e.)
DEPS: asm:setting, aux:version-unique
EDGE: asm:setting | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-zero-one@L1261-L1263 | whole-plane GFF h of the setting (field part)
EDGE: aux:version-unique | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-zero-one@L1264-L1266 | T^alpha defined through the canonical continuous version
EDGE: ghm15:lem4.2#route-paper | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-zero-one@L1264-L1266 | source route (Hewitt-Savage on ONB)
EDGE: ghm15:lem4.2#route-cm | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-zero-one@L1264-L1266 | Cameron-Martin 0-1 route (AUTO-18)
```

### F25 dfg19:thm1.7.holder

The DFGPS statement (L453-L458) is: U bounded open; a.s. the identity map from (U, Euclid) to (U, D_h) is locally Holder with any exponent < xi(Q-2), and its inverse is a.s. locally Holder with any exponent < 1/(xi(Q+2)) (sharpness halves excluded by spec §7). The theorem is stated for a weak LQG metric; the strong metric of `asm:setting` is a special case. The eps-form and the constants C_j, delta_j are the content of the child steps and should not be part of the source conclusion. Also point the PROOF_SOURCE at the passage L2384-L2391.

```
PROOF_SOURCE: source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#prop-holder-uniform@L2384-L2391
SOURCE_HYPOTHESES: gamma in (0,2); D a weak gamma-LQG metric (here: the strong metric of asm:setting, a special case); h a whole-plane GFF (here: GFF plus continuous function, R1: U = C); U open bounded (here U = C, exhausted by the compact balls K_j)
SOURCE_QUANTIFIERS: almost surely; for every exponent chi < xi(Q-2), resp. every exponent chi' with 1/chi' < ... i.e. every chi'' < 1/(xi(Q+2)); the exponents are fixed before omega (rational exponents suffice)
SOURCE_CONCLUSION: a.s. the identity map (U, Euclid) -> (U, D_h) is locally Holder continuous with every exponent smaller than xi(Q-2), and the inverse map (U, D_h) -> (U, Euclid) is locally Holder continuous with every exponent smaller than 1/(xi(Q+2)); the global-constant and radius forms are derived in the child steps global-const and metric-to-euclid
CONSTANT_SCOPE: Holder constants and neighbourhoods are random; exponents fixed before omega; sharpness (no Holder exponent above) EXCLUDED
```

### F26 ext:ds11-circleavg-cov

The mean-value property gives, for a circle of radius r around z, the average over x of -log abs(x-y) equal to -log max(r, abs(y-z)); averaging over y on the circle of radius s around w then gives -log max(r,s,abs(z-w)) only when the circles do not cross. For abs(r-s) < abs(z-w) < r+s the integral of -log max(r, abs(y-z)) over the second circle is not constant in z-w (for r=s it varies on abs(z-w) < 2r). The consumer `ghm15:lem3.13#incr-var` needs exactly this regime.

```
SOURCE_CONCLUSION: Cov(h_r(z),h_s(w)) = -(1/(2 pi)) integral over the circle of radius s around w of log max(r, abs(y-z)) d(arc)(y) + (normalisation constant) for all r,s>0, z,w (equals -log max(r,s,abs(z-w)) + const when the two circles do not cross, i.e. abs(z-w) <= abs(r-s) or abs(z-w) >= r+s); increments over separated annuli are uncorrelated; the increment variance bound E abs(h_r(z)-h_s(w))^2 <= C (abs(z-w)+abs(r-s))/min(r,s) follows (base incCov_self_le, S3 N3)
NOTE: Used for increment variance bounds and independence over annuli. The "-log max" closed form is only for non-crossing circles; the exact statement is the integral form. Zero-boundary analogue: ext:ds08-circleavg-cov-zero-boundary.
```

### F27 dfg19:thm1.7.holder#apply-prop3.18

The consumer's text is the S2 route (1)-(2) at S2.md L205 and the DFGPS passage L2384-L2391; the two producer statements (thm-metric-scaling L429-L436, prop-holder-uniform L2247-L2253) are where the externals are stated, not where this node uses them.

```
PROOF_SOURCE: source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#prop-holder-uniform@L2384-L2391
EDGE: ext:dfg19-prop3.18 | source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#prop-holder-uniform@L2391-L2391 | Prop 3.18 (uniform bi-Holder estimate with polynomially high probability) is the quantitative form that gives the existence halves; instantiated with bold-r = 1
EDGE: ext:dfg19-thm1.5 | review/source-audit/S2.md#sec5.5@L205-L205 | step (1): c_r = r^(xi Q) for the strong metric (so c_1 = 1)
EDGE: dfg19:thm1.7.holder#reduce-normalized | source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#thm-optimal-holder@L453-L458 | Prop 3.18 is stated for the normalised whole-plane GFF
```

### F28 dfg19:thm1.7.holder#metric-to-euclid

The consumer (`prop:2.5#holder-step`, Prop 2.5 L971-L977) uses balls B~_r~(z) of D_h, which are not a priori contained in K_j; the conclusion "D_h(u,v) < delta_j implies abs(u-v) <= eps_j" is only for u,v in K_j. The audit (S1-G8: D_h-bounded implies Euclid-bounded; S2 5.5 (b)) already notes the gap; model it.

```
SOURCE_HYPOTHESES: D_h a length metric inducing the Euclidean topology on C; K_j = closed ball of radius j; bi-Holder lower bound abs(u-v)^chi' <= D_h(u,v) for u,v in K_{j+1}, abs(u-v) <= eps_{j+1}
SOURCE_QUANTIFIERS: j in N; z in K_j; r~ < delta_j
SOURCE_CONCLUSION: exists delta_j>0 such that for z in K_j and D_h-radius r~ < delta_j the D_h-ball B~_r~(z) lies in K_{j+1} (compactness of K_j and of the sphere of radius j+1, and D_h a length metric inducing the Euclidean topology) and sup over u in B~_r~(z) of abs(u-z) <= r~^(1/chi'), so the Euclidean radius is at most r~^(1/chi') with exponent 1/chi' < 1/(xi(Q+2))
NOTE: S2 section 5.5 (b). SOURCE_GAP: S1-G8 (D_h-balls are Euclid-bounded: a D_h-ball of small radius around K_j stays in K_{j+1}); this localisation is what the consumer prop:2.5#holder-step needs and is not in the DFGPS statement. This is the form used in the proof of Prop 2.5 (paper.txt L971-L977).
```

### F29 inv:dfg19:thm1.7-assembly (coverage)

```
SOURCE: source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#prop-holder-uniform@L2391-L2391
```

### F30 inv:ghm15:modification-convention (coverage)

```
DISPOSITION: NODE aux:version-unique, ext:base-circleavg-version
REASON: "we henceforth assume ... a modification": the continuous version (ext:base-circleavg-version, AUTO-3) and its a.s. uniqueness (aux:version-unique, slice A; the E duplicate ghm15:version-unique is deleted)
```

### F31 new inv:hmp10:def-perfect

```
ITEM: inv:hmp10:def-perfect
KIND: definition
SOURCE: source/secondary/0902.3842/tex/aop498.tex#lower-bound-setup@L975-L1022
DISPOSITION: NODE ghm15:def-perfect
REASON: HMP perfect-point definitions (s_n, t_n, E_m, F_m, E^n(z), C_n(a), P(a)) in HMP normalisation sqrt(2a) = alpha; modelled once by ghm15:def-perfect (the GHM restatement); gamma_n and s_n at L1054-L1058 are used in hmp10:lem3.3
COVERAGE_STATUS: PROPOSED
EXTRACTOR: reviewer-E/sonnet (proposed)
REVIEWER: -
```

### F32 new inv:ghm15:alpha-zero-branch

```
ITEM: inv:ghm15:alpha-zero-branch
KIND: claim
SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#sec-thick-lower@L1345-L1345
DISPOSITION: NODE hmp10:lemA.3#alpha-zero
REASON: GHM says "Fix alpha > 0"; the alpha = 0 branch needed by Thm 1.5 (S3-P8) has no source text; the tube bound replaces the drifted bound (SOURCE_GAP S3-P8)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: reviewer-E/sonnet (proposed)
REVIEWER: -
```

## 4. Findings outside slice E (not fixes to E records)

Edges from paper-slice nodes into E nodes, each checked for what the cited secondary statement supplies (carrier, normalisation, quantifiers):

1. `thm:1.5#proof-lower -> ghm15:thm4.1.lower`.
   - The E node supplies a.s. dim_H(T^alpha_H cap A) >= max(dim_H A - alpha^2/2, 0) for deterministic Borel A, alpha in [-2,2], and the normalised pure whole-plane GFF h, in outer-measure form. It supplies only the lower bound, and the edge text says "=" (only >= is consumed).
   - The consumer's h is GFF plus a continuous function, with an arbitrary additive constant, and its X may be random. The step "T^alpha(g+f) = T^alpha(g) and normalise" is only recorded in `red:normalize`, which `thm:1.5#proof-lower` does not list. Recommend adding `red:normalize` and `aux:version-unique` to the DEPS of `thm:1.5#proof-lower`, with edge text "uses (1.11) only for deterministic bounded X, g normalised, after red:normalize" (slice B owner).
   - dim_H here is the Mathlib/AUTO-2 dimension, while the consumer uses the paper's content dimension; the bridge `aux:ballcontent` is a dependency of `thm:1.5.det`, so the carrier change is covered above the node.

2. `lem:2.6#circleavg-continuity -> ghm15:lem3.13` and `-> hmp10:prop2.1`.
   - `ghm15:lem3.13` supplies P(C~(C,R,r)) -> 1 as C -> infinity with random C, on B_R x (0,1], for any r > 0. That is the right carrier for B's own argument for (2.21) (B-owned gap S1-G6/S3-P3).
   - `hmp10:prop2.1` is the zero-boundary statement and is not usable for the whole-plane field without absolute continuity; it is reachable only through `ghm15:lem3.13#route-paper`, so the direct edge is merely transitive. Recommend deleting the direct edge to `hmp10:prop2.1`, keeping `ghm15:lem3.13` (spec section 9 lists both, so slice B or the orchestrator decides).

3. `lem:2.3 -> ghm15:lem3.15` and `lem:2.3#as-from-prob -> ghm15:lem3.15`.
   - The E node supplies P(C_eps(R,r)) -> 1 as eps -> 0 for fixed R>0 and r in (0,1/2), for the pure whole-plane GFF, with C_eps increasing as eps decreases (definition: delta in (0,eps]). That is exactly what B needs for "a.s. exists delta".
   - The consumer's h includes a continuous part; the additive O(1) from f is not absorbed by the exact constant 3 sqrt(10 rho), so lem:2.3 must go through `red:normalize` as well; `lem:2.3` lists only `asm:setting`.

4. `prop:2.5#holder-step -> dfg19:thm1.7.holder`: after F25/F28 the node supplies the localisation of D_h-balls into a compact and the radius form with exponent 1/chi' < 1/(xi(Q+2)); before the fix the ball-containment was missing (S1-G8).

5. `rem:1.9#exponents-countable -> dfg19:thm1.7.holder`: the E node's upper and inverse Holder halves for all rational exponents in the stated ranges on each K_j (via the global-const step). The consumer's HolderOnWith form is the global-const child; consider listing that child directly (slice A decision).

6. `cor:1.7` does not consume `ghm15:thm4.1.lower` directly; this is consistent with slice A's review (the use is below `thm:1.5.det`).

Externals introduced by this review (for the orchestrator to deduplicate): `ext:ds08-circleavg-cov-zero-boundary` (F2b), `ext:standard-bm-slln` (F17b). Externals to delete: `ext:standard-kolmogorov-centsov` (F1). The one duplicate node to delete is `ghm15:version-unique` (F8).
