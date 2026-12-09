# Slice B packet (paper.txt L570-L1003, Section 2)

## Nodes

NODE: eq:2.1
KIND: definition
TITLE: The sets X^{alpha,zeta} of points with uniformly alpha-like circle averages
STATEMENT_SOURCE: source/paper.txt#eq-2.1@L582-L588
PROOF_SOURCE: -
CONTRACT_ID: B.eq_2_1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: alpha real; zeta>0; X bounded Borel; h_eps(z) circle-average version of h; eps-bar>0 random
SOURCE_QUANTIFIERS: alpha, zeta, X, eps-bar fixed; then z ranges over X
SOURCE_CONCLUSION: X^{alpha,zeta} := {z in X : h_eps(z)/log(1/eps) in [alpha-zeta, alpha+zeta] for all eps in (0, eps-bar]}
CONSTANT_SCOPE: eps-bar may depend on alpha, zeta, X and omega (canonical choice 1/n per S1-P4)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#sec2.1-setting@L574-L576 | defines h, circle averages h_eps(z) and the thick-point set
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S1-P4: the random eps-bar is replaced by 1/n so that X^{alpha,zeta} is a fixed countable family of sets; stated version here is the paper literal form.

NODE: lem:2.1#thick-cover
KIND: step
TITLE: Inclusion (2.2): X cap T^alpha is covered by the increasing union of X_n (eps-bar = 1/n)
STATEMENT_SOURCE: source/paper.txt#proof-lem2.1-eq2.2@L592-L598
PROOF_SOURCE: source/paper.txt#proof-lem2.1-eq2.2@L592-L598
CONTRACT_ID: B.lem_2_1_thick_cover
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z in X cap T^alpha means h_eps(z)/log(1/eps) tends to alpha
SOURCE_QUANTIFIERS: z in X cap T^alpha, then exists n
SOURCE_CONCLUSION: X cap T^alpha is a subset of the union over n of {z in X : ratio in [alpha-zeta,alpha+zeta] for all eps in (0,1/n]}
CONSTANT_SCOPE: deterministic in omega
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:thickPts, eq:2.1
ROUTES: -
ROUTE_FOR: -
EDGE: def:thickPts | source/paper.txt#eq-2.2@L592-L598 | inclusion unfolds the limit definition (1.10) of T^alpha
EDGE: eq:2.1 | source/paper.txt#eq-2.2@L592-L598 | each member of the union is X^{alpha,zeta} with eps-bar = 1/n
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Deterministic given the version H; a.s. plays no role (S1 5.1).

NODE: lem:2.1#countable-stability
KIND: step
TITLE: Countable stability of both dimensions applied to the union (2.2)
STATEMENT_SOURCE: source/paper.txt#proof-lem2.1-stability@L600-L602
PROOF_SOURCE: source/paper.txt#proof-lem2.1-stability@L600-L602
CONTRACT_ID: B.lem2_1_step
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: union over n of sets X_n increasing in n
SOURCE_QUANTIFIERS: for each large n
SOURCE_CONCLUSION: dim^0 X_n >= dim^0(X cap T^alpha) - zeta and dim^gamma X_n >= dim^gamma(X cap T^alpha) - zeta for n large
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.1#thick-cover, ext:standard-hausdorff-measure, aux:ballcontent, def:dimQ
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.1#thick-cover | source/paper.txt#proof-lem2.1-stability@L600-L601 | applies countable stability to the cover (2.2)
EDGE: ext:standard-hausdorff-measure | source/paper.txt#proof-lem2.1-stability@L600-L600 | countable stability of Hausdorff dimension
EDGE: aux:ballcontent | source/paper.txt#proof-lem2.1-stability@L600-L602 | dimension is the paper ball-content dimension; identified with dimH (AUTO-2)
EDGE: def:dimQ | source/paper.txt#proof-lem2.1-stability@L600-L602 | quantum dimension dim^gamma_H is the one stabilized
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-P10/G3: with dim = infinity and every dim X_n finite, "dim - zeta" fails; use the c < dim form for real c < dim (or finiteness a.s. from Remark 1.9). S1-P4: for every real c < dim there is N with c < dim X_n for n >= N.

NODE: lem:2.1
KIND: lemma
TITLE: Lemma 2.1: existence of X^{alpha,zeta} with dimensions close to those of X cap T^alpha
STATEMENT_SOURCE: source/paper.txt#lem2.1@L582-L588
PROOF_SOURCE: source/paper.txt#proof-lem2.1@L592-L602
CONTRACT_ID: B.lem_2_1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: alpha in R; zeta>0; setting of Section 2.1 (h whole-plane GFF normalized so that h_1(0)=0)
SOURCE_QUANTIFIERS: a.s.; for every bounded Borel X; exists random eps-bar>0 depending on alpha, zeta, X
SOURCE_CONCLUSION: with X^{alpha,zeta} as in (2.1): dim^0_H X^{alpha,zeta} >= dim^0_H(X cap T^alpha) - zeta and dim^gamma_H X^{alpha,zeta} >= dim^gamma_H(X cap T^alpha) - zeta
CONSTANT_SCOPE: eps-bar depends on alpha, zeta, X (and omega); no constant
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, eq:2.1, lem:2.1#thick-cover, lem:2.1#countable-stability
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#sec2.1-setting@L574-L576 | setting: h, circle averages, T^alpha
EDGE: eq:2.1 | source/paper.txt#lem2.1@L582-L588 | defines X^{alpha,zeta}
EDGE: lem:2.1#thick-cover | source/paper.txt#proof-lem2.1@L592-L598 | inclusion (2.2)
EDGE: lem:2.1#countable-stability | source/paper.txt#proof-lem2.1@L600-L602 | dimension lower bounds
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Source cites [GHM15, Lemma 4.3] as very similar only (not a dependency; exposition). See P4/P10.

NODE: eq:2.3
KIND: definition
TITLE: The constants m_{alpha,zeta} and M_{alpha,zeta}
STATEMENT_SOURCE: source/paper.txt#eq-2.3@L612-L614
PROOF_SOURCE: -
CONTRACT_ID: B.eq_2_3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: alpha real; zeta in (0,1)
SOURCE_QUANTIFIERS: alpha, zeta given
SOURCE_CONCLUSION: m := (1-zeta^2)(alpha-zeta) - 3 sqrt(10) zeta and M := (1-zeta^2)(alpha+zeta) + 3 sqrt(10) zeta
CONSTANT_SCOPE: depend only on alpha, zeta; both tend to alpha as zeta tends to 0 (L680)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Formula from tex (PDF garbled). S1-P6a/P6b: need zeta < 1/sqrt 2 (rho=zeta^2<1/2), 0 not in [m,M] for alpha != 0 and M<Q for downstream use.

NODE: lem:2.3#as-from-prob
KIND: step
TITLE: From probability tending to 1 (fixed rho, ball radius R) to almost sure existence of delta
STATEMENT_SOURCE: source/paper.txt#lem2.3-intro@L617-L618
PROOF_SOURCE: source/paper.txt#lem2.3-intro@L617-L618
CONTRACT_ID: B.lem_2_3_as_from_prob
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: GHM15 Lemma 3.15: event C_eps(R,rho) has probability tending to 1 as eps tends to 0 and increases as eps decreases
SOURCE_QUANTIFIERS: rho in (0,1/2) fixed; R in N; then omega
SOURCE_CONCLUSION: a.s. for every R in N exists delta: continuity bound for all r<delta and z,w in B_R with abs(z-w)<=2r
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ghm15:lem3.15
ROUTES: -
ROUTE_FOR: -
EDGE: ghm15:lem3.15 | source/paper.txt#lem2.3-intro@L617-L618 | the cited continuity estimate; monotone limit gives a.s. existence
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-P5/G4: GHM gives a fixed r and ball radius R; the all-rho-simultaneous form is not claimed (only rho = zeta^2 is used). Quantify as for all rho, a.s., for all R, exists delta. S3-F1: GHM 3.15 literal union-bound route is false for r>1/3; repaired in E (AUTO-16).

NODE: lem:2.3
KIND: lemma
TITLE: Lemma 2.3: continuity of circle averages across nearby centres and scales ([GHM15, Lemma 3.15])
STATEMENT_SOURCE: source/paper.txt#lem2.3@L620-L624
PROOF_SOURCE: source/paper.txt#lem2.3-intro@L617-L618
CONTRACT_ID: B.lem_2_3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: h a whole-plane GFF with the additive constant fixed by h_1(0) = 0 (paper.txt L574; the pure normalized field, not the GFF-plus-continuous field of asm:setting) with its jointly continuous circle-average version; rho in (0,1/2); X bounded Borel. Every consumer chain from a GFF-plus-continuous root reaches this lemma through red:normalize.
SOURCE_QUANTIFIERS: a.s.; for every bounded Borel X and rho in (0,1/2); exists delta(rho,X)>0; for all r in (0,delta) and z,w in X with abs(z-w)<=2r
SOURCE_CONCLUSION: abs(h_r(w) - h_{r^{1-rho}}(z)) <= 3 sqrt(10 rho) log(1/r)
CONSTANT_SCOPE: delta depends on rho, X (and omega); constant 3 sqrt(10 rho) universal
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, ghm15:lem3.15, lem:2.3#as-from-prob
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#sec2.1-setting@L574-L576 | field part only: the whole-plane GFF h with h_1(0)=0 of Section 2.1; the continuous part of asm:setting is removed by red:normalize before this lemma is used
EDGE: ghm15:lem3.15 | source/paper.txt#lem2.3-intro@L617-L618 | "immediate consequence of [GHM15, Lemma 3.15]"
EDGE: lem:2.3#as-from-prob | source/paper.txt#lem2.3-intro@L617-L618 | passage from probability to almost sure with random delta
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Spec: lem:2.3 = GHM15 Lemma 3.15 (B owns lem:2.3). The edge to ghm15:lem3.15 is listed both here and in the step (spec-mandated); ordering of quantifiers per S1-P5. Rho range (0,1/2) kept (AUTO-16).

NODE: lem:2.2#apply-lem2.3
KIND: application
TITLE: Application of Lemma 2.3 to B_1(X) with rho = zeta^2 giving (2.5)
STATEMENT_SOURCE: source/paper.txt#proof-lem2.2-eq2.5@L634-L637
PROOF_SOURCE: source/paper.txt#proof-lem2.2-eq2.5@L634-L637
CONTRACT_ID: B.lem_2_2_apply_lem2_3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: zeta in (0,1), rho=zeta^2 in (0,1/2) (needs zeta<1/sqrt 2); B_1(X) bounded
SOURCE_QUANTIFIERS: a.s.; for each bounded Borel X; exists delta_2 in (0,1)
SOURCE_CONCLUSION: abs(h_r(z) - h_{r^{1-zeta^2}}(w)) <= 3 sqrt(10) zeta log(1/r) for z,w in B_1(X), abs(z-w)<=2r, r in (0,delta_2)
CONSTANT_SCOPE: delta_2 depends on alpha, zeta, X
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.3
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.3 | source/paper.txt#proof-lem2.2-eq2.5@L634-L637 | applied with B_1(X) in place of X and rho = zeta^2
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S1-P6a: zeta<1/sqrt 2 required.

NODE: lem:2.2#combine
KIND: step
TITLE: Choice delta < delta_1^{1/(1-zeta^2)} and delta_2 and combination of (2.4), (2.5)
STATEMENT_SOURCE: source/paper.txt#proof-lem2.2@L627-L647
PROOF_SOURCE: source/paper.txt#proof-lem2.2@L627-L647
CONTRACT_ID: B.lem_2_2_combine
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (2.4): ratio in [alpha-zeta,alpha+zeta] on X^{alpha,zeta} for r<delta_1 (from Lemma 2.1); (2.5)
SOURCE_QUANTIFIERS: a.s.; each bounded Borel X; r in (0,delta); z within distance r of w in X^{alpha,zeta}
SOURCE_CONCLUSION: h_r(z)/log(1/r) in [m,M]
CONSTANT_SCOPE: delta = delta(alpha,zeta,X)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.1, lem:2.2#apply-lem2.3, eq:2.3, eq:2.1
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.1 | source/paper.txt#proof-lem2.2-eq2.4@L627-L632 | gives (2.4): circle averages on X^{alpha,zeta} at scales below delta_1
EDGE: lem:2.2#apply-lem2.3 | source/paper.txt#proof-lem2.2-combine@L639-L646 | supplies (2.5) to pass from scale r^{1-zeta^2} at w to scale r at z
EDGE: eq:2.3 | source/paper.txt#proof-lem2.2-combine@L642-L646 | final bounds identify m and M
EDGE: eq:2.1 | source/paper.txt#proof-lem2.2-eq2.4@L627-L632 | definition of X^{alpha,zeta} used to read off (2.4)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S1 5.3: with r^{1-zeta^2}<delta_1 iff r<delta_1^{1/(1-zeta^2)}: arithmetic checked. Deterministic given the events of Lemmas 2.1, 2.3.

NODE: lem:2.2
KIND: lemma
TITLE: Lemma 2.2: circle averages near X^{alpha,zeta} lie in [m,M] log(1/r)
STATEMENT_SOURCE: source/paper.txt#lem2.2@L606-L614
PROOF_SOURCE: source/paper.txt#proof-lem2.2@L627-L647
CONTRACT_ID: B.lem_2_2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: alpha in R; zeta in (0,1) (S1-P6a: zeta<1/sqrt 2)
SOURCE_QUANTIFIERS: a.s.; for each bounded Borel X; exists delta>0; for each r in (0,delta); for each z in C within distance r of a point in X^{alpha,zeta}
SOURCE_CONCLUSION: h_r(z)/log(1/r) in [m_{alpha,zeta}, M_{alpha,zeta}]
CONSTANT_SCOPE: delta depends on alpha, zeta, X
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, eq:2.1, eq:2.3, lem:2.2#combine
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#sec2.1-setting@L574-L576 | setting
EDGE: eq:2.1 | source/paper.txt#lem2.2@L606-L611 | statement concerns X^{alpha,zeta}
EDGE: eq:2.3 | source/paper.txt#lem2.2@L612-L614 | m, M
EDGE: lem:2.2#combine | source/paper.txt#proof-lem2.2@L639-L647 | combination of (2.4) and (2.5)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S1-P6a/P6b noted in eq:2.3.

NODE: red:normalize
KIND: step
TITLE: Reduction to bounded deterministic X and whole-plane GFF normalized so that h_1(0) = 0
STATEMENT_SOURCE: source/paper.txt#sec2.2-reductions@L650-L659
PROOF_SOURCE: source/paper.txt#sec2.2-reductions@L650-L659
CONTRACT_ID: B.red_normalize
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X independent of h (or deterministic); h whole-plane GFF plus continuous function (R1)
SOURCE_QUANTIFIERS: WLOG assumptions, then all of Section 2 (also invoked L858-L859, L928-L930, Sections 3 and 4)
SOURCE_CONCLUSION: enough to prove Theorem 1.5 / Prop 2.5 for X deterministic, bounded, and h a whole-plane GFF with h_1(0)=0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, ext:standard-hausdorff-measure, aux:ballcontent, def:dimQ
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#sec2.2-reductions@L651-L658 | h is a GFF plus continuous function; Axiom III (Weyl) for the random continuous part
EDGE: ext:standard-hausdorff-measure | source/paper.txt#sec2.2-reductions@L652-L653 | countable stability to reduce X to a bounded or compact piece
EDGE: aux:ballcontent | source/paper.txt#sec2.2-reductions@L652-L653 | countable stability of the Euclidean dimension (paper ball-content dimension, AUTO-2)
EDGE: def:dimQ | source/paper.txt#sec2.2-reductions@L652-L653 | countable stability of the quantum dimension dim^gamma_H
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-G1: Weyl scaling for the random continuous part (T^alpha unchanged, D_h = e^{xi f} D_g locally bi-Lipschitz, dimension invariance, additive constant); countable stability for bounded X (S1-G2, P12); R2 conditioning on X. Under R1 (U = C) the Markov-property coupling is not needed for the metric part.

NODE: lem:2.4#instantiate
KIND: application
TITLE: Apply DFG+19 Prop 3.9 at z = 0 with c_r = r^{xi Q}
STATEMENT_SOURCE: source/paper.txt#proof-lem2.4@L673-L675
PROOF_SOURCE: source/paper.txt#proof-lem2.4@L673-L675
CONTRACT_ID: B.lem_2_4_instantiate
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: p in (0,4 d_gamma/gamma^2); U, K, bold-r, c_r as in DFG+19 Prop 3.9
SOURCE_QUANTIFIERS: z = 0, r small
SOURCE_CONCLUSION: E[(e^{-xi h_{2r}(0)} sup over u,v in B_r(0) of D_h(u,v;B_{2r}(0)))^p] = O_r(r^{xi Q p})
CONSTANT_SCOPE: rate depends only on p
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:dfg19-prop3.9, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: ext:dfg19-prop3.9 | source/paper.txt#proof-lem2.4@L673-L674 | cited with c_r = r^{xi Q}, U = B_2(0), K = B_1(0)
EDGE: asm:setting | source/paper.txt#proof-lem2.4@L673-L674 | h, D_h, xi, Q, d_gamma and the scaling c_r = r^{xi Q}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-P7/S2-P3/T10: the stated parameters give h_r not h_{2r}; correct instantiation is U = B_1, K = closed B_{1/2}, bold-r = 2r (c_{2r} = 2^{xi Q} r^{xi Q}) or Holder with Var(h_r - h_{2r}) = log 2. Also open vs closed ball and base K,U differ (S2 5.2).

NODE: lem:2.4#general-centre
KIND: step
TITLE: Transfer from centre 0 to general z by translation invariance and Axiom IV
STATEMENT_SOURCE: source/paper.txt#proof-lem2.4-centre@L674-L677
PROOF_SOURCE: source/paper.txt#proof-lem2.4-centre@L674-L677
CONTRACT_ID: B.lem_2_4_general_centre
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: h(.+z) - h_{2r}(z) has the law of h - h_{2r}(0); Axiom IV with phi(w) = w - z
SOURCE_QUANTIFIERS: z in C arbitrary
SOURCE_CONCLUSION: same bound for each z with the same rate
CONSTANT_SCOPE: rate independent of z
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.4#instantiate, asm:setting, ext:ds11-wpgff-affine-invariance
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.4#instantiate | source/paper.txt#proof-lem2.4-centre@L674-L677 | case z = 0
EDGE: asm:setting | source/paper.txt#proof-lem2.4-centre@L674-L677 | Axiom IV (translation) and Weyl scaling for the metric
EDGE: ext:ds11-wpgff-affine-invariance | source/paper.txt#proof-lem2.4-centre@L674-L677 | translation invariance of the law of h modulo additive constant: h(.+z)-h_{2r}(z) has the law of h-h_{2r}(0)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S1 5.4/G5: base already provides a general-centre form (no Lean evidence sought; note only).

NODE: lem:2.4
KIND: lemma
TITLE: Lemma 2.4: moment estimate for the internal diameter, centred at any z
STATEMENT_SOURCE: source/paper.txt#lem2.4@L663-L669
PROOF_SOURCE: source/paper.txt#proof-lem2.4@L673-L677
CONTRACT_ID: B.lem_2_4
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: p in (0,4 d_gamma/gamma^2); z in C
SOURCE_QUANTIFIERS: for each p and z; as r tends to 0
SOURCE_CONCLUSION: E[(e^{-xi h_{2r}(z)} sup_{u,v in B_r(z)} D_h(u,v;B_{2r}(z)))^p] = O_r(r^{xi Q p})
CONSTANT_SCOPE: O_r rate depends only on p (not on z)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, lem:2.4#instantiate, lem:2.4#general-centre
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#lem2.4@L663-L669 | setting
EDGE: lem:2.4#instantiate | source/paper.txt#proof-lem2.4@L673-L675 | z = 0 estimate
EDGE: lem:2.4#general-centre | source/paper.txt#proof-lem2.4@L674-L677 | general z
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S1-G11: measurability of the sup of an internal metric is a Lean-side obligation (no source claim).

NODE: thm:1.5#upper-params
KIND: step
TITLE: Parameter choice: zeta small, l and x in (2.7)
STATEMENT_SOURCE: source/paper.txt#proof-upper-params@L679-L708
PROOF_SOURCE: source/paper.txt#proof-upper-params@L679-L708
CONTRACT_ID: B.thm_1_5_upper_params
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: zeta>0 small; l in (0, 4d_gamma/gamma^2) (source: [0,d_gamma]) strictly above right side of (2.7); x strictly between dim^0 X and xi(Q-M)l + (m^2 and M^2 min)/2 (alpha != 0) resp. xi(Q-M_{0,zeta})l (alpha = 0)
SOURCE_QUANTIFIERS: chosen before the covers
SOURCE_CONCLUSION: a valid nonempty choice of l and x exists
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:2.3
ROUTES: -
ROUTE_FOR: -
EDGE: eq:2.3 | source/paper.txt#proof-upper-params@L679-L696 | m, M define the threshold (2.7)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-P1: range [0,d_gamma] is empty in the extremal case X = C, alpha = gamma (needed for Cor 1.7); use (0,4d_gamma/gamma^2). S1-T7 (l>0), S1-P6b (zeta small depending on alpha, gamma so that M<Q and 0 not in [m,M]); S1-T6: (1.11) is not actually used at L705-L708 (only x > dim^0 X).

NODE: thm:1.5#upper-euclid-cover
KIND: step
TITLE: Deterministic Euclidean covers (2.9) and the index set I^{alpha,zeta}
STATEMENT_SOURCE: source/paper.txt#proof-upper-cover@L705-L717
PROOF_SOURCE: source/paper.txt#proof-upper-cover@L705-L717
CONTRACT_ID: B.thm_1_5_upper_euclid_cover
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: x > dim^0_H X; X deterministic
SOURCE_QUANTIFIERS: for each delta>0
SOURCE_CONCLUSION: cover of X by Euclidean balls B_{r_i}(z_i) with sum of r_i^x < delta; those meeting X^{alpha,zeta} cover X^{alpha,zeta}
CONSTANT_SCOPE: cover deterministic (depends on delta only)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.5#upper-params, ext:standard-hausdorff-measure, aux:ballcontent, eq:2.1
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.5#upper-params | source/paper.txt#proof-upper-cover@L705-L708 | x chosen above dim^0 X
EDGE: ext:standard-hausdorff-measure | source/paper.txt#proof-upper-cover@L708-L712 | definition of Euclidean Hausdorff dimension gives the cover
EDGE: aux:ballcontent | source/paper.txt#proof-upper-cover@L708-L712 | ball-content definition (1.8) with centres in X
EDGE: eq:2.1 | source/paper.txt#proof-upper-cover@L714-L717 | I^{alpha,zeta} defined through X^{alpha,zeta}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-P4: I^{alpha,zeta} depends on a random set with random eps-bar; use X_n (eps-bar = 1/n) for a fixed countable family. S1-P8: need delta(eps) <= eps^2 and small enough for later events.

NODE: thm:1.5#upper-markov
KIND: step
TITLE: Markov inequality (2.11) on the truncated sum after discarding the bad event
STATEMENT_SOURCE: source/paper.txt#proof-upper-eq2.11@L751-L776
PROOF_SOURCE: source/paper.txt#proof-upper-eq2.11@L751-L776
CONTRACT_ID: B.thm_1_5_upper_markov
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: cover with sum of r_i^x < eps^2; delta small; r_i < delta^{1/x}
SOURCE_QUANTIFIERS: eps>0
SOURCE_CONCLUSION: P(sum over I of sup D_h^l > eps) < eps + eps^{-1} sum_i E[(sup D_h(.;B_{2r_i}))^l 1{h_{2r_i}/log in [m,M]}]
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.2, thm:1.5#upper-euclid-cover
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.2 | source/paper.txt#proof-upper-eq2.11@L751-L756 | with prob >= 1-eps, circle averages at centres of balls meeting X^{alpha,zeta} lie in [m,M]
EDGE: thm:1.5#upper-euclid-cover | source/paper.txt#proof-upper-eq2.11@L751-L752 | r_i < delta^{1/x} from (2.9)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S1 5.5 step 4: uses D_h(u,v) <= D_h(u,v;B_{2r_i}); T9: indicator should use h_{2r_i}(z_i). Measurability of the event with random X^{alpha,zeta}: outer measure / X_n (S1-P4).

NODE: thm:1.5#upper-independence
KIND: step
TITLE: Factorization (2.12): independence of h_{2r_i}(z_i) from the internal metric
STATEMENT_SOURCE: source/paper.txt#proof-upper-eq2.12@L786-L802
PROOF_SOURCE: source/paper.txt#proof-upper-eq2.12@L786-L802
CONTRACT_ID: B.thm_1_5_upper_independence
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: h_{2r}(z_i) independent of (h - h_{2r}(z_i)) restricted to B_{2r}(z_i); Axioms II, III
SOURCE_QUANTIFIERS: each i
SOURCE_CONCLUSION: expectation in (2.12) equals product E[(e^{-xi h}sup D_h(.;B))^l] times E[e^{l xi h_{2r_i}(z_i)} 1{...}]
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:ds11-circleavg-indep, asm:setting, ext:base-circleavg-version
ROUTES: -
ROUTE_FOR: -
EDGE: ext:ds11-circleavg-indep | source/paper.txt#proof-upper-eq2.12@L787-L788 | cited independence of circle average and lateral field
EDGE: asm:setting | source/paper.txt#proof-upper-eq2.12@L788-L792 | Axioms II and III: internal metric is a measurable function of (h - h_{2r_i}(z_i)) on B_{2r_i}(z_i)
EDGE: ext:base-circleavg-version | source/paper.txt#proof-upper-eq2.12@L787-L792 | S1-F1 repair: z -> h_1(z) is continuous on compacts, so sup of abs(h_1(z)) over B_1(X) is a.s. finite and absorbed into o_delta(1)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-F1: independence is FALSE under normalization h_1(0)=0 for centres outside the closed unit disc; repair: split h_{2r}(z) = (h_{2r}(z) - h_1(z)) + h_1(z) with continuity of h_1(.) (as in Lemma 3.1), absorbing e^{l xi K} into o_delta(1). S1-G15 (Weyl with random constants, locality).

NODE: ext:ds11-circleavg-indep
KIND: external
TITLE: [DS11, Section 3.1]: circle average of the GFF is independent of the field minus its circle average inside the ball
STATEMENT_SOURCE: external:DS11#sec3.1
PROOF_SOURCE: -
CONTRACT_ID: B.ext_ds11_circleavg_indep
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: none (named standard result)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: First cited in slice B (L787). Base lemma exists (not consulted). Also cited in slice C (Lemma 3.1).

NODE: thm:1.5#upper-first-moment
KIND: step
TITLE: First expectation (2.13) from Lemma 2.4
STATEMENT_SOURCE: source/paper.txt#proof-upper-eq2.13@L803-L810
PROOF_SOURCE: source/paper.txt#proof-upper-eq2.13@L803-L810
CONTRACT_ID: B.thm_1_5_upper_first_moment
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: l in (0,4d_gamma/gamma^2); r_i <= delta^{1/x}
SOURCE_QUANTIFIERS: each i
SOURCE_CONCLUSION: E[(e^{-xi h_{2r_i}(z_i)} sup D_h(.;B_{2r_i}))^l] <= r_i^{xi Q l + o_delta(1)}
CONSTANT_SCOPE: o_delta(1) uniform in i
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.4, thm:1.5#upper-params
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.4 | source/paper.txt#proof-upper-eq2.13@L803-L810 | Lemma 2.4 with p = l; O_r(r^{xi Q l}) absorbed into r^{o_delta(1)}
EDGE: thm:1.5#upper-params | source/paper.txt#proof-upper-eq2.13@L803-L805 | the chosen l lies in (0,4 d_gamma/gamma^2), the range of p in Lemma 2.4
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S1 5.5 step 6: constant absorbed by r^{-eta} >= C for r small.

NODE: thm:1.5#upper-second-moment
KIND: step
TITLE: Second expectation (2.14) and Gaussian tail (2.15)
STATEMENT_SOURCE: source/paper.txt#proof-upper-eq2.14@L810-L832
PROOF_SOURCE: source/paper.txt#proof-upper-eq2.14@L810-L832
CONTRACT_ID: B.thm_1_5_upper_second_moment
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: on the event, e^{l xi h_{2r}} <= (2r)^{-l xi M}; for alpha != 0, 0 not in [m,M]
SOURCE_QUANTIFIERS: each i
SOURCE_CONCLUSION: E[e^{l xi h_{2r_i}(z_i)} 1{ratio in [m,M]}] <= (2r_i)^{-l xi M} P(ratio in [m,M]) and P(ratio in [m,M]) <= (2r_i)^{(m^2 and M^2 minimum)/2} for alpha != 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:2.3, ext:standard-gaussian-tail, ext:ds11-circleavg-bm
ROUTES: -
ROUTE_FOR: -
EDGE: eq:2.3 | source/paper.txt#proof-upper-eq2.14@L811-L822 | m, M bound the exponential on the event and enter the tail
EDGE: ext:standard-gaussian-tail | source/paper.txt#proof-upper-eq2.15@L823-L831 | Gaussian tail bound for the centred part of h_{2r_i}(z_i)/log(1/2r_i)
EDGE: ext:ds11-circleavg-bm | source/paper.txt#proof-upper-eq2.15@L823-L831 | in the S1-F1/F2 repair the Gaussian is a = h_{2r}(z)-h_1(z), a Brownian increment of variance log(2r)^-1
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-F2: variance of h_{2r}(z) - h_1(0) is log(1/2r) + 2 log abs(z) for abs(z)>=1+2r, so (2.15) fails as stated; repair: exponent (m^2 and M^2 min)/2 - o(1), or the F1 repair (exact for a = h_{2r} - h_1). S1-T9 indices.

NODE: ext:standard-gaussian-tail
KIND: external
TITLE: Standard Gaussian tail bound
STATEMENT_SOURCE: external:standard#gaussian-tail
PROOF_SOURCE: -
CONTRACT_ID: B.ext_standard_gaussian_tail
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: none (named standard result)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: First cited in slice B.

NODE: thm:1.5#upper-exponent
KIND: step
TITLE: Combination of (2.13)-(2.15): the summand is below r_i^x and the sum is at most 2 eps
STATEMENT_SOURCE: source/paper.txt#proof-upper-exponent@L833-L844
PROOF_SOURCE: source/paper.txt#proof-upper-exponent@L833-L844
CONTRACT_ID: B.thm_1_5_upper_exponent
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: x < xi(Q-M)l + (m^2 and M^2 min)/2 (alpha != 0) resp. xi(Q-M_{0,zeta})l (alpha=0); delta small
SOURCE_QUANTIFIERS: each i; then sum
SOURCE_CONCLUSION: (2.12) <= r_i^{x} and (2.11) <= eps + eps^{-1} sum r_i^x <= 2 eps provided delta <= eps^2 (and small)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.5#upper-independence, thm:1.5#upper-first-moment, thm:1.5#upper-second-moment, thm:1.5#upper-params, thm:1.5#upper-euclid-cover
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.5#upper-independence | source/paper.txt#proof-upper-exponent@L833-L838 | (2.12) equals the product of the two expectations
EDGE: thm:1.5#upper-first-moment | source/paper.txt#proof-upper-exponent@L833-L838 | (2.13) exponent xi Q l
EDGE: thm:1.5#upper-second-moment | source/paper.txt#proof-upper-exponent@L833-L838 | (2.14)-(2.15) exponents -l xi M and (m^2 and M^2)/2
EDGE: thm:1.5#upper-params | source/paper.txt#proof-upper-exponent@L840-L844 | choice of x makes the exponent strictly larger than x
EDGE: thm:1.5#upper-euclid-cover | source/paper.txt#proof-upper-exponent@L842-L844 | (2.9) with delta <= eps^2 bounds eps^-1 sum r_i^x by eps
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S1 5.5 step 9: exponent bookkeeping checked; r_i < 1.

NODE: thm:1.5#upper-tail-2.10
KIND: claim
TITLE: Claim (2.10): P(sum over I^{alpha,zeta} of (sup D_h)^l > eps) < 2 eps
STATEMENT_SOURCE: source/paper.txt#eq-2.10@L717-L728
PROOF_SOURCE: source/paper.txt#proof-upper-eq2.10@L751-L844
CONTRACT_ID: B.thm_1_5_upper_tail_2_10
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: any cover of X by Euclidean balls satisfying (2.9) with delta = eps^2 (S1-P8: delta <= eps^2)
SOURCE_QUANTIFIERS: for each eps>0
SOURCE_CONCLUSION: P(sum over i in I^{alpha,zeta} of (sup over u,v in B_{r_i}(z_i) of D_h(u,v))^l > eps) < 2 eps
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.5#upper-euclid-cover, thm:1.5#upper-markov, thm:1.5#upper-exponent
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.5#upper-euclid-cover | source/paper.txt#eq-2.10@L717-L720 | the covers satisfying (2.9)
EDGE: thm:1.5#upper-markov | source/paper.txt#proof-upper-eq2.11@L751-L776 | Markov step (2.11)
EDGE: thm:1.5#upper-exponent | source/paper.txt#proof-upper-exponent@L833-L844 | bound of the sum of expectations
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Source "claim (2.10)": displayed claim proved in L751-L844.

NODE: ext:standard-borel-cantelli
KIND: external
TITLE: Borel-Cantelli lemma
STATEMENT_SOURCE: external:standard#borel-cantelli
PROOF_SOURCE: -
CONTRACT_ID: B.ext_standard_borel_cantelli
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: none (named standard result)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: First cited in slice B.

NODE: thm:1.5#upper-cover-to-dim
KIND: step
TITLE: Claim (2.8) from (2.10) via Borel-Cantelli with eps = 2^{-k}
STATEMENT_SOURCE: source/paper.txt#eq-2.8@L698-L699
PROOF_SOURCE: source/paper.txt#proof-upper-bc@L845-L846
CONTRACT_ID: B.thm_1_5_upper_cover_to_dim
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: covers C_k depend on eps_k = 2^{-k}; l, zeta, x as in upper-params
SOURCE_QUANTIFIERS: a.s.
SOURCE_CONCLUSION: dim^gamma_H X^{alpha,zeta} <= l
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.5#upper-tail-2.10, ext:standard-borel-cantelli, def:dimQ, aux:ballcontent, ext:standard-hausdorff-measure
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.5#upper-tail-2.10 | source/paper.txt#proof-upper-bc@L845-L846 | (2.10) with eps = 2^{-k}
EDGE: ext:standard-borel-cantelli | source/paper.txt#proof-upper-bc@L845-L846 | summable failure probabilities 2 times 2^{-k}
EDGE: def:dimQ | source/paper.txt#eq-2.8@L698-L699 | conclusion is a bound on the quantum dimension (carrier change: Euclidean balls measured by sup of D_h to D_h content)
EDGE: aux:ballcontent | source/paper.txt#proof-upper-bc@L845-L846 | content-to-dimension passage
EDGE: ext:standard-hausdorff-measure | source/paper.txt#proof-upper-bc@L845-L846 | H^l-content small at arbitrarily small scales implies dimension at most l
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-G10/P4: pass via mu_H[l](X_n^{alpha,zeta}) = 0 rather than ball contents; diameters sup D_h over Euclidean balls, so the Euclidean-to-D_h cover conversion (a set of D_h-diameter d lies in a D_h ball of radius d) is an unstated step. Also (2.8) is for each fixed (l, zeta, n) and countably many rational l.

NODE: thm:1.5#upper-limit
KIND: step
TITLE: Limits l decreasing to the (2.7) bound and zeta to 0
STATEMENT_SOURCE: source/paper.txt#proof-upper-limit@L698-L704
PROOF_SOURCE: source/paper.txt#proof-upper-limit@L698-L704
CONTRACT_ID: B.thm_1_5_upper_limit
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (2.8) for every admissible l and zeta; Lemma 2.1: dim^gamma(X cap T^alpha) <= dim^gamma X^{alpha,zeta} + zeta; m,M tend to alpha
SOURCE_QUANTIFIERS: a.s.
SOURCE_CONCLUSION: dim^gamma_H(X cap T^alpha) <= (1/(xi(Q-alpha))) max(dim^0_H X - alpha^2/2, 0)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.5#upper-cover-to-dim, lem:2.1, thm:1.5#upper-params
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.5#upper-cover-to-dim | source/paper.txt#proof-upper-limit@L698-L704 | (2.8) at each l, zeta
EDGE: lem:2.1 | source/paper.txt#proof-upper-limit@L700-L701 | dim^gamma(X cap T^alpha) <= dim^gamma X^{alpha,zeta} + zeta
EDGE: thm:1.5#upper-params | source/paper.txt#proof-upper-limit@L698-L704 | range of admissible l; right side of (2.7) tends to the target as zeta tends to 0 (m, M continuous in zeta)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S1 5.5 step 11: countably many rational l, zeta = 1/k, n; max(.,0) branch: when (2.7) right side is negative any l>0 is admissible.

NODE: thm:1.5#proof-upper
KIND: step
TITLE: Proof of Theorem 1.5, upper bound for the quantum dimension of X cap T^alpha
STATEMENT_SOURCE: source/paper.txt#thm1.5-upper@L355-L362
PROOF_SOURCE: source/paper.txt#proof-upper@L679-L846
CONTRACT_ID: B.thm_1_5_proof_upper
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X deterministic bounded (after reduction); h normalized whole-plane GFF
SOURCE_QUANTIFIERS: alpha in [-2,2]; a.s.
SOURCE_CONCLUSION: dim^gamma_H(X cap T^alpha) <= (1/(xi(Q-alpha))) max(dim^0_H X - alpha^2/2, 0)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, red:normalize, thm:1.5#upper-limit
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#proof-upper@L679-L682 | setting
EDGE: red:normalize | source/paper.txt#proof-upper@L650-L659 | standing reductions made at the start of Section 2.2
EDGE: thm:1.5#upper-limit | source/paper.txt#proof-upper@L698-L704 | conclusion of the argument
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Statement half of Thm 1.5 (upper bound of (1.12)).

NODE: ext:dfg19-prop3.9
KIND: external
TITLE: [DFG+19, Proposition 3.9]: moment bound for the sup of D_h over a ball (base LQGMetric)
STATEMENT_SOURCE: external:DFG+19#prop3.9
PROOF_SOURCE: -
CONTRACT_ID: B.ext_dfg19_prop3_9
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: none (cited result)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: In the base library. First cited in slice B.

NODE: ext:dfg19-prop3.1
KIND: external
TITLE: [DFG+19, Proposition 3.1]: lower tail for D_h-distance between two continua (base LQGMetric)
STATEMENT_SOURCE: external:DFG+19#prop3.1
PROOF_SOURCE: -
CONTRACT_ID: B.ext_dfg19_prop3_1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: none (cited result)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: In the base library. First cited in slice B.

NODE: lem:2.7#instantiate
KIND: application
TITLE: Apply DFG+19 Prop 3.1 at z = 0 with c_r = r^{xi Q}, A = r^{-zeta}, K1, K2
STATEMENT_SOURCE: source/paper.txt#proof-lem2.7@L885-L886
PROOF_SOURCE: source/paper.txt#proof-lem2.7@L885-L886
CONTRACT_ID: B.lem_2_7_instantiate
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: K1 = boundary of B_{7/8}(0); K2 = boundary of B_{5/8}(0); A = r^{-zeta}; c_r = r^{xi Q}
SOURCE_QUANTIFIERS: z = 0, r small
SOURCE_CONCLUSION: D_h(boundary B_{7r/8}(0), boundary B_{5r/8}(0)) >= r^{xi Q + zeta} e^{xi h_r(0)} with probability 1 - O_r(r^{p}) for every p
CONSTANT_SCOPE: rate depends on zeta only
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:dfg19-prop3.1, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: ext:dfg19-prop3.1 | source/paper.txt#proof-lem2.7@L885-L886 | cited with the stated K1, K2, A, c_r
EDGE: asm:setting | source/paper.txt#proof-lem2.7@L885-L886 | c_r = r^{xi Q} scaling and setting
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-T3: "1 - O_r(r^{-p})" should read 1 - O_r(r^p). K1, K2 compact connected disjoint (S1 5.6). Base adds hypothesis U connected, harmless for U = C (S2 5.1).

NODE: lem:2.7#general-centre
KIND: step
TITLE: Transfer to every centre z by translation invariance and Axiom IV (rate uniform in z)
STATEMENT_SOURCE: source/paper.txt#proof-lem2.7-centre@L886-L888
PROOF_SOURCE: source/paper.txt#proof-lem2.7-centre@L886-L888
CONTRACT_ID: B.lem_2_7_general_centre
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: translation invariance modulo constant; Axiom IV
SOURCE_QUANTIFIERS: z in C
SOURCE_CONCLUSION: same estimate at z with the same rate
CONSTANT_SCOPE: rate depends on zeta but not on z
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.7#instantiate, asm:setting, ext:ds11-wpgff-affine-invariance
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.7#instantiate | source/paper.txt#proof-lem2.7-centre@L886-L888 | case z = 0
EDGE: asm:setting | source/paper.txt#proof-lem2.7-centre@L886-L888 | Axiom IV (translation) for the metric
EDGE: ext:ds11-wpgff-affine-invariance | source/paper.txt#proof-lem2.7-centre@L886-L888 | translation invariance of the law of h modulo additive constant, uniform in z
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:2.7
KIND: lemma
TITLE: Lemma 2.7: superpolynomially likely lower bound for the distance between concentric annuli boundaries
STATEMENT_SOURCE: source/paper.txt#lem2.7@L876-L880
PROOF_SOURCE: source/paper.txt#proof-lem2.7@L885-L888
CONTRACT_ID: B.lem_2_7
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: zeta>0; z in C
SOURCE_QUANTIFIERS: as r tends to 0 (probability 1 - O_r(r^{-p}) for every p>0)
SOURCE_CONCLUSION: D_h(boundary B_{7r/8}(z), boundary B_{5r/8}(z)) >= r^{xi Q + zeta} e^{xi h_r(z)}
CONSTANT_SCOPE: rate depends on zeta, not on z
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, lem:2.7#instantiate, lem:2.7#general-centre
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#lem2.7@L876-L880 | setting
EDGE: lem:2.7#instantiate | source/paper.txt#proof-lem2.7@L885-L886 | z = 0
EDGE: lem:2.7#general-centre | source/paper.txt#proof-lem2.7@L886-L888 | general z
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Probability error O_r(r^{p}) not r^{-p} (S1-T3).

NODE: lem:2.6#lattice-union-bound
KIND: step
TITLE: Union bound over the lattice (r^2 Z^2 and n^{-2} Z^2) and over n >= 1/(2 eps): (2.19), (2.20)
STATEMENT_SOURCE: source/paper.txt#proof-lem2.6-eq2.19@L889-L902
PROOF_SOURCE: source/paper.txt#proof-lem2.6-eq2.19@L889-L902
CONTRACT_ID: B.lem_2_6_lattice_union_bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Lemma 2.7 with zeta/2; lattice of about n^4 points in B_1(U); superpolynomial failure rates
SOURCE_QUANTIFIERS: as eps tends to 0
SOURCE_CONCLUSION: with superpolynomially high probability: D_h(boundary B_{7/(8n)}(z), boundary B_{5/(8n)}(z)) >= n^{-(xi Q + zeta/2)} e^{xi h_{1/n}(z)} for all z in B_1(U) cap n^{-2}Z^2 and n >= 1/(2 eps)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.7
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.7 | source/paper.txt#proof-lem2.6-eq2.19@L889-L902 | Lemma 2.7 (with zeta/2) summed over polynomially many points and scales
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S1 5.6: convergence of the sum checked.

NODE: lem:2.6#circleavg-continuity
KIND: application
TITLE: Circle-average continuity (2.21) from GHM15 Lemma 3.13 and HMP10 Proposition 2.1
STATEMENT_SOURCE: source/paper.txt#eq-2.21@L904-L908
PROOF_SOURCE: source/paper.txt#eq-2.21@L904-L908
CONTRACT_ID: B.lem_2_6_circleavg_continuity
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: U bounded; eps>0 small
SOURCE_QUANTIFIERS: with probability tending to 1 as eps tends to 0
SOURCE_CONCLUSION: abs(h_r(z) - h_{r'}(z')) <= abs((z,r)-(z',r'))^{99/200} / r^{1/2} for all z,z' in U (S1-T5: in B_1(U)) and r,r' in (0,eps] with r/r' in [1/2,2]
CONSTANT_SCOPE: constant 1
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ghm15:lem3.13
ROUTES: -
ROUTE_FOR: -
EDGE: ghm15:lem3.13 | source/paper.txt#eq-2.21@L904-L905 | "see e.g. [GHM15, Lemma 3.13]": continuity modulus of the circle-average process
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-G6/S3-P3: GHM 3.13 has a random constant C (probability tending to 1 as C tends to infinity); passage to constant 1 for r,r' <= eps requires an extra argument (about 80 lines). Canonical: circle-average continuity (2.11 in the spec) = ghm15:lem3.13 + hmp10:prop2.1 (owner E). S1-T5.

NODE: lem:2.6#select-lattice-annulus
KIND: step
TITLE: Choice of n and lattice point z', annulus inclusion, comparison (2.22)
STATEMENT_SOURCE: source/paper.txt#proof-lem2.6-eq2.22@L909-L919
PROOF_SOURCE: source/paper.txt#proof-lem2.6-eq2.22@L909-L919
CONTRACT_ID: B.lem_2_6_select_lattice_annulus
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: epsilon small; r in (0,eps]; z in U
SOURCE_QUANTIFIERS: for each r and z
SOURCE_CONCLUSION: exists n in N with abs(1/n - r) <= 4r^2 and z' in B_1(U) cap n^{-2}Z^2 with abs(z-z') <= 4r^2; abs(h_r(z) - h_{1/n}(z')) <= C r^{49/100}; annulus B_{7/(8n)}(z') minus B_{5/(8n)}(z') inside B_r(z) minus B_{r/2}(z); hence D_h(boundary B_r(z), boundary B_{r/2}(z)) >= D_h(boundary B_{7/(8n)}(z'), boundary B_{5/(8n)}(z'))
CONSTANT_SCOPE: C universal
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.6#circleavg-continuity, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.6#circleavg-continuity | source/paper.txt#eq-2.22@L915-L917 | (2.21) with r' = 1/n gives (2.22)
EDGE: asm:setting | source/paper.txt#proof-lem2.6-annulus@L917-L919 | D_h is a length metric: every path from the inner to the outer circle crosses the thin annulus
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-G7/F3: the crossing argument (about 150 lines) that an annulus inclusion B_{7/(8n)}(z') minus B_{5/(8n)}(z') in B_r(z) minus B_{r/2}(z) forces D_h(boundary B_r(z), boundary B_{r/2}(z)) >= D_h(boundary B_{7/(8n)}(z'), boundary B_{5/(8n)}(z')) is stated without proof (D_h is a length metric); the choice of n and z' has abs(1/n - r) <= 4r^2 in the TeX (paper.txt L911 shows 4r only because pdftotext drops the superscript); annulus inclusion checked for r < 0.0276 (S1 5.6).

NODE: lem:2.6#conclude
KIND: step
TITLE: Combining (2.20) at z' with (2.22) to get (2.17)
STATEMENT_SOURCE: source/paper.txt#proof-lem2.6-conclude@L919-L927
PROOF_SOURCE: source/paper.txt#proof-lem2.6-conclude@L919-L927
CONTRACT_ID: B.lem_2_6_conclude
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: events (2.20) and (2.21) hold; eps small
SOURCE_QUANTIFIERS: all r in (0,eps], z in U
SOURCE_CONCLUSION: D_h(boundary B_r(z), boundary B_{r/2}(z)) >= r^{xi Q + zeta} e^{xi h_r(z)}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.6#lattice-union-bound, lem:2.6#select-lattice-annulus
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.6#lattice-union-bound | source/paper.txt#proof-lem2.6-conclude@L919-L923 | (2.20) at z' in place of z
EDGE: lem:2.6#select-lattice-annulus | source/paper.txt#proof-lem2.6-conclude@L919-L923 | annulus inclusion and (2.22)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-F3: "2 r^{...}" is wrong; correct factor (1-4r)^{xi Q + zeta/2} >= 1/2; harmless since r^{zeta/2} absorbs constants.

NODE: lem:2.6
KIND: lemma
TITLE: Lemma 2.6: uniform lower bound for the D_h-distance between concentric circles
STATEMENT_SOURCE: source/paper.txt#lem2.6@L865-L870
PROOF_SOURCE: source/paper.txt#proof-lem2.6@L889-L927
CONTRACT_ID: B.lem_2_6
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: U bounded open subset of C; zeta>0
SOURCE_QUANTIFIERS: with probability tending to 1 as eps tends to 0
SOURCE_CONCLUSION: D_h(boundary B_r(z), boundary B_{r/2}(z)) >= r^{xi Q + zeta} e^{xi h_r(z)} for all z in U and all r in (0,eps]
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, lem:2.6#conclude
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#lem2.6@L865-L870 | setting
EDGE: lem:2.6#conclude | source/paper.txt#proof-lem2.6@L889-L927 | the proof concludes with the combination step
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: P-to-a.s. (not stated in the source): the conclusion is in probability, but the events {(2.17) holds for all z in U and r in (0,eps]} increase as eps decreases, so a.s. there is a random eps; taking U = B_n(0) for n in N gives a.s. for every bounded U. Consumers prop:2.5#apply-lem2.6 and prop:2.5#exponent-chain use this a.s. form (same argument as lem:2.3#as-from-prob).

NODE: prop:2.5#reduce-bounded
KIND: step
TITLE: Reduction of Prop 2.5 to whole-plane GFF and X inside a deterministic bounded open set
STATEMENT_SOURCE: source/paper.txt#prop2.5-reduction@L858-L859
PROOF_SOURCE: source/paper.txt#prop2.5-reduction@L858-L859
CONTRACT_ID: B.prop_2_5_reduce_bounded
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: as in Section 2.2 (red:normalize)
SOURCE_QUANTIFIERS: WLOG; then exhaustion of X by bounded pieces
SOURCE_CONCLUSION: suffices: h whole-plane GFF, X contained in a deterministic bounded open subset
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: red:normalize, ext:standard-hausdorff-measure
ROUTES: -
ROUTE_FOR: -
EDGE: red:normalize | source/paper.txt#prop2.5-reduction@L858-L859 | "as in Section 2.2"
EDGE: ext:standard-hausdorff-measure | source/paper.txt#prop2.5-reduction@L858-L859 | countable stability on the Euclidean side, monotonicity on the quantum side for bounded pieces
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-P12/G2: dim^0(X cap T^alpha) = sup_n dim^0(X_n cap T^alpha) with X_n = X cap B_n(0), dim^gamma(X cap T^alpha) >= sup_n dim^gamma(X_n cap T^alpha); inherits S1-G1.

NODE: prop:2.5#quantum-cover
KIND: step
TITLE: Cover of X^{alpha,zeta} by D_h balls, Euclidean radii r_i (2.25) and the bound (2.27)
STATEMENT_SOURCE: source/paper.txt#prop2.5-quantum-cover@L939-L952
PROOF_SOURCE: source/paper.txt#prop2.5-quantum-cover@L939-L965
CONTRACT_ID: B.prop_2_5_quantum_cover
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: l in (dim^gamma X^{alpha,zeta}, ...); each delta>0 gives cover by D_h balls with sum of D_h radii^l < delta (2.24)
SOURCE_QUANTIFIERS: for each i
SOURCE_CONCLUSION: r_i := sup of abs(u - z_i) over u in the D_h ball; D_h(boundary B_{r_i}(z_i), boundary B_{r_i/2}(z_i)) <= tilde r_i (2.27); tilde r_i < delta^{1/l}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:dimQ, aux:ballcontent, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: def:dimQ | source/paper.txt#prop2.5-quantum-cover@L939-L946 | definition of quantum dimension gives (2.24)
EDGE: aux:ballcontent | source/paper.txt#prop2.5-quantum-cover@L939-L946 | ball-content definition with centres in the set
EDGE: asm:setting | source/paper.txt#prop2.5-quantum-cover@L961-L965 | D_h is a length metric used for (2.27)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-P2: the range "(dim^gamma X^{alpha,zeta}, d_gamma]" is empty in the extremal case; use (dim, infinity). S1-G8: r_i may be infinite unless D_h-bounded implies Euclidean bounded; open ball does not contain a boundary point at distance exactly r_i (closed balls or radius 2r_i); (2.27) via near-optimal paths.

NODE: prop:2.5#holder-step
KIND: application
TITLE: Euclidean radii controlled by D_h radii through local Holder continuity of the identity map
STATEMENT_SOURCE: source/paper.txt#prop2.5-holder@L973-L978
PROOF_SOURCE: source/paper.txt#prop2.5-holder@L973-L978
CONTRACT_ID: B.prop_2_5_holder_step
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: chi < 1/(xi(Q+2)); tilde r_i < delta^{1/l}
SOURCE_QUANTIFIERS: for delta below a threshold independent of X
SOURCE_CONCLUSION: r_i < tilde r_i^chi < delta^{chi/l} for all i
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dfg19:thm1.7.holder, prop:2.5#quantum-cover
ROUTES: -
ROUTE_FOR: -
EDGE: dfg19:thm1.7.holder | source/paper.txt#prop2.5-holder@L974-L977 | [DFG+19, Thm 1.7] as recalled in Remark 1.9: identity (U,D_h) to U is locally Holder with exponents chi < 1/(xi(Q+2))
EDGE: prop:2.5#quantum-cover | source/paper.txt#prop2.5-holder@L973-L973 | tilde r_i < delta^{1/l} from (2.24)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-P9/T8: Holder gives r_i <= C_K tilde r_i^chi with random constant C_K on a compact K; the quantum balls must lie in a fixed compact (D_h-bounded implies Euclid bounded, S1-G8). Only smallness of r_i is used.

NODE: prop:2.5#apply-lem2.2
KIND: application
TITLE: Application of Lemma 2.2 centred at z_i with Euclidean radius r_i, giving (2.28)
STATEMENT_SOURCE: source/paper.txt#prop2.5-eq2.28@L978-L983
PROOF_SOURCE: source/paper.txt#prop2.5-eq2.28@L978-L983
CONTRACT_ID: B.prop_2_5_apply_lem2_2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: distance from z_i to X^{alpha,zeta} is at most r_i (a point of X^{alpha,zeta} in the D_h ball is within r_i of z_i)
SOURCE_QUANTIFIERS: a.s.; delta below a threshold depending on X
SOURCE_CONCLUSION: h_{r_i}(z_i)/log(1/r_i) >= m_{alpha,zeta} for all i
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.2, prop:2.5#holder-step, prop:2.5#quantum-cover
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.2 | source/paper.txt#prop2.5-eq2.28@L978-L983 | lower bound of Lemma 2.2 at scale r_i < delta
EDGE: prop:2.5#holder-step | source/paper.txt#prop2.5-eq2.28@L978-L979 | r_i < delta^{chi/l} makes the Lemma 2.2 threshold applicable
EDGE: prop:2.5#quantum-cover | source/paper.txt#prop2.5-eq2.28@L978-L983 | each quantum ball meets X^{alpha,zeta} and r_i (2.25) is its Euclidean radius, so z_i is within r_i of X^{alpha,zeta}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S1 5.6: balls missing X^{alpha,zeta} are discarded. Requires r_i < 1.

NODE: prop:2.5#apply-lem2.6
KIND: application
TITLE: Application of Lemma 2.6 at centres z_i, radii r_i, combined with (2.27)
STATEMENT_SOURCE: source/paper.txt#prop2.5-lem2.6@L984-L990
PROOF_SOURCE: source/paper.txt#prop2.5-lem2.6@L984-L990
CONTRACT_ID: B.prop_2_5_apply_lem2_6
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z_i in a bounded set; r_i < delta^{chi/l} <= eps
SOURCE_QUANTIFIERS: a.s.; delta small
SOURCE_CONCLUSION: tilde r_i >= r_i^{xi Q + zeta} e^{xi h_{r_i}(z_i)} for all i
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.6, prop:2.5#quantum-cover, prop:2.5#holder-step
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.6 | source/paper.txt#prop2.5-lem2.6@L984-L986 | lower bound of D_h(boundary B_{r_i}, boundary B_{r_i/2}) uniform over all centres and radii
EDGE: prop:2.5#quantum-cover | source/paper.txt#prop2.5-lem2.6@L988-L990 | (2.27) upper bound by tilde r_i
EDGE: prop:2.5#holder-step | source/paper.txt#prop2.5-lem2.6@L984-L986 | r_i < delta^{chi/l} <= eps places the radii inside the range of Lemma 2.6
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The uniformity over all balls is why X need not be independent of h (L860-L863).

NODE: prop:2.5#exponent-chain
KIND: step
TITLE: Exponent chain giving (2.26): sum of r_i^{(xi(Q-m)+zeta)l} < eps
STATEMENT_SOURCE: source/paper.txt#eq-2.26@L954-L960
PROOF_SOURCE: source/paper.txt#prop2.5-exponent@L988-L1000
CONTRACT_ID: B.prop_2_5_exponent_chain
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: h_{r_i}(z_i) >= m log(1/r_i); tilde r_i >= r_i^{xi Q + zeta} e^{xi h}; r_i < 1; m < Q
SOURCE_QUANTIFIERS: a.s.; each eps>0 and set; delta small
SOURCE_CONCLUSION: sum over i of r_i^{(xi(Q-m)+zeta)l} <= sum of tilde r_i^l < delta < eps
CONSTANT_SCOPE: delta depends on eps and the set
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:2.5#apply-lem2.2, prop:2.5#apply-lem2.6, prop:2.5#quantum-cover, eq:2.3
ROUTES: -
ROUTE_FOR: -
EDGE: prop:2.5#apply-lem2.2 | source/paper.txt#prop2.5-exponent@L992-L997 | (2.28) lower bound on h_{r_i}(z_i)
EDGE: prop:2.5#apply-lem2.6 | source/paper.txt#prop2.5-exponent@L988-L1000 | tilde r_i >= r_i^{xi Q + zeta} e^{xi h}
EDGE: prop:2.5#quantum-cover | source/paper.txt#prop2.5-exponent@L996-L1000 | sum of tilde r_i^l < delta from (2.24)
EDGE: eq:2.3 | source/paper.txt#prop2.5-exponent@L991-L997 | m_{alpha,zeta} in the exponent xi(Q-m)+zeta
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-T4: (2.26) as printed has exponent (xi(Q-m) - zeta) l; the proof gives (xi(Q-m)+zeta) l. xi, Q - m > 0.

NODE: prop:2.5#claim-2.23
KIND: claim
TITLE: Claim (2.23): (xi(Q-m) + zeta) l >= dim^0_H X^{alpha,zeta} for every l above dim^gamma X^{alpha,zeta}
STATEMENT_SOURCE: source/paper.txt#eq-2.23@L932-L936
PROOF_SOURCE: source/paper.txt#prop2.5-claim@L1001-L1003
CONTRACT_ID: B.prop_2_5_claim_2_23
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: zeta small; X subset of bounded open set; l in (dim^gamma X^{alpha,zeta}, d_gamma] (S1-P2: (dim, infinity))
SOURCE_QUANTIFIERS: a.s.; every Borel X in the bounded set; every such l
SOURCE_CONCLUSION: (xi(Q - m_{alpha,zeta}) + zeta) l >= dim^0_H X^{alpha,zeta}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:2.5#exponent-chain, prop:2.5#quantum-cover, aux:ballcontent, eq:2.3
ROUTES: -
ROUTE_FOR: -
EDGE: prop:2.5#exponent-chain | source/paper.txt#prop2.5-claim@L1000-L1003 | (2.26) for every eps gives the Euclidean content of X^{alpha,zeta} at exponent (xi(Q-m)+zeta) l is zero
EDGE: aux:ballcontent | source/paper.txt#prop2.5-claim@L1000-L1003 | translation of small sums of powers of Euclidean radii into dim^0 bound (carrier change D_h to Euclidean)
EDGE: prop:2.5#quantum-cover | source/paper.txt#prop2.5-claim@L1000-L1003 | the balls B_{r_i}(z_i) with sum of r_i powers small cover X^{alpha,zeta} (quantum balls lie in them)
EDGE: eq:2.3 | source/paper.txt#prop2.5-claim@L932-L936 | m_{alpha,zeta} in the claim (2.23)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-P2 (l range), S1-T4 (sign), S1-P11 (holds a.s. simultaneously for all alpha and all X not only Borel).

NODE: prop:2.5#limits
KIND: step
TITLE: Limits l to dim^gamma, zeta to 0 and application to X cap T^alpha
STATEMENT_SOURCE: source/paper.txt#prop2.5-limits@L937-L938
PROOF_SOURCE: source/paper.txt#prop2.5-limits@L937-L938
CONTRACT_ID: B.prop_2_5_limits
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (2.23); Lemma 2.1; alpha in [-2,2]
SOURCE_QUANTIFIERS: a.s.
SOURCE_CONCLUSION: dim^gamma_H(X cap T^alpha) >= dim^0_H(X cap T^alpha) / (xi(Q-alpha))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:2.5#claim-2.23, lem:2.1, prop:2.5#reduce-bounded, def:thickPts, eq:2.3
ROUTES: -
ROUTE_FOR: -
EDGE: prop:2.5#claim-2.23 | source/paper.txt#prop2.5-limits@L937-L938 | send l to dim^gamma X^{alpha,zeta}
EDGE: lem:2.1 | source/paper.txt#prop2.5-limits@L937-L938 | dim^0 X^{alpha,zeta} >= dim^0(X cap T^alpha) - zeta
EDGE: prop:2.5#reduce-bounded | source/paper.txt#prop2.5-limits@L928-L931 | extension from bounded pieces to arbitrary Borel X
EDGE: def:thickPts | source/paper.txt#prop2.5-limits@L937-L938 | T^alpha of the set to which the claim is applied
EDGE: eq:2.3 | source/paper.txt#prop2.5-limits@L937-L938 | m_{alpha,zeta} tends to alpha as zeta tends to 0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-P3: dim^gamma X^{alpha,zeta} is not bounded by dim^gamma(X cap T^alpha); apply (2.23) to X' = X cap T^alpha so X'^{alpha,zeta} is a subset of X cap T^alpha. Needs (2.23) for arbitrary subsets (S1-P11).

NODE: prop:2.5
KIND: theorem
TITLE: Proposition 2.5: pathwise lower bound for quantum dimension of thick points
STATEMENT_SOURCE: source/paper.txt#prop2.5@L851-L855
PROOF_SOURCE: source/paper.txt#proof-prop2.5@L928-L1003
CONTRACT_ID: paper.prop_2_5
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting of Theorem 1.5 (gamma in (0,2), D_h a gamma-LQG metric, h whole-plane GFF plus continuous function, U = C); alpha in [-2,2]
SOURCE_QUANTIFIERS: alpha fixed; almost surely; for every Borel X in U
SOURCE_CONCLUSION: dim^gamma_H(X cap T^alpha) >= dim^0_H(X cap T^alpha) / (xi(Q-alpha))
CONSTANT_SCOPE: none (no independence of X and h required)
FROZEN_FILE: LQGMetricKPZ/Frozen/Anchors/prop_2_5.lean
FROZEN_DECL: LQGMetricKPZ.prop_2_5
FROZEN_ANCHOR_ID: thm.prop_2_5.v1
FROZEN_ABI_SHA256: bb77c01176d24360e308275a23eba6347047fa404a7fcb3e11c948d5b1057495
DEPS: asm:setting, def:thickPts, def:dimQ, prop:2.5#limits
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#prop2.5@L851-L852 | setting of Theorem 1.5
EDGE: def:thickPts | source/paper.txt#prop2.5@L851-L855 | T^alpha
EDGE: def:dimQ | source/paper.txt#prop2.5@L851-L855 | dim^gamma_H
EDGE: prop:2.5#limits | source/paper.txt#proof-prop2.5@L928-L1003 | conclusion of the proof
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Anchor node; Lean statement frozen, no inference from it. The proof text is L928-L1003 (named thm:1.5#proof-lower in the spec).

NODE: thm:1.5#proof-lower
KIND: step
TITLE: Proof of Theorem 1.5, lower bound: Prop 2.5 plus the Euclidean thick-point dimension (1.11)
STATEMENT_SOURCE: source/paper.txt#thm1.5-lower@L355-L362
PROOF_SOURCE: source/paper.txt#thm1.5-lower-proof@L856-L857
CONTRACT_ID: B.thm_1_5_proof_lower
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X deterministic or random independent of h; alpha in [-2,2]
SOURCE_QUANTIFIERS: a.s.
SOURCE_CONCLUSION: dim^gamma_H(X cap T^alpha) >= (1/(xi(Q-alpha))) max(dim^0_H X - alpha^2/2, 0)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:2.5, ghm15:thm4.1.lower, red:normalize
ROUTES: -
ROUTE_FOR: -
EDGE: prop:2.5 | source/paper.txt#thm1.5-lower-proof@L856-L857 | "immediate consequence of Proposition 2.5"
EDGE: ghm15:thm4.1.lower | source/paper.txt#thm1.5-lower-proof@L856-L857 | (1.11): dim^0(X cap T^alpha) = max(dim^0 X - alpha^2/2, 0); this is where independence of X and h enters
EDGE: red:normalize | source/paper.txt#thm1.5-lower-proof@L856-L857 | (1.11) is for the normalized whole-plane GFF and deterministic bounded X; the consumer h is GFF plus continuous, so thick points and the additive constant are reduced first
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Spec: proof text range for thm:1.5#proof-lower is L928-L1003 (that is the proof of Prop 2.5, owned here as prop:2.5 steps); this node is the short deduction at L856-L857. S1-G9: (1.11) for alpha < 0, whole plane and random independent X is in slice E.

NODE: thm:1.5#proof
KIND: step
TITLE: Assembly of the proof of Theorem 1.5 (Section 2): upper and lower bounds
STATEMENT_SOURCE: source/paper.txt#thm1.5@L355-L362
PROOF_SOURCE: source/paper.txt#sec2-proof@L570-L1003
CONTRACT_ID: B.thm_1_5_proof
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Theorem 1.5 hypotheses
SOURCE_QUANTIFIERS: alpha in [-2,2]; a.s.
SOURCE_CONCLUSION: equality (1.12)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.5#proof-upper, thm:1.5#proof-lower
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.5#proof-upper | source/paper.txt#sec2.2@L649-L846 | upper bound (Section 2.2)
EDGE: thm:1.5#proof-lower | source/paper.txt#sec2.3@L847-L857 | lower bound (Section 2.3)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Consumers (thm:1.5.det / thm:1.5.indep, slice A) record DEPS on this assembly ID.
## Coverage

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

## Report

- **Source ranges read:** `source/paper.txt` L570-L1003 (slice B in full) plus L336-L362 (Thm 1.5 statement); `EXTRACTION_SPEC.md`; `graph/INVENTORY.md`; `graph/anchor-table.md`; the frozen statement of `prop:2.5` (statement only); `ERRATA.md`; `review/source-audit/S1.md` (§5-§6 for the §2 findings) and S2/S3 only via grep for cross-references to Lemmas 2.3/2.4/2.7. The TeX was not re-read (formulas taken from the transcript plus the S1 audit, which states that PDF and TeX agree).
- **Nodes:** 50 (1 frozen anchor `prop:2.5`; 6 lemma nodes `lem:2.1`, `lem:2.2`, `lem:2.3`, `lem:2.4`, `lem:2.6`, `lem:2.7`; 2 definitions `eq:2.1`, `eq:2.3`; `red:normalize`; `thm:1.5#proof-upper`, `#proof-lower`, `#proof`; 1 claim node `thm:1.5#upper-tail-2.10`; step/application nodes for the rest; 6 external). **Edges:** 110 (one EDGE line per DEPS entry). No route nodes (the source gives a single route for every item in B).
- **Coverage:** 59 ITEM records = 52 inventory items of slice B + 7 added (`inv:eq:2.5`, `inv:eq:2.21` missing from the mechanical inventory; `inv:L650:reductions-2.2`, `inv:L856:thm1.5-lower-deduction`, `inv:L858:reductions-2.3`, `inv:L973:holder-step`, `inv:L1001:thm1.5-assembly`). Mapped to nodes: 53. EXCLUDED: 6 (4 headings; 2 attribution-only citations, L575 and L579 GHM15).
- **Cross-slice edges (canonical IDs not owned by B):** `asm:setting`, `def:thickPts`, `def:dimQ`, `aux:ballcontent` (A); `ext:standard-hausdorff-measure` (A, AUTO-2; B does not define it); `ghm15:lem3.15`, `ghm15:lem3.13`, `ghm15:thm4.1.lower`, `hmp10:prop2.1`, `dfg19:thm1.7.holder` (E). Consumers of B nodes: slice A roots `thm:1.5.det/indep` should record DEPS on `thm:1.5#proof` (and Cor 1.7 / Thm 1.8 on `thm:1.5#proof-upper`/`prop:2.5`); `red:normalize` is also used by slices C.
- **Alternate routes:** none.
- **SOURCE_GAP nodes:** `red:normalize` (S1-G1), `lem:2.1#countable-stability` (S1-P10/G3), `lem:2.3#as-from-prob` (S1-P5/G4, S3-F1), `lem:2.4#instantiate` (S1-P7), `thm:1.5#upper-params` (S1-P1), `thm:1.5#upper-euclid-cover` (S1-P4/P8), `thm:1.5#upper-independence` (S1-F1), `thm:1.5#upper-second-moment` (S1-F2), `thm:1.5#upper-cover-to-dim` (S1-G10), `lem:2.7#instantiate` (S1-T3), `lem:2.6#circleavg-continuity` (S1-G6), `lem:2.6#select-lattice-annulus` (S1-G7), `lem:2.6#conclude` (S1-F3), `prop:2.5#reduce-bounded` (S1-P12), `prop:2.5#quantum-cover` (S1-P2/G8), `prop:2.5#holder-step` (S1-P9), `prop:2.5#exponent-chain` (S1-T4), `prop:2.5#claim-2.23` (S1-P2), `prop:2.5#limits` (S1-P3). They are marked as `SOURCE_GAP:` in NOTE where the source asserts or misstates a bridge.
- **New `ext:` IDs introduced (owned by B):** `ext:dfg19-prop3.9`, `ext:dfg19-prop3.1`, `ext:ds11-circleavg-indep` ([DS11 §3.1]; slice C also cites it), `ext:ms17-prop2.8`, `ext:standard-borel-cantelli`, `ext:standard-gaussian-tail`. Referenced but not defined: `ext:standard-hausdorff-measure`.
- **Uncertainties:**
  1. `thm:1.5#proof-lower` is defined as the short deduction L856-L857 (Prop 2.5 + (1.11)), while the spec assigns it L928-L1003, which is the proof text of Prop 2.5; those lines are spread over the `prop:2.5#...` steps (so the anchor `prop:2.5` is not a consumer of `thm:1.5#proof-lower`). The orchestrator may prefer renaming.
  2. `lem:2.3` has an edge to `ghm15:lem3.15` both directly (spec-mandated) and through `lem:2.3#as-from-prob` (a transitive duplicate).
  3. `thm:1.5#upper-cover-to-dim` contains a carrier-change from Euclidean-ball covers with sup D_h to D_h content that the source does not state.
  4. `asm:setting` is not listed in the DEPS of every sub-step (only where an assumption such as Axiom II/III/IV, translation invariance or the D_h length property is used).
  5. `eq:1.11` is not cited as `eq:1.11` but as `ghm15:thm4.1.lower` per spec; S1-T6 notes (1.11) is not actually used at L705-L708 so no edge was made there.
  6. Kind `claim` used for `thm:1.5#upper-tail-2.10` (displayed claim (2.10)); step could be used instead.
  7. Locators for several multi-line displays use approximate line ranges taken from the numbered transcript.
- **Confirmations:** no Lean evidence was sought (only the statement of the frozen file `prop_2_5.lean` was read, to copy identity fields from `anchor-table.md`; it was not edited or used to infer an ABI); no Internal/Infrastructure/.lake/review/plans/approvals/tools/ref, proof bodies, STATUS.md or axioms were read; no other file was changed. The only project file written is `graph/packets/slice-B.md`; generator scripts lived in the session scratchpad.
