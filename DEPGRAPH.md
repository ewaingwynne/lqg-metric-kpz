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
GLOBAL_REVIEWER: -
GLOBAL_REVIEW_REF: -

The dependency direction is `NODE -> prerequisite`. `DEPS` is conjunctive.
`ROUTES` lists alternative `KIND: route` nodes; one route is sufficient.
Lean fields are initialized planning metadata and are not evaluated here.

## Nodes

NODE: def:1.1
KIND: definition
TITLE: Definition 1.1: D-length of a curve, length space, internal metric, continuous metric
STATEMENT_SOURCE: source/paper.txt#def1.1@L210-L238
PROOF_SOURCE: -
CONTRACT_ID: A.def_1_1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (X,D) a metric space (for the internal metric D is allowed to take the value infinity); for a continuous metric X is an open subset of C
SOURCE_QUANTIFIERS: curve P:[a,b]->X; partitions T of [a,b]; x,y in X; eps>0; Y subset X
SOURCE_CONCLUSION: len(P;D)=sup over partitions of sum D(P(t_i),P(t_{i-1})); length space: for all x,y,eps exists a curve of length <= D(x,y)+eps; D(x,y;Y)=inf of len(P;D) over paths P in Y from x to y (1.4); D is a continuous metric on open X if it induces the Euclidean topology
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Typo T2 (S1): index sets j>=0 versus j>=1 belong to (1.8), not here. Local-uniform topology on continuous metrics is part of the measurability setting of asm:setting.

NODE: ext:dzz18-dgamma
KIND: external
TITLE: LQG dimension exponent d_gamma exists, d_gamma>2 (Ding-Zeitouni-Zhang)
STATEMENT_SOURCE: external:DZZ18#dgamma
PROOF_SOURCE: -
CONTRACT_ID: A.ext_dzz18_dgamma
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: gamma in (0,2)
SOURCE_QUANTIFIERS: gamma
SOURCE_CONCLUSION: the LQG dimension exponent d_gamma is well defined and d_gamma>2
CONSTANT_SCOPE: d_gamma depends only on gamma
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Leaf. Cited at paper.txt L242 together with DG18 and GHS17. Base library: dGamma gamma (2/chiDZZ) is a definition; the inequality 2<dGamma follows from base GMXiQBound (S1 D9), a consistency check only. First cited in slice A.

NODE: ext:dg18-dgamma
KIND: external
TITLE: LQG dimension exponent d_gamma (Ding-Gwynne, convergence of ball-growth exponent)
STATEMENT_SOURCE: external:DG18#dgamma
PROOF_SOURCE: -
CONTRACT_ID: A.ext_dg18_dgamma
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: gamma in (0,2)
SOURCE_QUANTIFIERS: gamma
SOURCE_CONCLUSION: d_gamma>2 is the LQG dimension exponent (ball volume growth exponent of random planar map LQG models)
CONSTANT_SCOPE: d_gamma depends only on gamma
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Leaf. paper.txt L242 cites [DG18, DZZ18, GHS17]; DG18 and DZZ18 are two canonical IDs for the same fact per EXTRACTION_SPEC; the orchestrator may merge them. First cited in slice A.

NODE: eq:1.5
KIND: definition
TITLE: Parameters Q_gamma, xi_gamma and the exponent d_gamma
STATEMENT_SOURCE: source/paper.txt#eq-1.5@L239-L246
PROOF_SOURCE: -
CONTRACT_ID: A.eq_1_5
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: gamma in (0,2); d_gamma>2 the LQG dimension exponent
SOURCE_QUANTIFIERS: gamma, then Q, xi
SOURCE_CONCLUSION: Q=2/gamma+gamma/2 and xi=gamma/d_gamma
CONSTANT_SCOPE: Q and xi depend only on gamma (through d_gamma)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:dzz18-dgamma, ext:dg18-dgamma
ROUTES: -
ROUTE_FOR: -
EDGE: ext:dzz18-dgamma | source/paper.txt#eq-1.5@L242-L242 | d_gamma>2 as the LQG dimension exponent is imported from [DG18, DZZ18, GHS17]
EDGE: ext:dg18-dgamma | source/paper.txt#eq-1.5@L242-L242 | same exponent, [DG18] reference for the existence of d_gamma
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Corresponds to base Q, xiGamma, dGamma (S1 D9); no proof content.

NODE: asm:setting
KIND: assumption
TITLE: Standing setting: gamma-LQG metric D and field h (whole plane GFF plus a continuous function)
STATEMENT_SOURCE: source/paper.txt#def1.2@L248-L281
PROOF_SOURCE: -
CONTRACT_ID: A.asm_setting
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: gamma in (0,2); D a gamma-LQG metric (Definition 1.2 with U=C, R1/R6: base IsStrongLQGMetric); h a whole-plane GFF plus a continuous function (h-f has the GFF law for a coupled continuous f); Q,xi,d_gamma as in (1.5)
SOURCE_QUANTIFIERS: gamma, D, h fixed; then almost-sure statements over the law of h
SOURCE_CONCLUSION: assumed setting; no conclusion
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: ASSUMED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Covers Definition 1.2 and axioms I-IV including (1.6) Weyl scaling and (1.7) conformal coordinate change. Deviations recorded by S1 Q1: base predicate has only translations/positive dilations in Axiom IV and measurability form of locality (R6). Writer: the assumption is a leaf; def:1.1 and eq:1.5 are listed in their consumers.

NODE: par:gamma-facts
KIND: step
TITLE: Parameter facts: Q>2, 0<xi<1, xi*Q<2, xi*(Q-2)>0, Q^2-4>=0
STATEMENT_SOURCE: source/paper.txt#eq-1.5@L239-L246
PROOF_SOURCE: source/paper.txt#eq-1.5@L239-L246
CONTRACT_ID: A.par_gamma_facts
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: gamma in (0,2); d_gamma>2
SOURCE_QUANTIFIERS: gamma in (0,2)
SOURCE_CONCLUSION: Q>2; 0<xi<1; xi*Q<2; xi*(Q-2)>0; Q-alpha>0 for alpha<=2; Q^2-2x>=0 for x in [0,2]; the radicands 4-2*Q*xi*s+xi^2*s^2 are positive for s<2/(xi*Q)
CONSTANT_SCOPE: depends only on gamma
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:1.5
ROUTES: -
ROUTE_FOR: -
EDGE: eq:1.5 | source/paper.txt#eq-1.5@L239-L246 | uses Q=2/gamma+gamma/2 (>2 because gamma<2) and xi=gamma/d_gamma with d_gamma>2
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-G14 (the paper uses these inequalities tacitly: Q-alpha>0 in (1.12), real square roots in (1.13)-(1.15), well-definedness of xi*(Q-2)^-1 in (1.16)). Derivations in review/source-audit/S1.md section 3.

NODE: ext:standard-hausdorff-measure
KIND: external
TITLE: Hausdorff measure and dimension basics (monotonicity, countable stability, dimension via measure)
STATEMENT_SOURCE: external:standard#hausdorff-measure
PROOF_SOURCE: -
CONTRACT_ID: A.ext_standard_hausdorff_measure
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (X,d) metric space
SOURCE_QUANTIFIERS: X, Delta
SOURCE_CONCLUSION: H^Delta is an outer measure; dimension is monotone and countably stable; dim_H X = inf{Delta : H^Delta(X)=0}; dim_H C = 2
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Leaf (Mathlib hausdorffMeasure, dimH, Real.dimH_univ_eq_finrank). Owned by slice A per AUTO-2; slice B refers to this ID.

NODE: ext:standard-holder-dim
KIND: external
TITLE: Hoelder/Lipschitz maps and Hausdorff dimension
STATEMENT_SOURCE: external:standard#holder-dim
PROOF_SOURCE: -
CONTRACT_ID: A.ext_standard_holder_dim
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: f:(X,d)->(Y,d') locally Hoelder with exponent a in (0,1] on a set A
SOURCE_QUANTIFIERS: f, A, a
SOURCE_CONCLUSION: dim_H f(A) <= dim_H A / a (local version via countable stability)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Leaf (Mathlib dimH_image_le_of_locally_holder_on and Lipschitz variants). First cited in slice A (Remark 1.9, Cor 1.10).

NODE: ext:base-gff-existence
KIND: external
TITLE: Existence of a whole-plane GFF on a probability space (base library)
STATEMENT_SOURCE: external:base#gff-existence
PROOF_SOURCE: -
CONTRACT_ID: A.ext_base_gff_existence
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: there is a probability space (Omega,P) and h:Omega->DistC with IsWholePlaneGFF (hence IsGFFPlusCont with f=0)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Leaf, canonical ID from EXTRACTION_SPEC section 5. Used by aux:nonvacuity only.

NODE: ext:base-circleavg-version
KIND: external
TITLE: Jointly continuous circle-average version of a whole-plane GFF (base library, Kolmogorov-Centsov)
STATEMENT_SOURCE: external:base#circleavg-version
PROOF_SOURCE: -
CONTRACT_ID: A.ext_base_circleavg_version
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g a whole-plane GFF
SOURCE_QUANTIFIERS: g
SOURCE_CONCLUSION: there is H_g:(0,inf) x C x Omega->R, continuous in (eps,z) for every omega, equal a.s. to the circle average of g at each fixed (eps,z)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Leaf, canonical ID from EXTRACTION_SPEC section 5 (base exists_continuous_version_circleAvg / exists_isCircleAvgVersion). Source: DS11 Section 3.1 for basic properties.

NODE: ext:gm19c-thm1.2
KIND: external
TITLE: Gwynne-Miller: existence and uniqueness of the gamma-LQG metric (whole plane)
STATEMENT_SOURCE: external:GM19c#thm1.2
PROOF_SOURCE: -
CONTRACT_ID: A.ext_gm19c_thm1_2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: gamma in (0,2)
SOURCE_QUANTIFIERS: gamma
SOURCE_CONCLUSION: there exists h->D_h from D'(C) to continuous metrics on C satisfying Definition 1.2 with U=C, and it is unique up to a deterministic global multiplicative constant
CONSTANT_SCOPE: the constant is chosen before the field
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Leaf (paper.txt L286-L289; base theorem12_proved). R6: the base predicate IsStrongLQGMetric is weaker than literal Definition 1.2 (S1 Q1).

NODE: eq:1.8
KIND: definition
TITLE: Hausdorff content (1.8) and Hausdorff dimension of a metric space
STATEMENT_SOURCE: source/paper.txt#eq-1.8@L303-L309
PROOF_SOURCE: -
CONTRACT_ID: A.eq_1_8
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (X,D) a metric space; Delta>0
SOURCE_QUANTIFIERS: X, D, Delta
SOURCE_CONCLUSION: C^Delta(X,D)=inf{sum_{j>=1} r_j^Delta : X covered by D-balls of radii r_j}; dim(X,D)=inf{Delta>0 : C^Delta(X,D)=0}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Typo T2 (S1): radii indexed j>=0 while the sum runs over j>=1. Convention (S1 Q3): open balls, positive radii, centres in X; all four open/closed, centre-in-X/in-ambient readings give the same dimension (inside aux:ballcontent).

NODE: aux:ballcontent
KIND: step
TITLE: Ball-content dimension of (1.8) equals Mathlib/Hausdorff-measure dimension dimH
STATEMENT_SOURCE: source/paper.txt#eq-1.8@L303-L309
PROOF_SOURCE: source/paper.txt#eq-1.8@L303-L309
CONTRACT_ID: A.aux_ballcontent
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (X,D) a nonempty metric space (AUTO-19)
SOURCE_QUANTIFIERS: X, D
SOURCE_CONCLUSION: inf{Delta>0 : C^Delta(X,D)=0} = dimH X (Hausdorff-measure dimension of the set in the ambient metric), including the values 0 and infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:standard-hausdorff-measure
ROUTES: -
ROUTE_FOR: -
EDGE: ext:standard-hausdorff-measure | source/paper.txt#eq-1.8@L303-L309 | comparison of ball covers with covers by arbitrary sets: diam(B_r)<=2r and a set E_j is inside the ball B(x_j,diam E_j+eta_j); dimension = threshold of H^Delta
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: In-project lemma, AUTO-2 / AUTO-19 (bridge ballDim_eq_dimH carries Nonempty X). Not proved in the paper; proof sketch S1 section 2 (about 120 lines). Per EXTRACTION_SPEC it has no deps beyond ext:standard-hausdorff-measure, hence it does not cite eq:1.8 as an edge.

NODE: def:dimQ
KIND: definition
TITLE: Quantum dimension dim^gamma_H X of a set X as Hausdorff dimension of (X,D_h)
STATEMENT_SOURCE: source/paper.txt#dim-defs@L303-L314
PROOF_SOURCE: -
CONTRACT_ID: paper.DimQ
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: D_h the gamma-LQG metric; X a subset of C; (X,D_h) with the restricted metric; dimension is (1.8)
SOURCE_QUANTIFIERS: D, X
SOURCE_CONCLUSION: dim^gamma_H X := Hausdorff dimension of the metric space (X,D_h) (Lean: dimH of the image of X in the ContMetric space)
CONSTANT_SCOPE: depends on gamma only through D_h
FROZEN_FILE: LQGMetricKPZ/Frozen/Defs/DimQ.lean
FROZEN_DECL: LQGMetricKPZ.dimQ
FROZEN_ANCHOR_ID: def.DimQ.v1
FROZEN_ABI_SHA256: 7a755d14e029545b1b8b9d2cc7bdf0bb57e845ea0bc23267e30f634890e80d61
DEPS: eq:1.8, aux:ballcontent
ROUTES: -
ROUTE_FOR: -
EDGE: eq:1.8 | source/paper.txt#dim-defs@L303-L309 | the Hausdorff dimension of (X,D_h) is defined from the content (1.8)
EDGE: aux:ballcontent | source/paper.txt#dim-defs@L303-L309 | carrier change: the paper's ball-content dimension is represented by Mathlib dimH (AUTO-2)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen definition anchor def.DimQ.v1 (dimQ D X = dimH (D.pt '' X)). Euclidean dimension dim^0_H X is Mathlib dimH X (also via aux:ballcontent).

NODE: def:thickPts
KIND: definition
TITLE: alpha-thick points of the field via a circle-average version
STATEMENT_SOURCE: source/paper.txt#eq-1.10@L336-L344
PROOF_SOURCE: -
CONTRACT_ID: paper.ThickPts
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: alpha real; H(eps,z) a version of the circle average process h_eps(z); for z in C and eps>0
SOURCE_QUANTIFIERS: H, alpha
SOURCE_CONCLUSION: T_h^alpha = {z : lim_{eps->0} h_eps(z)/log(1/eps) = alpha} (Lean: Tendsto (H eps z / log eps^-1) along eps->0+ to alpha)
CONSTANT_SCOPE: depends on the chosen version H (AUTO-3)
FROZEN_FILE: LQGMetricKPZ/Frozen/Defs/ThickPts.lean
FROZEN_DECL: LQGMetricKPZ.thickPts
FROZEN_ANCHOR_ID: def.ThickPts.v1
FROZEN_ABI_SHA256: 201cc1924232dc7371d4e0661715e3f2bfd0aa7bdacd1d2851cac74c1f6c7650
DEPS: asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#eq-1.10@L336-L338 | h is the whole-plane GFF plus continuous function whose circle averages h_eps(z) are used
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen definition anchor def.ThickPts.v1. AUTO-3: thick points are defined from a version H; the paper treats h_eps(z) as the continuous circle-average process (DS11 Section 3.1).

NODE: aux:circleAvgVersion#add-continuous
KIND: step
TITLE: Circle-average version for GFF plus continuous function: add the circle average of f to the GFF version
STATEMENT_SOURCE: source/paper.txt#eq-1.10@L336-L338
PROOF_SOURCE: source/paper.txt#eq-1.10@L336-L338
CONTRACT_ID: A.aux_circleAvgVersion_add_continuous
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: h=g+f with g a whole-plane GFF and f a continuous function coupled with it
SOURCE_QUANTIFIERS: Omega, h, f, g=h-f
SOURCE_CONCLUSION: H(eps,z,omega)=H_g(eps,z,omega)+avg_{theta}f(z+eps e^{i theta},omega) is jointly continuous in (eps,z) for every omega and equals the circle average of h a.s. at each fixed (eps,z)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, ext:base-circleavg-version
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#eq-1.10@L312-L314 | GFF plus a continuous function decomposition h=g+f (Definition 1.2)
EDGE: ext:base-circleavg-version | source/paper.txt#eq-1.10@L336-L338 | continuous version H_g for the GFF part g
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Not a source result (AUTO-3). The circle average of continuous f is jointly continuous by uniform continuity on compacts; linearity of the circle average transfers the a.s. identity. A step on measurability of H_g as a function of omega (transfer from the law to Omega through g) is included here.

NODE: aux:circleAvgVersion
KIND: theorem
TITLE: Existence of a circle-average version for a whole-plane GFF plus a continuous function
STATEMENT_SOURCE: source/paper.txt#eq-1.10@L336-L338
PROOF_SOURCE: source/paper.txt#eq-1.10@L336-L338
CONTRACT_ID: paper.exists_circleAvgVersion
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (Omega,P) a probability space; h:Omega->D'(C) a whole-plane GFF plus a continuous function (IsGFFPlusCont)
SOURCE_QUANTIFIERS: Omega, P, h; there exists H
SOURCE_CONCLUSION: there exists H:(0,inf) x C x Omega->R with DFGPS.IsCircleAvgVersion h P H
CONSTANT_SCOPE: none
FROZEN_FILE: LQGMetricKPZ/Frozen/Anchors/exists_circleAvgVersion.lean
FROZEN_DECL: LQGMetricKPZ.exists_circleAvgVersion
FROZEN_ANCHOR_ID: thm.exists_circleAvgVersion.v1
FROZEN_ABI_SHA256: 063fda38c79c114b1792b21c19c826f36c68416ad095856b4d958f84a3794d74
DEPS: asm:setting, ext:base-circleavg-version, aux:circleAvgVersion#add-continuous
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#eq-1.10@L312-L314 | h is a GFF plus a continuous function
EDGE: ext:base-circleavg-version | source/paper.txt#eq-1.10@L336-L338 | GFF case
EDGE: aux:circleAvgVersion#add-continuous | source/paper.txt#eq-1.10@L336-L338 | extend from the GFF part to g+f
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Non-source root (AUTO-3, EXTRACTION_SPEC section 1): well-posedness of thick-point sets.

NODE: aux:version-unique
KIND: step
TITLE: Two circle-average versions agree a.s. everywhere (modification uniqueness)
STATEMENT_SOURCE: source/paper.txt#eq-1.10@L336-L338
PROOF_SOURCE: source/paper.txt#eq-1.10@L336-L338
CONTRACT_ID: A.aux_version_unique
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: H,H' two versions: for every omega continuous in (eps,z); for each fixed (eps,z) equal a.s. to circleAvg h (h GFF plus continuous function)
SOURCE_QUANTIFIERS: H, H'
SOURCE_CONCLUSION: a.s. H(eps,z,omega)=H'(eps,z,omega) for all (eps,z) in (0,inf) x C simultaneously; hence thickPts(H(.,omega)) = thickPts(H'(.,omega)) for every alpha a.s.
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#eq-1.10@L336-L338 | definition of version of h_eps(z)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-3 step (about 20 lines): countable dense set of (eps,z), a.s. agreement on it, continuity for every omega. Consumed by the Thm 1.5 anchors: the proof of Section 2 uses one canonical continuous version while the anchor quantifies over every version.

NODE: aux:nonvacuity
KIND: theorem
TITLE: Non-vacuity: hypotheses of the anchors are jointly satisfiable for every gamma in (0,2)
STATEMENT_SOURCE: source/paper.txt#thm1.3@L284-L285
PROOF_SOURCE: source/paper.txt#thm1.3@L284-L285
CONTRACT_ID: paper.hypotheses_satisfiable
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: gamma in (0,2)
SOURCE_QUANTIFIERS: gamma; there exist D, Omega, P, h, H
SOURCE_CONCLUSION: exists D with IsStrongLQGMetric gamma D, and a probability space with h a GFF plus continuous function and a circle-average version H
CONSTANT_SCOPE: none
FROZEN_FILE: LQGMetricKPZ/Frozen/Anchors/hypotheses_satisfiable.lean
FROZEN_DECL: LQGMetricKPZ.hypotheses_satisfiable
FROZEN_ANCHOR_ID: thm.hypotheses_satisfiable.v1
FROZEN_ABI_SHA256: a9323b2f814c48f1514d67f3a905f778bb619c4cc71a9ae050520d80f65d0973
DEPS: thm:1.3, ext:base-gff-existence, aux:circleAvgVersion
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.3 | source/paper.txt#thm1.3@L284-L285 | existence of D (the existence half of Theorem 1.3)
EDGE: ext:base-gff-existence | source/paper.txt#thm1.3@L284-L285 | the field h (take f=0)
EDGE: aux:circleAvgVersion | source/paper.txt#eq-1.10@L336-L338 | version H for that h
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Non-source root, EXTRACTION_SPEC section 1. Not stated in the paper; locators point to where the anchor hypotheses are introduced.

NODE: thm:1.3#reexport
KIND: step
TITLE: Bridge from the cited GM19c statement to the frozen Thm 1.3 (R6 deviations)
STATEMENT_SOURCE: source/paper.txt#thm1.3@L286-L294
PROOF_SOURCE: source/paper.txt#thm1.3@L286-L294
CONTRACT_ID: A.thm_1_3_reexport
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: gamma in (0,2); GM19c Theorem 1.2 for U=C
SOURCE_QUANTIFIERS: gamma
SOURCE_CONCLUSION: existence of a strong gamma-LQG metric D and uniqueness up to a deterministic constant C>0 (chosen before the field), a.s. D_h=C D'_h for all u,v, for every GFF-plus-continuous h
CONSTANT_SCOPE: C chosen before (Omega,P,h)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:gm19c-thm1.2
ROUTES: -
ROUTE_FOR: -
EDGE: ext:gm19c-thm1.2 | source/paper.txt#thm1.3@L286-L289 | the cited existence/uniqueness result
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: R6 (AUTO): predicate IsStrongLQGMetric is weaker than the literal Axioms II and IV (no rotations; locality as measurability); the LFPP-convergence clause of the base theorem is dropped. S1 Q1.

NODE: thm:1.3
KIND: theorem
TITLE: Theorem 1.3: existence and uniqueness of the gamma-LQG metric (whole plane, re-export)
STATEMENT_SOURCE: source/paper.txt#thm1.3@L284-L285
PROOF_SOURCE: source/paper.txt#thm1.3@L286-L294
CONTRACT_ID: paper.thm_1_3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: gamma in (0,2)
SOURCE_QUANTIFIERS: for every gamma in (0,2): exists D; and for all D,D' strong gamma-LQG metrics exists C>0 such that for all probability spaces and GFF-plus-continuous h, a.s. for all u,v: D_h(u,v)=C*D'_h(u,v)
SOURCE_CONCLUSION: exists D strong gamma-LQG metric; and unique up to a deterministic global multiplicative constant (equality a.s. for all u,v in C)
CONSTANT_SCOPE: C depends on D,D' and gamma, not on (Omega,P,h)
FROZEN_FILE: LQGMetricKPZ/Frozen/Anchors/thm_1_3.lean
FROZEN_DECL: LQGMetricKPZ.thm_1_3
FROZEN_ANCHOR_ID: thm.thm_1_3.v1
FROZEN_ABI_SHA256: fd103825f4022920e2d2dfc6d881f3bdd7720d33fa7bc417087c282dc40550e5
DEPS: ext:gm19c-thm1.2, thm:1.3#reexport
ROUTES: -
ROUTE_FOR: -
EDGE: ext:gm19c-thm1.2 | source/paper.txt#thm1.3@L286-L289 | existence and uniqueness is the cited theorem
EDGE: thm:1.3#reexport | source/paper.txt#thm1.3@L286-L294 | bridge to the base predicate (R6)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: R1: U=C only. R6: re-export of the base. The statement is a pure existence/uniqueness claim and does not consume asm:setting.

NODE: aux:dimQ-finite
KIND: step
TITLE: A.s. the quantum dimension of every subset of C is finite
STATEMENT_SOURCE: source/paper.txt#rem1.9@L471-L480
PROOF_SOURCE: source/paper.txt#rem1.9@L471-L480
CONTRACT_ID: A.aux_dimQ_finite
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: asm:setting; X subset of C
SOURCE_QUANTIFIERS: a.s., for every set A subset of C
SOURCE_CONCLUSION: dim^gamma_H A <= dim^gamma_H C <= 2/(xi*(Q-2)) < infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: rem:1.9, def:dimQ, ext:standard-hausdorff-measure, par:gamma-facts
ROUTES: -
ROUTE_FOR: -
EDGE: rem:1.9 | source/paper.txt#rem1.9@L471-L480 | apply the upper Hoelder dimension bound to the Borel set C
EDGE: def:dimQ | source/paper.txt#dim-defs@L303-L314 | monotonicity of dimension: A subset of C
EDGE: ext:standard-hausdorff-measure | source/paper.txt#dim-defs@L303-L314 | monotonicity of Hausdorff dimension and dim_H C = 2
EDGE: par:gamma-facts | source/paper.txt#rem1.9@L471-L480 | xi(Q-2)>0 so the bound is finite
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-G12. The paper writes (1.9) and (1.12) as equalities without stating that dim^gamma_H X is finite; the frozen anchors assert dimQ != top, which follows from (1.16). No cycle: rem:1.9 depends only on asm:setting and dfg19:thm1.7.holder.

NODE: thm:1.4#indep-reduce
KIND: step
TITLE: R2 reduction: random independent X handled by applying the deterministic case for every omega-prime
STATEMENT_SOURCE: source/paper.txt#thm1.4@L317-L326
PROOF_SOURCE: source/paper.txt#thm1.4@L317-L326
CONTRACT_ID: A.thm_1_4_indep_reduce
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (Omega x Omega',P x P') product space; h=h(omega), X=X(omega') Borel for every omega'
SOURCE_QUANTIFIERS: omega' then omega
SOURCE_CONCLUSION: for every omega', for P-a.e. omega the deterministic statement holds with X replaced by X(omega'), hence for P'-a.e. omega' (indeed every omega') P-a.s.
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.4.det
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.4.det | source/paper.txt#thm1.4@L317-L326 | deterministic statement applied to the deterministic Borel set X(omega')
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: R2: AUTO companion, no measurability of omega' -> dimensions is needed because the det statement holds for every omega'.

NODE: thm:1.4.det
KIND: theorem
TITLE: Theorem 1.4 (KPZ formula for the quantum dimension), deterministic Borel set
STATEMENT_SOURCE: source/paper.txt#thm1.4@L322-L326
PROOF_SOURCE: source/paper.txt#sec3@L1004-L1093
CONTRACT_ID: paper.thm_1_4_det
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X subset of C a deterministic Borel set; asm:setting
SOURCE_QUANTIFIERS: P-a.s.
SOURCE_CONCLUSION: dim^0_H X = xi*Q*dim^gamma_H X - (xi^2/2)*(dim^gamma_H X)^2, and dim^gamma_H X is finite
CONSTANT_SCOPE: dim^gamma_H X>=0 random, dim^0_H X deterministic
FROZEN_FILE: LQGMetricKPZ/Frozen/Anchors/thm_1_4_det.lean
FROZEN_DECL: LQGMetricKPZ.thm_1_4_det
FROZEN_ANCHOR_ID: thm.thm_1_4_det.v1
FROZEN_ABI_SHA256: 895476cd893068c6d23e1be3ef5af60a60038ebf9cb0d7b81e6f4382a6e7a95f
DEPS: asm:setting, def:dimQ, aux:ballcontent, par:gamma-facts, thm:1.4#proof, aux:dimQ-finite
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#thm1.4@L312-L326 | the field h and metric D_h
EDGE: def:dimQ | source/paper.txt#thm1.4@L312-L316 | quantum dimension is the Hausdorff dimension of (X,D_h)
EDGE: aux:ballcontent | source/paper.txt#thm1.4@L312-L316 | dim^0_H X is the paper's Euclidean ball-content dimension, represented by dimH (AUTO-2)
EDGE: par:gamma-facts | source/paper.txt#thm1.4@L322-L326 | xi,Q constants of (1.9)
EDGE: thm:1.4#proof | source/paper.txt#sec3@L1004-L1093 | proof of Section 3 (upper bound for dim^0 from Theorem 1.5, lower bound for dim^0)
EDGE: aux:dimQ-finite | source/paper.txt#thm1.4@L322-L326 | finiteness of dim^gamma_H X needed for the formula to be meaningful
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor thm.thm_1_4_det.v1. Hypothesis X Borel and conclusion a.s. (S1 section 4). Root of the Section 3 assembly owned by slice C.

NODE: thm:1.4.indep
KIND: theorem
TITLE: Theorem 1.4, random Borel set independent from h (R2 product form)
STATEMENT_SOURCE: source/paper.txt#thm1.4@L322-L326
PROOF_SOURCE: source/paper.txt#thm1.4@L322-L326
CONTRACT_ID: paper.thm_1_4_indep
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (Omega',P') probability space; X(omega') Borel for every omega'; h on (Omega,P) independent of X by the product structure; asm:setting
SOURCE_QUANTIFIERS: P'-a.e. omega', then P-a.s. omega
SOURCE_CONCLUSION: dim^0_H X(omega') = xi*Q*dim^gamma_H X(omega') - (xi^2/2)*(dim^gamma_H X(omega'))^2, with dim^gamma_H X(omega') finite
CONSTANT_SCOPE: none
FROZEN_FILE: LQGMetricKPZ/Frozen/Anchors/thm_1_4_indep.lean
FROZEN_DECL: LQGMetricKPZ.thm_1_4_indep
FROZEN_ANCHOR_ID: thm.thm_1_4_indep.v1
FROZEN_ABI_SHA256: 94cb11a7a364b52897c7bf0c586635b24e7b3feaa4858c87582def731ce65a3b
DEPS: asm:setting, thm:1.4#indep-reduce
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#thm1.4@L312-L326 | setting
EDGE: thm:1.4#indep-reduce | source/paper.txt#thm1.4@L317-L326 | reduce to the deterministic case for each omega'
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor thm.thm_1_4_indep.v1 (R2).

NODE: thm:1.5#indep-reduce
KIND: step
TITLE: R2 reduction for Theorem 1.5: deterministic case for every omega-prime
STATEMENT_SOURCE: source/paper.txt#thm1.5@L355-L362
PROOF_SOURCE: source/paper.txt#thm1.5@L355-L362
CONTRACT_ID: A.thm_1_5_indep_reduce
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: product space; alpha in [-2,2]; X(omega') Borel
SOURCE_QUANTIFIERS: alpha, then omega' then omega
SOURCE_CONCLUSION: for each omega', P-a.s. the deterministic Theorem 1.5 holds with X(omega')
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.5.det
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.5.det | source/paper.txt#thm1.5@L355-L362 | deterministic statement applied to X(omega') for every omega'
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: R2 AUTO companion; the version H is fixed on (Omega,P) and does not depend on omega'.

NODE: thm:1.5.det
KIND: theorem
TITLE: Theorem 1.5 (quantum dimension of X intersect alpha-thick points), deterministic Borel set
STATEMENT_SOURCE: source/paper.txt#thm1.5@L355-L362
PROOF_SOURCE: source/paper.txt#sec2@L570-L1003
CONTRACT_ID: paper.thm_1_5_det
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X subset of C deterministic Borel; alpha in [-2,2]; H a version of the circle average process; asm:setting
SOURCE_QUANTIFIERS: alpha first, then P-a.s.
SOURCE_CONCLUSION: dim^gamma_H(X cap T_h^alpha) = (1/(xi*(Q-alpha)))*max(dim^0_H X - alpha^2/2, 0), and it is finite
CONSTANT_SCOPE: none
FROZEN_FILE: LQGMetricKPZ/Frozen/Anchors/thm_1_5_det.lean
FROZEN_DECL: LQGMetricKPZ.thm_1_5_det
FROZEN_ANCHOR_ID: thm.thm_1_5_det.v1
FROZEN_ABI_SHA256: d34610936bc27cc4690392d064bc5b3ec86357cbf987bf33fc7397bcc0eb794d
DEPS: asm:setting, def:thickPts, def:dimQ, aux:ballcontent, par:gamma-facts, aux:version-unique, aux:dimQ-finite, thm:1.5#proof
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#thm1.5@L346-L362 | setting and notation (1.10)
EDGE: def:thickPts | source/paper.txt#thm1.5@L336-L344 | T_h^alpha via a version H
EDGE: def:dimQ | source/paper.txt#thm1.5@L312-L316 | quantum dimension
EDGE: aux:ballcontent | source/paper.txt#thm1.5@L312-L316 | Euclidean dimension via dimH (AUTO-2)
EDGE: par:gamma-facts | source/paper.txt#thm1.5@L355-L362 | Q-alpha>=Q-2>0 so the prefactor is defined
EDGE: aux:version-unique | source/paper.txt#thm1.5@L336-L338 | anchor holds for every version H while the proof of Section 2 uses one continuous version
EDGE: aux:dimQ-finite | source/paper.txt#thm1.5@L355-L362 | finiteness conjunct of the anchor
EDGE: thm:1.5#proof | source/paper.txt#sec2@L570-L1003 | upper bound (Section 2.2) and lower bound (Section 2.3)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor thm.thm_1_5_det.v1. Quantifier scope: for each fixed alpha, a.s. (not a.s. for all alpha).

NODE: thm:1.5.indep
KIND: theorem
TITLE: Theorem 1.5, random Borel set independent from h (R2 product form)
STATEMENT_SOURCE: source/paper.txt#thm1.5@L355-L362
PROOF_SOURCE: source/paper.txt#thm1.5@L355-L362
CONTRACT_ID: paper.thm_1_5_indep
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: product space; X(omega') Borel; alpha in [-2,2]; H version; asm:setting
SOURCE_QUANTIFIERS: alpha, P'-a.e. omega', P-a.s. omega
SOURCE_CONCLUSION: the conclusion of (1.12) with X replaced by X(omega')
CONSTANT_SCOPE: none
FROZEN_FILE: LQGMetricKPZ/Frozen/Anchors/thm_1_5_indep.lean
FROZEN_DECL: LQGMetricKPZ.thm_1_5_indep
FROZEN_ANCHOR_ID: thm.thm_1_5_indep.v1
FROZEN_ABI_SHA256: e9f5192bd439b31ffecd64bf469f3ba11cd61af07effa6c6403836c3326decbc
DEPS: asm:setting, thm:1.5#indep-reduce
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#thm1.5@L346-L362 | setting
EDGE: thm:1.5#indep-reduce | source/paper.txt#thm1.5@L346-L362 | reduce to the deterministic case for each omega'
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor thm.thm_1_5_indep.v1 (R2).

NODE: cor:1.6#alpha-star
KIND: step
TITLE: Choice alpha*=Q-sqrt(Q^2-2 dim^0 X) lies in [0,gamma], is in [-2,2], and makes the max in (1.12) inactive
STATEMENT_SOURCE: source/paper.txt#cor1.6@L365-L370
PROOF_SOURCE: source/paper.txt#cor1.6@L365-L370
CONTRACT_ID: A.cor_1_6_alpha_star
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: x=dim^0_H X in [0,2]
SOURCE_QUANTIFIERS: x
SOURCE_CONCLUSION: alpha*=Q-sqrt(Q^2-2x) is well defined, 0<=alpha*<=gamma<=2; x-alpha*^2/2=alpha*(Q-alpha*)>=0, so (1.12) gives dim^gamma_H(X cap T^{alpha*})=alpha*/xi; alpha*/xi solves xi*Q*s-(xi^2/2)*s^2=x
CONSTANT_SCOPE: alpha* depends on dim^0_H X only (deterministic for deterministic X; a function of omega' in the R2 case)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: par:gamma-facts, ext:standard-hausdorff-measure
ROUTES: -
ROUTE_FOR: -
EDGE: par:gamma-facts | source/paper.txt#cor1.6@L367-L370 | Q^2-2x>=Q^2-4>=0 and Q-alpha*>0
EDGE: ext:standard-hausdorff-measure | source/paper.txt#cor1.6@L367-L370 | dim^0_H X<=dim_H C=2
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Closed-form check in S1 section 3 (Cor 1.6). The paper says 'immediate corollary'; this algebra is not displayed.

NODE: cor:1.6#select-root
KIND: step
TITLE: Select the smaller root: the KPZ equation (1.9) has two roots in s and a.s. dim^gamma_H X<=d_gamma excludes the larger
STATEMENT_SOURCE: source/paper.txt#cor1.6@L365-L370
PROOF_SOURCE: source/paper.txt#cor1.6@L365-L370
CONTRACT_ID: A.cor_1_6_select_root
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Thm 1.4 equation xi*Q*s-(xi^2/2)*s^2=x with s=dim^gamma_H X finite; a.s. s<=d_gamma=gamma/xi<Q/xi
SOURCE_QUANTIFIERS: a.s., X Borel
SOURCE_CONCLUSION: s=alpha*/xi (the smaller root (Q-sqrt(Q^2-2x))/xi), not the larger root (Q+sqrt(Q^2-2x))/xi>=Q/xi
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.4#lower-dgamma-bound, par:gamma-facts, cor:1.6#alpha-star
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.4#lower-dgamma-bound | source/paper.txt#cor1.6@L365-L370 | a.s. dim^gamma_H X<=d_gamma for the Borel set X (the a-priori bound established in the proof of Thm 1.4)
EDGE: par:gamma-facts | source/paper.txt#cor1.6@L367-L370 | d_gamma=gamma/xi<Q/xi because gamma<2<Q
EDGE: cor:1.6#alpha-star | source/paper.txt#cor1.6@L367-L370 | the two roots are alpha*/xi and (2Q-alpha*)/xi
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-section-3 (paper calls Cor 1.6 immediate from Thms 1.4 and 1.5 but Theorem 1.4 as an equation determines s only up to two roots). The a.s. bound s<=d_gamma cannot come from Cor 1.7 (circular: Cor 1.7 uses Cor 1.6 with X=C); Writer: it comes from the a-priori bound thm:1.4#lower-dgamma-bound (slice C, AUTO-11), not from a root.

NODE: cor:1.6.det
KIND: theorem
TITLE: Corollary 1.6: dim^gamma X = dim^gamma(X cap T^alpha) for alpha=Q-sqrt(Q^2-2 dim^0 X), deterministic Borel set
STATEMENT_SOURCE: source/paper.txt#cor1.6@L367-L370
PROOF_SOURCE: source/paper.txt#cor1.6@L365-L370
CONTRACT_ID: paper.cor_1_6_det
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X subset of C deterministic Borel; H version; asm:setting
SOURCE_QUANTIFIERS: P-a.s.
SOURCE_CONCLUSION: dim^gamma_H X = dim^gamma_H(X cap T_h^alpha) with alpha=Q-sqrt(Q^2-2 dim^0_H X)
CONSTANT_SCOPE: none
FROZEN_FILE: LQGMetricKPZ/Frozen/Anchors/cor_1_6_det.lean
FROZEN_DECL: LQGMetricKPZ.cor_1_6_det
FROZEN_ANCHOR_ID: thm.cor_1_6_det.v1
FROZEN_ABI_SHA256: cfcd65f5ce5b4cc0ad5c1fc835cbfbaa98d4151ba7d0c96a9b8036835cd956f0
DEPS: asm:setting, def:thickPts, def:dimQ, aux:ballcontent, thm:1.4.det, thm:1.5.det, cor:1.6#alpha-star, cor:1.6#select-root
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#cor1.6@L365-L370 | setting
EDGE: def:thickPts | source/paper.txt#cor1.6@L367-L370 | T_h^alpha
EDGE: def:dimQ | source/paper.txt#cor1.6@L367-L370 | quantum dimension
EDGE: aux:ballcontent | source/paper.txt#cor1.6@L367-L370 | Euclidean dimension via dimH
EDGE: thm:1.4.det | source/paper.txt#cor1.6@L365-L366 | 'immediate corollary of Theorems 1.4 and 1.5': KPZ relation gives dim^gamma X
EDGE: thm:1.5.det | source/paper.txt#cor1.6@L365-L366 | (1.12) at alpha=alpha* gives dim^gamma(X cap T^alpha*)
EDGE: cor:1.6#alpha-star | source/paper.txt#cor1.6@L367-L370 | alpha* in [-2,2], max inactive, alpha*/xi solves KPZ
EDGE: cor:1.6#select-root | source/paper.txt#cor1.6@L365-L370 | identify dim^gamma X with the root alpha*/xi
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor thm.cor_1_6_det.v1. See SOURCE_GAP at cor:1.6#select-root.

NODE: cor:1.6#indep-reduce
KIND: step
TITLE: R2 reduction for Corollary 1.6
STATEMENT_SOURCE: source/paper.txt#cor1.6@L365-L370
PROOF_SOURCE: source/paper.txt#cor1.6@L365-L370
CONTRACT_ID: A.cor_1_6_indep_reduce
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: product space; X(omega') Borel; H version
SOURCE_QUANTIFIERS: omega' then omega
SOURCE_CONCLUSION: for each omega' the deterministic Cor 1.6 applies to X(omega') (alpha depends on omega' through dim^0_H X(omega'))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: cor:1.6.det
ROUTES: -
ROUTE_FOR: -
EDGE: cor:1.6.det | source/paper.txt#cor1.6@L365-L370 | deterministic statement applied to X(omega')
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: R2 AUTO companion.

NODE: cor:1.6.indep
KIND: theorem
TITLE: Corollary 1.6, random Borel set independent from h (R2 product form)
STATEMENT_SOURCE: source/paper.txt#cor1.6@L367-L370
PROOF_SOURCE: source/paper.txt#cor1.6@L367-L370
CONTRACT_ID: paper.cor_1_6_indep
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: product space; X(omega') Borel; H version; asm:setting
SOURCE_QUANTIFIERS: P'-a.e. omega', P-a.s. omega
SOURCE_CONCLUSION: dim^gamma_H X(omega') = dim^gamma_H(X(omega') cap T_h^alpha) with alpha=Q-sqrt(Q^2-2 dim^0_H X(omega'))
CONSTANT_SCOPE: none
FROZEN_FILE: LQGMetricKPZ/Frozen/Anchors/cor_1_6_indep.lean
FROZEN_DECL: LQGMetricKPZ.cor_1_6_indep
FROZEN_ANCHOR_ID: thm.cor_1_6_indep.v1
FROZEN_ABI_SHA256: ca40347f4cf822e35beb7415ba7852788638a2eca4b14f176adc2f3307cbfeb6
DEPS: asm:setting, cor:1.6#indep-reduce
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#cor1.6@L365-L370 | setting
EDGE: cor:1.6#indep-reduce | source/paper.txt#cor1.6@L365-L370 | reduction to deterministic case
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor thm.cor_1_6_indep.v1 (R2).

NODE: cor:1.7#apply-1.6
KIND: step
TITLE: Apply Cor 1.6 with X=C: dim^0 C=2, alpha*=gamma, so dim^gamma C = dim^gamma(C cap T^gamma)
STATEMENT_SOURCE: source/paper.txt#cor1.7@L372-L374
PROOF_SOURCE: source/paper.txt#cor1.7@L372-L374
CONTRACT_ID: A.cor_1_7_apply_1_6
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X=C Borel; dim^0_H C=2; gamma<2
SOURCE_QUANTIFIERS: a.s.
SOURCE_CONCLUSION: alpha*=Q-sqrt(Q^2-4)=Q-(2/gamma-gamma/2)=gamma, and dim^gamma_H C = dim^gamma_H T_h^gamma
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: cor:1.6.det, par:gamma-facts, ext:standard-hausdorff-measure
ROUTES: -
ROUTE_FOR: -
EDGE: cor:1.6.det | source/paper.txt#cor1.7@L372-L373 | Corollary 1.6 applied with X=U=C
EDGE: par:gamma-facts | source/paper.txt#cor1.7@L372-L374 | sqrt(Q^2-4)=2/gamma-gamma/2 uses gamma<=2
EDGE: ext:standard-hausdorff-measure | source/paper.txt#cor1.7@L372-L374 | dim_H C=2
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Paper's one-line argument (L372-L374) leaves this algebra undisplayed; checked in S1 section 3.

NODE: cor:1.7#value-d
KIND: step
TITLE: Evaluate (1.12) at X=C, alpha=gamma: dim^gamma T^gamma=(2-gamma^2/2)/(xi(Q-gamma))=gamma/xi=d_gamma
STATEMENT_SOURCE: source/paper.txt#cor1.7@L372-L375
PROOF_SOURCE: source/paper.txt#cor1.7@L372-L375
CONTRACT_ID: A.cor_1_7_value_d
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X=C; alpha=gamma in [-2,2]
SOURCE_QUANTIFIERS: a.s.
SOURCE_CONCLUSION: (2-gamma^2/2)/(xi*(Q-gamma))=gamma/xi=d_gamma; hence dim^gamma_H T^gamma = d_gamma
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.5.det, par:gamma-facts, cor:1.7#apply-1.6
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.5.det | source/paper.txt#cor1.7@L372-L375 | (1.12) with X=C and alpha=gamma
EDGE: par:gamma-facts | source/paper.txt#cor1.7@L372-L375 | Q-gamma=2*(4-gamma^2)/(2*gamma)>0 and (2-gamma^2/2)*2*gamma/(4-gamma^2)=gamma
EDGE: cor:1.7#apply-1.6 | source/paper.txt#cor1.7@L372-L375 | transfer the value from T^gamma to the whole plane
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S1 section 3 (Cor 1.7). NOTE: EXTRACTION_SPEC lists (1.11) with X=C as an input of Cor 1.7; the paper text L372-L375 uses only Cor 1.6 (and Thm 1.5 via the value gamma/xi); I did not add an edge to ghm15:thm4.1.lower (it is already below thm:1.5.det). Orchestrator to confirm.

NODE: cor:1.7
KIND: theorem
TITLE: Corollary 1.7: a.s. dim^gamma_H(C)=dim^gamma_H(T_h^gamma)=d_gamma
STATEMENT_SOURCE: source/paper.txt#cor1.7@L371-L375
PROOF_SOURCE: source/paper.txt#cor1.7@L372-L374
CONTRACT_ID: paper.cor_1_7
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: asm:setting; H a version of the circle-average process
SOURCE_QUANTIFIERS: P-a.s.
SOURCE_CONCLUSION: dim^gamma_H(C) = d_gamma and dim^gamma_H(T_h^gamma) = d_gamma
CONSTANT_SCOPE: none
FROZEN_FILE: LQGMetricKPZ/Frozen/Anchors/cor_1_7.lean
FROZEN_DECL: LQGMetricKPZ.cor_1_7
FROZEN_ANCHOR_ID: thm.cor_1_7.v1
FROZEN_ABI_SHA256: a692fb4d33ca14fd6eaf93baca3a7b5457f4f18bf71aef7f07ca87ea71f15db2
DEPS: asm:setting, def:thickPts, def:dimQ, cor:1.7#apply-1.6, cor:1.7#value-d
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#cor1.7@L371-L375 | setting
EDGE: def:thickPts | source/paper.txt#cor1.7@L375-L375 | T_h^gamma
EDGE: def:dimQ | source/paper.txt#cor1.7@L375-L375 | quantum dimension
EDGE: cor:1.7#apply-1.6 | source/paper.txt#cor1.7@L372-L374 | dim^gamma C equals dim^gamma T^gamma
EDGE: cor:1.7#value-d | source/paper.txt#cor1.7@L372-L375 | common value d_gamma
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor thm.cor_1_7.v1.

NODE: thm:1.8.quantum
KIND: theorem
TITLE: Theorem 1.8 (1.14): worst-case upper bound for the quantum dimension
STATEMENT_SOURCE: source/paper.txt#thm1.8@L405-L425
PROOF_SOURCE: source/paper.txt#sec4@L1148-L1260
CONTRACT_ID: paper.thm_1_8_quantum
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: asm:setting
SOURCE_QUANTIFIERS: P-a.s., for every Borel X subset of C
SOURCE_CONCLUSION: dim^gamma_H X <= dim^0_H X/(xi*(Q-sqrt(4-2*dim^0_H X))) if dim^0_H X<2-gamma^2/2, and <= d_gamma if dim^0_H X>=2-gamma^2/2
CONSTANT_SCOPE: the exceptional null set does not depend on X
FROZEN_FILE: LQGMetricKPZ/Frozen/Anchors/thm_1_8_quantum.lean
FROZEN_DECL: LQGMetricKPZ.thm_1_8_quantum
FROZEN_ANCHOR_ID: thm.thm_1_8_quantum.v1
FROZEN_ABI_SHA256: f202c9d0af2b63d6b3dd9c6361a4f9c7f68eb342e274eb44e748725074545ce4
DEPS: asm:setting, def:dimQ, aux:ballcontent, par:gamma-facts, thm:1.8.quantum#proof
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#thm1.8@L405-L425 | setting
EDGE: def:dimQ | source/paper.txt#thm1.8@L405-L425 | quantum dimension
EDGE: aux:ballcontent | source/paper.txt#thm1.8@L405-L425 | Euclidean dimension via dimH
EDGE: par:gamma-facts | source/paper.txt#thm1.8@L405-L425 | real square roots and positive denominators in (1.14)
EDGE: thm:1.8.quantum#proof | source/paper.txt#sec4@L1148-L1260 | proof of (1.14)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor thm.thm_1_8_quantum.v1. Thresholds as ENNReal comparisons (AUTO-5).

NODE: thm:1.8.euclid
KIND: theorem
TITLE: Theorem 1.8 (1.15): worst-case upper bound for the Euclidean dimension
STATEMENT_SOURCE: source/paper.txt#thm1.8@L426-L440
PROOF_SOURCE: source/paper.txt#sec4@L1326-L1457
CONTRACT_ID: paper.thm_1_8_euclid
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: asm:setting
SOURCE_QUANTIFIERS: P-a.s., for every Borel X subset of C
SOURCE_CONCLUSION: dim^0_H X <= xi*s*(Q-xi*s+sqrt(4-2*Q*xi*s+xi^2*s^2)) with s=dim^gamma_H X if s<2/(xi*Q), and dim^0_H X<=2 if s>=2/(xi*Q)
CONSTANT_SCOPE: the exceptional null set does not depend on X
FROZEN_FILE: LQGMetricKPZ/Frozen/Anchors/thm_1_8_euclid.lean
FROZEN_DECL: LQGMetricKPZ.thm_1_8_euclid
FROZEN_ANCHOR_ID: thm.thm_1_8_euclid.v1
FROZEN_ABI_SHA256: a6778e23206de8263e4c3fce7f972da6797866f2049555d4bfcd694042ca8ea0
DEPS: asm:setting, def:dimQ, aux:ballcontent, par:gamma-facts, thm:1.8.euclid#proof
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#thm1.8@L405-L440 | setting
EDGE: def:dimQ | source/paper.txt#thm1.8@L426-L440 | quantum dimension
EDGE: aux:ballcontent | source/paper.txt#thm1.8@L426-L440 | Euclidean dimension via dimH
EDGE: par:gamma-facts | source/paper.txt#thm1.8@L426-L440 | radicand positivity and thresholds in (1.15)
EDGE: thm:1.8.euclid#proof | source/paper.txt#sec4@L1326-L1457 | proof of (1.15)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor thm.thm_1_8_euclid.v1.

NODE: rem:1.9#exponents-countable
KIND: step
TITLE: Hoelder exponents: take rational exponents so that local Hoelder continuity holds simultaneously a.s.
STATEMENT_SOURCE: source/paper.txt#rem1.9@L471-L477
PROOF_SOURCE: source/paper.txt#rem1.9@L471-L477
CONTRACT_ID: A.rem_1_9_exponents_countable
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: DFG+19 Thm 1.7: for each exponent a<xi(Q-2) (resp. a<1/(xi(Q+2))) a.s. locally a-Hoelder
SOURCE_QUANTIFIERS: countably many exponents
SOURCE_CONCLUSION: a.s. the identity map (C,Euclid)->(C,D_h) is locally a-Hoelder for every rational a<xi(Q-2) and its inverse for every rational a<1/(xi(Q+2))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dfg19:thm1.7.holder, par:gamma-facts
ROUTES: -
ROUTE_FOR: -
EDGE: dfg19:thm1.7.holder | source/paper.txt#rem1.9@L471-L477 | the cited bi-Hoelder statement, existence halves
EDGE: par:gamma-facts | source/paper.txt#rem1.9@L471-L477 | xi(Q-2)>0 and the exponents are in (0,1]
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-Q5 (the paper passes from 'any exponent less than' to the dimension bounds (1.16) without stating the limit over exponents or the localisation from local to global Hoelder continuity; both are made explicit here via countable stability and rational exponents).

NODE: rem:1.9#upper
KIND: step
TITLE: Upper bound in (1.16): Hoelder image bound for the identity (C,Euclid)->(C,D_h), then exponent to xi(Q-2)
STATEMENT_SOURCE: source/paper.txt#rem1.9@L476-L480
PROOF_SOURCE: source/paper.txt#rem1.9@L476-L480
CONTRACT_ID: A.rem_1_9_upper
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: identity locally a-Hoelder for rational a<xi(Q-2); X Borel
SOURCE_QUANTIFIERS: X
SOURCE_CONCLUSION: dim^gamma_H X <= dim^0_H X / a for all a<xi(Q-2), hence <= dim^0_H X/(xi*(Q-2))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: rem:1.9#exponents-countable, ext:standard-holder-dim, def:dimQ
ROUTES: -
ROUTE_FOR: -
EDGE: rem:1.9#exponents-countable | source/paper.txt#rem1.9@L476-L477 | simultaneous local Hoelder exponents
EDGE: ext:standard-holder-dim | source/paper.txt#rem1.9@L476-L480 | dim f(X) <= dim X / a for locally a-Hoelder f
EDGE: def:dimQ | source/paper.txt#rem1.9@L476-L480 | carrier change: dimQ X is the dimension of the image of X in (C,D_h)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Limit a->xi(Q-2) along the rationals; ENNReal division conventions of the anchor (dimH X / ofReal(xi(Q-2))).

NODE: rem:1.9#lower
KIND: step
TITLE: Lower bound in (1.16): the inverse map is locally Hoelder with exponent <1/(xi(Q+2)); apply to image set
STATEMENT_SOURCE: source/paper.txt#rem1.9@L476-L480
PROOF_SOURCE: source/paper.txt#rem1.9@L476-L480
CONTRACT_ID: A.rem_1_9_lower
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: inverse of the identity (C,D_h)->(C,Euclid) locally a-Hoelder for rational a<1/(xi(Q+2)); X subset of C
SOURCE_QUANTIFIERS: X
SOURCE_CONCLUSION: dim^0_H X <= dim^gamma_H X / a for all a<1/(xi(Q+2)), hence dim^gamma_H X >= dim^0_H X/(xi*(Q+2))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: rem:1.9#exponents-countable, ext:standard-holder-dim, def:dimQ
ROUTES: -
ROUTE_FOR: -
EDGE: rem:1.9#exponents-countable | source/paper.txt#rem1.9@L476-L477 | simultaneous local Hoelder exponents for the inverse
EDGE: ext:standard-holder-dim | source/paper.txt#rem1.9@L476-L480 | Hoelder-image bound applied to the inverse map on D_h(X)
EDGE: def:dimQ | source/paper.txt#rem1.9@L476-L480 | carrier change between (C,D_h) and (C,Euclid)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The inverse is a map on (C,D_h); its image of D_h(X) is X.

NODE: rem:1.9
KIND: theorem
TITLE: Remark 1.9 (1.16): a.s. dim^0 X/(xi(Q+2)) <= dim^gamma X <= dim^0 X/(xi(Q-2)) for every Borel X
STATEMENT_SOURCE: source/paper.txt#rem1.9@L471-L480
PROOF_SOURCE: source/paper.txt#rem1.9@L471-L480
CONTRACT_ID: paper.remark_1_9
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: asm:setting
SOURCE_QUANTIFIERS: P-a.s., for every Borel X subset of C
SOURCE_CONCLUSION: dim^0_H X/(xi*(Q+2)) <= dim^gamma_H X <= dim^0_H X/(xi*(Q-2))
CONSTANT_SCOPE: exceptional set independent of X
FROZEN_FILE: LQGMetricKPZ/Frozen/Anchors/remark_1_9.lean
FROZEN_DECL: LQGMetricKPZ.remark_1_9
FROZEN_ANCHOR_ID: thm.remark_1_9.v1
FROZEN_ABI_SHA256: e0c152d72f5002c07edb9a25d067565dda8805bedba61b54c2b2aeac3bbd18df
DEPS: asm:setting, def:dimQ, aux:ballcontent, rem:1.9#upper, rem:1.9#lower
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#rem1.9@L471-L480 | setting
EDGE: def:dimQ | source/paper.txt#rem1.9@L471-L480 | quantum dimension
EDGE: aux:ballcontent | source/paper.txt#rem1.9@L471-L480 | Euclidean dimension via dimH
EDGE: rem:1.9#upper | source/paper.txt#rem1.9@L476-L480 | upper half
EDGE: rem:1.9#lower | source/paper.txt#rem1.9@L476-L480 | lower half
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor thm.remark_1_9.v1 (AUTO-4). The Hoelder statements are the node dfg19:thm1.7.holder (slice E, from DFGPS Prop 3.18). 'Strictly better than (1.16)' (L481-L484) is a comparison feeding no root: EXCLUDED.

NODE: eq:1.15#h-monotone
KIND: step
TITLE: The bound function h(s)=xi*s*(Q-xi*s+sqrt(4-2Q*xi*s+xi^2*s^2)) of (1.15) is increasing on [0,2/(xi*Q))
STATEMENT_SOURCE: source/paper.txt#thm1.8@L426-L440
PROOF_SOURCE: source/paper.txt#thm1.8@L426-L440
CONTRACT_ID: A.eq_1_15_h_monotone
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: s in [0,2/(xi*Q)); gamma in (0,2); xi,Q as in (1.5)
SOURCE_QUANTIFIERS: s
SOURCE_CONCLUSION: h is well defined, continuous and nondecreasing on [0,2/(xi*Q)] with h(0)=0; hence s<=s0<2/(xi*Q) implies h(s)<=h(s0)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: par:gamma-facts
ROUTES: -
ROUTE_FOR: -
EDGE: par:gamma-facts | source/paper.txt#thm1.8@L426-L440 | radicand 4-2Q*xi*s+xi^2*s^2>0 for s<2/(xi*Q); signs of Q and xi
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-section-3 / S2-P5 (monotonicity of h is used implicitly in Cor 1.10 and Cor 1.11 to substitute an upper bound for dim^gamma; h increasing verified by S1 numerically and symbolically, not displayed in the paper).

NODE: cor:1.10#image-borel
KIND: step
TITLE: The image of a D_h-continuous curve on [a,b] is compact, hence Borel, in the Euclidean topology
STATEMENT_SOURCE: source/paper.txt#cor1.10@L490-L497
PROOF_SOURCE: source/paper.txt#cor1.10@L490-L497
CONTRACT_ID: A.cor_1_10_image_borel
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: eta:R->C; ContinuousOn (D_h∘eta) on [a,b]; D_h induces the Euclidean topology on C
SOURCE_QUANTIFIERS: a,b,eta
SOURCE_CONCLUSION: eta([a,b]) is compact and Borel
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#cor1.10@L490-L497 | D_h is a continuous metric: D_h-topology equals the Euclidean topology (carrier change)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Not displayed in the paper (Theorem 1.8 is applied to Borel sets).

NODE: cor:1.10#rect-dim
KIND: step
TITLE: A D_h-rectifiable curve has D_h-Hausdorff dimension at most 1 (the paper says 'is 1')
STATEMENT_SOURCE: source/paper.txt#cor1.10@L497-L498
PROOF_SOURCE: source/paper.txt#cor1.10@L497-L498
CONTRACT_ID: A.cor_1_10_rect_dim
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: eta a D_h-continuous curve on [a,b] with len(eta;D_h)<infinity
SOURCE_QUANTIFIERS: a,b,eta
SOURCE_CONCLUSION: dim^gamma_H eta([a,b]) <= 1 (arc-length reparametrization is a 1-Lipschitz surjection from [0,len] onto the image for D_h; Hausdorff dimension of the image under a Lipschitz map of an interval is at most 1)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:1.1, def:dimQ, ext:standard-holder-dim, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: def:1.1 | source/paper.txt#cor1.10@L497-L498 | D_h-length of a curve and D_h-rectifiable
EDGE: def:dimQ | source/paper.txt#cor1.10@L497-L498 | dimension in the metric space (X,D_h)
EDGE: ext:standard-holder-dim | source/paper.txt#cor1.10@L497-L498 | Lipschitz images do not raise dimension
EDGE: asm:setting | source/paper.txt#cor1.10@L497-L498 | D_h a length-type metric with finite values
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: G13 (S1): arc-length reparametrization and Lipschitz image; the paper's one-line proof asserts the dimension 'is 1' (only <=1 is needed; constant paths have dimension 0).

NODE: cor:1.10#apply-1.15
KIND: step
TITLE: Apply (1.15) to the path image: 1<2/(xi*Q), so dim^0 <= h(1)=xi*(Q-xi+sqrt(xi^2-2Q*xi+4))
STATEMENT_SOURCE: source/paper.txt#cor1.10@L497-L498
PROOF_SOURCE: source/paper.txt#cor1.10@L497-L498
CONTRACT_ID: A.cor_1_10_apply_1_15
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X=eta([a,b]) Borel with dim^gamma_H X<=1
SOURCE_QUANTIFIERS: a.s., all rectifiable eta
SOURCE_CONCLUSION: dim^0_H X <= h(dim^gamma_H X) <= h(1)=xi*(Q-xi+sqrt(xi^2-2*Q*xi+4))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.8.euclid, cor:1.10#rect-dim, cor:1.10#image-borel, eq:1.15#h-monotone, par:gamma-facts
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.8.euclid | source/paper.txt#cor1.10@L497-L498 | 'the result follows from (1.15)': first branch since s<=1<2/(xi*Q)
EDGE: cor:1.10#rect-dim | source/paper.txt#cor1.10@L497-L498 | s<=1
EDGE: cor:1.10#image-borel | source/paper.txt#cor1.10@L497-L498 | image is Borel so Theorem 1.8 applies
EDGE: eq:1.15#h-monotone | source/paper.txt#cor1.10@L497-L498 | h(s)<=h(1) for s<=1
EDGE: par:gamma-facts | source/paper.txt#cor1.10@L497-L498 | xi*Q<2 gives 1<2/(xi*Q); radicand xi^2-2Q*xi+4>0
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Paper writes only 'so the result follows from (1.15)'.

NODE: cor:1.10.rectifiable
KIND: theorem
TITLE: Corollary 1.10: a.s. every D_h-rectifiable path has Euclidean Hausdorff dimension at most xi*(Q-xi+sqrt(xi^2-2Q*xi+4))
STATEMENT_SOURCE: source/paper.txt#cor1.10@L490-L496
PROOF_SOURCE: source/paper.txt#cor1.10@L497-L498
CONTRACT_ID: paper.cor_1_10_rectifiable
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: asm:setting; paths eta continuous for D_h on [a,b] with finite D_h-length (AUTO-6)
SOURCE_QUANTIFIERS: P-a.s., for every a<=b and path eta
SOURCE_CONCLUSION: dim^0_H eta([a,b]) <= xi*(Q-xi+sqrt(xi^2-2*Q*xi+4))
CONSTANT_SCOPE: exceptional set independent of the path
FROZEN_FILE: LQGMetricKPZ/Frozen/Anchors/cor_1_10_rectifiable.lean
FROZEN_DECL: LQGMetricKPZ.cor_1_10_rectifiable
FROZEN_ANCHOR_ID: thm.cor_1_10_rectifiable.v1
FROZEN_ABI_SHA256: 7a87ec7db2f5e956a55f94f88f14fb6d570ded9a00d81345ad1e483f507e8162
DEPS: asm:setting, def:1.1, aux:ballcontent, cor:1.10#apply-1.15
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#cor1.10@L490-L496 | setting
EDGE: def:1.1 | source/paper.txt#cor1.10@L490-L496 | D_h-length and rectifiable
EDGE: aux:ballcontent | source/paper.txt#cor1.10@L490-L496 | Euclidean dimension via dimH
EDGE: cor:1.10#apply-1.15 | source/paper.txt#cor1.10@L497-L498 | the proof
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor thm.cor_1_10_rectifiable.v1 (AUTO-6).

NODE: cor:1.10#geodesic-rectifiable
KIND: step
TITLE: A D_h-geodesic is D_h-rectifiable (finite length D_h(eta(a),eta(b)))
STATEMENT_SOURCE: source/paper.txt#cor1.10@L490-L496
PROOF_SOURCE: source/paper.txt#cor1.10@L490-L496
CONTRACT_ID: A.cor_1_10_geodesic_rectifiable
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: eta D_h-continuous with len(eta;D_h)=D_h(eta(a),eta(b))
SOURCE_QUANTIFIERS: a,b,eta
SOURCE_CONCLUSION: len(eta;D_h)<infinity (D_h is finite on C by R1)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#cor1.10@L490-L496 | D_h finite continuous metric on C
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-6 mechanical companion.

NODE: cor:1.10.geodesic
KIND: theorem
TITLE: Corollary 1.10 for D_h-geodesics
STATEMENT_SOURCE: source/paper.txt#cor1.10@L490-L496
PROOF_SOURCE: source/paper.txt#cor1.10@L490-L496
CONTRACT_ID: paper.cor_1_10_geodesic
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: asm:setting; eta a D_h-geodesic: continuous for D_h with len(eta;D_h)=D_h(eta(a),eta(b))
SOURCE_QUANTIFIERS: P-a.s., for every a<=b and geodesic eta
SOURCE_CONCLUSION: dim^0_H eta([a,b]) <= xi*(Q-xi+sqrt(xi^2-2*Q*xi+4))
CONSTANT_SCOPE: none
FROZEN_FILE: LQGMetricKPZ/Frozen/Anchors/cor_1_10_geodesic.lean
FROZEN_DECL: LQGMetricKPZ.cor_1_10_geodesic
FROZEN_ANCHOR_ID: thm.cor_1_10_geodesic.v1
FROZEN_ABI_SHA256: a4013e4a89bc6e48fe157cf0e7e4ff288a978cd26f97648376232bcf9b09a9d9
DEPS: asm:setting, cor:1.10.rectifiable, cor:1.10#geodesic-rectifiable
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#cor1.10@L490-L496 | setting
EDGE: cor:1.10.rectifiable | source/paper.txt#cor1.10@L490-L496 | geodesics are rectifiable
EDGE: cor:1.10#geodesic-rectifiable | source/paper.txt#cor1.10@L490-L496 | finite length
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor thm.cor_1_10_geodesic.v1 (AUTO-6).

NODE: par:sqrt83-values
KIND: step
TITLE: Parameter values at gamma=sqrt(8/3) with d=4: xi=1/sqrt6, Q=5/sqrt6, xi*Q=5/6
STATEMENT_SOURCE: source/paper.txt#cor1.10@L503-L506
PROOF_SOURCE: source/paper.txt#cor1.10@L503-L506
CONTRACT_ID: A.par_sqrt83_values
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: gamma=sqrt(8/3); d_{sqrt(8/3)}=4 (R3 hypothesis)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: Q=2/gamma+gamma/2=5/sqrt6; xi=gamma/4=1/sqrt6; xi*Q=5/6
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:1.5
ROUTES: -
ROUTE_FOR: -
EDGE: eq:1.5 | source/paper.txt#cor1.10@L503-L506 | definitions of Q and xi evaluated at gamma=sqrt(8/3)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: R3: d_{sqrt(8/3)}=4 is a hypothesis of the consuming conditional anchors (not an external node).

NODE: cor:1.10#sqrt83-arith
KIND: step
TITLE: Evaluate h(1) at gamma=sqrt(8/3): (4+sqrt15)/6 (about 1.31216)
STATEMENT_SOURCE: source/paper.txt#cor1.10@L503-L506
PROOF_SOURCE: source/paper.txt#cor1.10@L503-L506
CONTRACT_ID: A.cor_1_10_sqrt83_arith
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: xi=1/sqrt6, Q=5/sqrt6
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: xi*(Q-xi+sqrt(xi^2-2*Q*xi+4)) = (4+sqrt15)/6
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: par:sqrt83-values, cor:1.10.rectifiable
ROUTES: -
ROUTE_FOR: -
EDGE: par:sqrt83-values | source/paper.txt#cor1.10@L503-L506 | the parameter values
EDGE: cor:1.10.rectifiable | source/paper.txt#cor1.10@L503-L506 | bound (1.17) at the specialised parameters
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Arithmetic checked in S1 section 3. Overlaps the pre-marked exposition range L503-L512 only for the frozen range L503-L506.

NODE: cor:1.10.sqrt83
KIND: theorem
TITLE: Corollary 1.10 at gamma=sqrt(8/3): dimension at most (4+sqrt15)/6 (conditional on d=4, R3)
STATEMENT_SOURCE: source/paper.txt#cor1.10@L503-L506
PROOF_SOURCE: source/paper.txt#cor1.10@L503-L506
CONTRACT_ID: paper.cor_1_10_sqrt83_of_dGamma
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: gamma=sqrt(8/3); d_{sqrt(8/3)}=4 (R3 hypothesis); asm:setting; rectifiable paths
SOURCE_QUANTIFIERS: P-a.s., for every a<=b and rectifiable eta
SOURCE_CONCLUSION: dim^0_H eta([a,b]) <= (4+sqrt15)/6
CONSTANT_SCOPE: none
FROZEN_FILE: LQGMetricKPZ/Frozen/Anchors/cor_1_10_sqrt83_of_dGamma.lean
FROZEN_DECL: LQGMetricKPZ.cor_1_10_sqrt83_of_dGamma
FROZEN_ANCHOR_ID: thm.cor_1_10_sqrt83_of_dGamma.v1
FROZEN_ABI_SHA256: f336ac3ca3b5f17c3db731f013492e05a38365a0c6c8b92a213b1f50e61a8d9f
DEPS: asm:setting, cor:1.10.rectifiable, cor:1.10#sqrt83-arith
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#cor1.10@L503-L506 | setting at gamma=sqrt(8/3)
EDGE: cor:1.10.rectifiable | source/paper.txt#cor1.10@L503-L506 | general bound (1.17)
EDGE: cor:1.10#sqrt83-arith | source/paper.txt#cor1.10@L503-L506 | evaluate (1.17) at xi=1/sqrt6, Q=5/sqrt6
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor thm.cor_1_10_sqrt83_of_dGamma.v1 (R3 conditional).

NODE: cor:1.11#boundary-borel
KIND: step
TITLE: The frontier of a complementary component of the closed ball is closed, hence Borel
STATEMENT_SOURCE: source/paper.txt#cor1.11@L513-L527
PROOF_SOURCE: source/paper.txt#cor1.11@L513-L527
CONTRACT_ID: A.cor_1_11_boundary_borel
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z in C; s>0; U={u : D_h(z,u)>s} open (D_h continuous); C a connected component of U
SOURCE_QUANTIFIERS: z,s,w
SOURCE_CONCLUSION: frontier C is closed, so Borel (R7: closed metric ball, components of its complement)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#cor1.11@L523-L527 | D_h continuous metric so the open set U exists
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: R7. Not displayed in the paper.

NODE: cor:1.11#apply-1.15
KIND: step
TITLE: Apply (1.15) to the boundary component with dim^gamma<=2: 2<2/(xi*Q)=12/5, so dim^0 <= h(2)
STATEMENT_SOURCE: source/paper.txt#cor1.11@L513-L527
PROOF_SOURCE: source/paper.txt#cor1.11@L513-L527
CONTRACT_ID: A.cor_1_11_apply_1_15
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: gamma=sqrt(8/3); d=4 (R3); X=frontier C Borel with dim^gamma_H X<=2 (R3 hypothesis in place of Bet15 Theorem 3)
SOURCE_QUANTIFIERS: a.s., all components
SOURCE_CONCLUSION: dim^0_H X <= h(dim^gamma_H X) <= h(2)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.8.euclid, cor:1.11#boundary-borel, eq:1.15#h-monotone, par:sqrt83-values
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.8.euclid | source/paper.txt#cor1.11@L520-L527 | 'from this and Theorem 1.8': first branch of (1.15)
EDGE: cor:1.11#boundary-borel | source/paper.txt#cor1.11@L520-L527 | X Borel
EDGE: eq:1.15#h-monotone | source/paper.txt#cor1.11@L520-L527 | h(s)<=h(2) for s<=2
EDGE: par:sqrt83-values | source/paper.txt#cor1.11@L520-L527 | xi*Q=5/6 so 2<12/5
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: R3: the Brownian-disk/Bet15 consequence (quantum dimension of each boundary <=2) is a hypothesis, not a node.

NODE: cor:1.11#arith
KIND: step
TITLE: Evaluate h(2) at gamma=sqrt(8/3): (3+2*sqrt2)/3 (about 1.9428)
STATEMENT_SOURCE: source/paper.txt#cor1.11@L523-L527
PROOF_SOURCE: source/paper.txt#cor1.11@L523-L527
CONTRACT_ID: A.cor_1_11_arith
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: xi=1/sqrt6, Q=5/sqrt6
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: h(2)=xi*2*(Q-2*xi+sqrt(4-4*Q*xi+4*xi^2)) = (3+2*sqrt2)/3
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: par:sqrt83-values
ROUTES: -
ROUTE_FOR: -
EDGE: par:sqrt83-values | source/paper.txt#cor1.11@L523-L527 | the parameter values
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Arithmetic checked in S1 section 3; the Mathematica comment at tex:L527 uses the inverse form and is consistent.

NODE: cor:1.11
KIND: theorem
TITLE: Corollary 1.11: Euclidean dimension of boundaries of complementary components of the sqrt(8/3)-LQG metric ball is at most (3+2*sqrt2)/3 (conditional, R3 and R7)
STATEMENT_SOURCE: source/paper.txt#cor1.11@L523-L527
PROOF_SOURCE: source/paper.txt#cor1.11@L513-L527
CONTRACT_ID: paper.cor_1_11_of_dGamma
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: gamma=sqrt(8/3); d_{sqrt(8/3)}=4 (R3); z in C, s>0; each component C of {u : D_h(z,u)>s} (closed ball complement, R7) whose boundary has dim^gamma_H<=2 (R3)
SOURCE_QUANTIFIERS: z,s fixed; then P-a.s., for every point w of the complement
SOURCE_CONCLUSION: dim^0_H frontier(C_w) <= (3+2*sqrt2)/3
CONSTANT_SCOPE: none
FROZEN_FILE: LQGMetricKPZ/Frozen/Anchors/cor_1_11_of_dGamma.lean
FROZEN_DECL: LQGMetricKPZ.cor_1_11_of_dGamma
FROZEN_ANCHOR_ID: thm.cor_1_11_of_dGamma.v1
FROZEN_ABI_SHA256: 2fb4a74ed6b76e1edd8d826d79e5a8eb230b3ad376066495969b6652115ce588
DEPS: asm:setting, def:dimQ, cor:1.11#apply-1.15, cor:1.11#arith
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#cor1.11@L523-L527 | setting at gamma=sqrt(8/3)
EDGE: def:dimQ | source/paper.txt#cor1.11@L520-L527 | quantum dimension of the boundary
EDGE: cor:1.11#apply-1.15 | source/paper.txt#cor1.11@L520-L527 | Theorem 1.8 bound
EDGE: cor:1.11#arith | source/paper.txt#cor1.11@L523-L527 | value h(2)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor thm.cor_1_11_of_dGamma.v1 (R3, R7). The quantum-dimension hypothesis stands in for [Bet15, Theorem 3] and the Brownian-disk identification [MS15, LG19].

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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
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
SOURCE_HYPOTHESES: setting of Section 2.1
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
EDGE: asm:setting | source/paper.txt#sec2.1-setting@L574-L576 | setting
EDGE: ghm15:lem3.15 | source/paper.txt#lem2.3-intro@L617-L618 | "immediate consequence of [GHM15, Lemma 3.15]"
EDGE: lem:2.3#as-from-prob | source/paper.txt#lem2.3-intro@L617-L618 | passage from probability to almost sure with random delta
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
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
DEPS: asm:setting, eq:2.1, eq:2.3, lem:2.2#apply-lem2.3, lem:2.2#combine
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#sec2.1-setting@L574-L576 | setting
EDGE: eq:2.1 | source/paper.txt#lem2.2@L606-L611 | statement concerns X^{alpha,zeta}
EDGE: eq:2.3 | source/paper.txt#lem2.2@L612-L614 | m, M
EDGE: lem:2.2#apply-lem2.3 | source/paper.txt#proof-lem2.2@L634-L637 | continuity estimate (2.5)
EDGE: lem:2.2#combine | source/paper.txt#proof-lem2.2@L639-L647 | combination of (2.4) and (2.5)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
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
DEPS: asm:setting, ext:ms17-prop2.8, ext:standard-hausdorff-measure
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#sec2.2-reductions@L651-L658 | h is a GFF plus continuous function; Axiom III (Weyl) for the random continuous part
EDGE: ext:ms17-prop2.8 | source/paper.txt#sec2.2-reductions@L654-L656 | Markov property of whole-plane GFF cited to compare with zero-boundary GFF
EDGE: ext:standard-hausdorff-measure | source/paper.txt#sec2.2-reductions@L652-L653 | countable stability to reduce X to a bounded or compact piece
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-G1: Weyl scaling for the random continuous part (T^alpha unchanged, D_h = e^{xi f} D_g locally bi-Lipschitz, dimension invariance, additive constant); countable stability for bounded X (S1-G2, P12); R2 conditioning on X. Under R1 (U = C) the Markov-property coupling is not needed for the metric part.

NODE: ext:ms17-prop2.8
KIND: external
TITLE: [MS17, Proposition 2.8]: Markov property of the whole-plane GFF
STATEMENT_SOURCE: external:MS17#prop2.8
PROOF_SOURCE: -
CONTRACT_ID: B.ext_ms17_prop2_8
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: First cited in slice B; used only to motivate the Weyl reduction (not needed under R1, S1 5.5).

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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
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
DEPS: lem:2.4#instantiate, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.4#instantiate | source/paper.txt#proof-lem2.4-centre@L674-L677 | case z = 0
EDGE: asm:setting | source/paper.txt#proof-lem2.4-centre@L674-L677 | Axiom IV (translation) and Weyl; translation invariance of whole-plane GFF modulo constants
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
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
DEPS: ext:ds11-circleavg-indep, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: ext:ds11-circleavg-indep | source/paper.txt#proof-upper-eq2.12@L787-L788 | cited independence of circle average and lateral field
EDGE: asm:setting | source/paper.txt#proof-upper-eq2.12@L788-L792 | Axioms II and III: internal metric is a measurable function of (h - h_{2r_i}(z_i)) on B_{2r_i}(z_i)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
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
DEPS: lem:2.4
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.4 | source/paper.txt#proof-upper-eq2.13@L803-L810 | Lemma 2.4 with p = l; O_r(r^{xi Q l}) absorbed into r^{o_delta(1)}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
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
DEPS: eq:2.3, ext:standard-gaussian-tail
ROUTES: -
ROUTE_FOR: -
EDGE: eq:2.3 | source/paper.txt#proof-upper-eq2.14@L811-L822 | M bounds the exponential on the event; m, M enter the tail
EDGE: ext:standard-gaussian-tail | source/paper.txt#proof-upper-eq2.15@L823-L831 | Gaussian tail bound for h_{2r_i}(z_i) / log(1/2r_i)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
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
DEPS: thm:1.5#upper-independence, thm:1.5#upper-first-moment, thm:1.5#upper-second-moment, thm:1.5#upper-params
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.5#upper-independence | source/paper.txt#proof-upper-exponent@L833-L838 | (2.12) equals the product of the two expectations
EDGE: thm:1.5#upper-first-moment | source/paper.txt#proof-upper-exponent@L833-L838 | (2.13) exponent xi Q l
EDGE: thm:1.5#upper-second-moment | source/paper.txt#proof-upper-exponent@L833-L838 | (2.14)-(2.15) exponents -l xi M and (m^2 and M^2)/2
EDGE: thm:1.5#upper-params | source/paper.txt#proof-upper-exponent@L840-L844 | choice of x makes the exponent strictly larger than x
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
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
DEPS: lem:2.7#instantiate, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.7#instantiate | source/paper.txt#proof-lem2.7-centre@L886-L888 | case z = 0
EDGE: asm:setting | source/paper.txt#proof-lem2.7-centre@L886-L888 | translation invariance, Axiom IV
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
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
DEPS: ghm15:lem3.13, hmp10:prop2.1
ROUTES: -
ROUTE_FOR: -
EDGE: ghm15:lem3.13 | source/paper.txt#eq-2.21@L904-L905 | "see e.g. [GHM15, Lemma 3.13]": continuity modulus of the circle-average process
EDGE: hmp10:prop2.1 | source/paper.txt#eq-2.21@L905-L905 | Lemma 3.13 itself follows from HMP Prop 2.1
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-G7/F3: the text says abs(1/n - r) <= 4r (typo for 4r^2); crossing argument (about 150 lines) is stated without proof; annulus inclusion checked for r < 0.0276 (S1 5.6).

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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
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
DEPS: lem:2.2, prop:2.5#holder-step
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.2 | source/paper.txt#prop2.5-eq2.28@L978-L983 | lower bound of Lemma 2.2 at scale r_i < delta
EDGE: prop:2.5#holder-step | source/paper.txt#prop2.5-eq2.28@L978-L979 | r_i < delta^{chi/l} makes the Lemma 2.2 threshold applicable
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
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
DEPS: lem:2.6, prop:2.5#quantum-cover
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.6 | source/paper.txt#prop2.5-lem2.6@L984-L986 | lower bound of D_h(boundary B_{r_i}, boundary B_{r_i/2}) uniform over all centres and radii
EDGE: prop:2.5#quantum-cover | source/paper.txt#prop2.5-lem2.6@L988-L990 | (2.27) upper bound by tilde r_i
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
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
DEPS: prop:2.5#apply-lem2.2, prop:2.5#apply-lem2.6, prop:2.5#quantum-cover
ROUTES: -
ROUTE_FOR: -
EDGE: prop:2.5#apply-lem2.2 | source/paper.txt#prop2.5-exponent@L992-L997 | (2.28) lower bound on h_{r_i}(z_i)
EDGE: prop:2.5#apply-lem2.6 | source/paper.txt#prop2.5-exponent@L988-L1000 | tilde r_i >= r_i^{xi Q + zeta} e^{xi h}
EDGE: prop:2.5#quantum-cover | source/paper.txt#prop2.5-exponent@L996-L1000 | sum of tilde r_i^l < delta from (2.24)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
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
DEPS: prop:2.5#exponent-chain, aux:ballcontent
ROUTES: -
ROUTE_FOR: -
EDGE: prop:2.5#exponent-chain | source/paper.txt#prop2.5-claim@L1001-L1003 | (2.26) for every eps gives the Euclidean content of X^{alpha,zeta} at exponent (xi(Q-m)+zeta) l is zero
EDGE: aux:ballcontent | source/paper.txt#prop2.5-claim@L1001-L1003 | translation of small sums of powers of Euclidean radii into dim^0 bound (carrier change D_h to Euclidean)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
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
DEPS: prop:2.5, ghm15:thm4.1.lower
ROUTES: -
ROUTE_FOR: -
EDGE: prop:2.5 | source/paper.txt#thm1.5-lower-proof@L856-L857 | "immediate consequence of Proposition 2.5"
EDGE: ghm15:thm4.1.lower | source/paper.txt#thm1.5-lower-proof@L856-L857 | (1.11): dim^0(X cap T^alpha) = max(dim^0 X - alpha^2/2, 0); this is where independence of X and h enters
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Consumers (thm:1.5.det / thm:1.5.indep, slice A) record DEPS on this assembly ID.

NODE: thm:1.4#upper-optimal-alpha
KIND: application
TITLE: Theorem 1.5 lower bound applied at the maximizing alpha*
STATEMENT_SOURCE: source/paper.txt#thm-1.4-upper-optimal-alpha@L1009-L1016
PROOF_SOURCE: source/paper.txt#thm-1.4-upper-optimal-alpha@L1009-L1016
CONTRACT_ID: C.thm_1_4_upper_optimal_alpha
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X bounded deterministic Borel (WLOG, L1005-L1006); h normalized whole-plane GFF; alpha* = Q - sqrt(Q^2 - 2 dim0 X)
SOURCE_QUANTIFIERS: alpha* is chosen from dim0 X before omega; then Theorem 1.5 lower bound is applied at that alpha
SOURCE_CONCLUSION: a.s. dimγ(X ∩ T_h^{alpha*}) >= (1/ξ)(Q - sqrt(Q^2 - 2 dim0 X))   (3.1)
CONSTANT_SCOPE: alpha* is a deterministic function of dim0 X (X deterministic); alpha* lies in [0,γ] subset [-2,2]; no dependence on omega
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, red:normalize, thm:1.5#proof-lower
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#thm-1.4-upper-optimal-alpha@L1005-L1006 | setting of Section 3 (gamma, D, h, Q, xi)
EDGE: red:normalize | source/paper.txt#thm-1.4-upper-optimal-alpha@L1005-L1006 | WLOG X bounded deterministic and h normalized
EDGE: thm:1.5#proof-lower | source/paper.txt#thm-1.4-upper-optimal-alpha@L1009-L1016 | lower bound on dimγ(X ∩ T_h^alpha) from Section 2.3, evaluated at its maximizer alpha*; maximization is elementary calculus
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: alpha* in [-2,2] and Q^2-2dim0 X >= 0 (dim0 X <= 2 < Q^2/2) are needed for the cited Theorem 1.5 range (S2 2.1); calculus of the maximization is below the step threshold.

NODE: thm:1.4#upper-invert
KIND: step
TITLE: Inversion of (3.1): upper bound dim0 X <= xi Q s - xi^2 s^2/2
STATEMENT_SOURCE: source/paper.txt#thm-1.4-upper-invert@L1017-L1018
PROOF_SOURCE: source/paper.txt#thm-1.4-upper-invert@L1017-L1018
CONTRACT_ID: C.thm_1_4_upper_invert
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (3.1) holds; s = dimγ X; dimγ(X ∩ T) <= dimγ X
SOURCE_QUANTIFIERS: a.s., after (3.1)
SOURCE_CONCLUSION: a.s. dim0 X <= ξQ dimγ X - ξ^2 (dimγ X)^2/2  (the upper bound for dim0 X in (1.9))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.4#upper-optimal-alpha, thm:1.4#lower-dgamma-bound, ext:standard-hausdorff-measure
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.4#upper-optimal-alpha | source/paper.txt#thm-1.4-upper-invert@L1017-L1018 | (3.1) gives dimγ X >= alpha*/xi
EDGE: thm:1.4#lower-dgamma-bound | source/paper.txt#thm-1.4-upper-invert@L1017-L1018 | a-priori dimγ X <= d_γ (finite, at most (2Q-alpha*)/xi) so that F(s) >= F(alpha*/xi) = dim0 X on the increasing branch (S2 2.1)
EDGE: ext:standard-hausdorff-measure | source/paper.txt#thm-1.4-upper-invert@L1017-L1017 | monotonicity dimγ(X ∩ T) <= dimγ X
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-2.1 (the source calls the inversion immediate; F(s)=ξQs-ξ^2 s^2/2 is nondecreasing only for s <= Q/ξ, so one needs s <= (2Q-alpha*)/ξ; this a-priori bound is the d_γ bound of the lower-bound half, and s = infinity must be excluded first).

NODE: thm:1.4#proof-upper
KIND: step
TITLE: Proof of Theorem 1.4, upper bound for dim0 X
STATEMENT_SOURCE: source/paper.txt#thm-1.4-proof-upper@L1009-L1018
PROOF_SOURCE: source/paper.txt#thm-1.4-proof-upper@L1009-L1018
CONTRACT_ID: C.thm_1_4_proof_upper
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X bounded deterministic Borel; h normalized whole-plane GFF
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: a.s. dim0 X <= ξQ dimγ X - ξ^2 (dimγ X)^2/2
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, red:normalize, thm:1.4#upper-optimal-alpha, thm:1.4#upper-invert
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#thm-1.4-proof-upper@L1005-L1006 | setting
EDGE: red:normalize | source/paper.txt#thm-1.4-proof-upper@L1005-L1006 | WLOG reduction
EDGE: thm:1.4#upper-optimal-alpha | source/paper.txt#thm-1.4-proof-upper@L1009-L1016 | choice of alpha* and (3.1)
EDGE: thm:1.4#upper-invert | source/paper.txt#thm-1.4-proof-upper@L1017-L1018 | final inversion step
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Source calls this an immediate consequence of Theorem 1.5; the bridge is the node upper-invert (SOURCE_GAP S2-2.1).

NODE: lem:3.1#independence
KIND: step
TITLE: Independence of h_1(z)-h_{2r}(z) and the rescaled internal metric
STATEMENT_SOURCE: source/paper.txt#lem-3.1-independence@L1029-L1033
PROOF_SOURCE: source/paper.txt#lem-3.1-independence@L1029-L1033
CONTRACT_ID: C.lem_3_1_independence
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z in C; 2r <= 1; D_h satisfies locality and Weyl scaling (Axioms II, III); h normalized whole-plane GFF
SOURCE_QUANTIFIERS: for all z, r with 2r<=1
SOURCE_CONCLUSION: h_1(z)-h_{2r}(z) is centered Gaussian with variance log(r^{-1}) - log 2 (the source writes log eps^{-1} - log 2) and is independent of e^{-ξ h_{2r}(z)} D_h(u,v;B_{2r}(z)) = D_{h-h_{2r}(z)}(u,v;B_{2r}(z)), which is a.s. a function of (h-h_{2r}(z))|_{B_{2r}(z)}
CONSTANT_SCOPE: none (exact identity in law)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:ds11-circleavg-indep, asm:setting, red:normalize
ROUTES: -
ROUTE_FOR: -
EDGE: ext:ds11-circleavg-indep | source/paper.txt#lem-3.1-independence@L1029-L1030 | circle-average increment independent of the field minus its circle average inside the ball [DS11, Section 3.1]
EDGE: asm:setting | source/paper.txt#lem-3.1-independence@L1030-L1033 | Axioms II (locality) and III (Weyl scaling) of the LQG metric, with a random additive constant h_{2r}(z)
EDGE: red:normalize | source/paper.txt#lem-3.1-independence@L1029-L1029 | normalization h_1(0)=0 and whole-plane GFF law
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2-T1: log eps^{-1} should read log r^{-1}; the case 2r <= 1 is needed. Locality must be applied to the field h - h_{2r}(z) (random constant) - S2 2.2 item 2.

NODE: lem:3.1#moment-scaled
KIND: application
TITLE: Moment bound (3.3) with the factor e^{-xi h_1(z)}
STATEMENT_SOURCE: source/paper.txt#lem-3.1-moment-scaled@L1034-L1045
PROOF_SOURCE: source/paper.txt#lem-3.1-moment-scaled@L1034-L1045
CONTRACT_ID: C.lem_3_1_moment_scaled
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: p in (0,4d_γ/γ^2); z in C; r->0
SOURCE_QUANTIFIERS: p, z fixed; O_r constant depends on p only (z uniform)
SOURCE_CONCLUSION: E[(e^{-ξ h_1(z)} sup_{u,v in B_r(z)} D_h(u,v;B_{2r}(z)))^p] = O_r(r^{ξQp - ξ^2 p^2/2})   (3.3)
CONSTANT_SCOPE: implied constant depends on p only, uniform in z
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.4, lem:3.1#independence, ext:standard-gaussian-mgf
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.4 | source/paper.txt#lem-3.1-moment-scaled@L1034-L1034 | moment bound (2.6) for e^{-xi h_{2r}(z)} sup D_h(.;B_{2r}(z)) with exponent p
EDGE: lem:3.1#independence | source/paper.txt#lem-3.1-moment-scaled@L1035-L1042 | factorization of the expectation into E[e^{ξp(h_{2r}(z)-h_1(z))}] times the Lemma 2.4 moment
EDGE: ext:standard-gaussian-mgf | source/paper.txt#lem-3.1-moment-scaled@L1034-L1034 | E[e^Z]=e^{Var(Z)/2} for the Gaussian h_{2r}(z)-h_1(z)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2-T2: B_{2r}(0) in the display should read B_{2r}(z).

NODE: lem:3.1#variance-bound
KIND: step
TITLE: Variance of h_1(z) bounded uniformly on compact K
STATEMENT_SOURCE: source/paper.txt#lem-3.1-variance-bound@L1047-L1048
PROOF_SOURCE: source/paper.txt#lem-3.1-variance-bound@L1047-L1048
CONTRACT_ID: C.lem_3_1_variance_bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: K compact; z in K; h normalized so h_1(0)=0 a.s.
SOURCE_QUANTIFIERS: K fixed, then z in K
SOURCE_CONCLUSION: h_1(z) is centered Gaussian with Var(h_1(z)) <= V(K) < infinity, V depending only on K
CONSTANT_SCOPE: V depends only on K (and the normalization)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, red:normalize
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#lem-3.1-variance-bound@L1047-L1048 | h is a whole-plane GFF so circle averages are jointly Gaussian with explicit covariance
EDGE: red:normalize | source/paper.txt#lem-3.1-variance-bound@L1047-L1048 | normalization h_1(0)=0 makes h_1(z) a centered Gaussian increment
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-G2 (asserted without proof; needs continuity of the increment covariance in z over compact K).

NODE: lem:3.1#holder
KIND: application
TITLE: Hölder step (3.4) removing e^{-xi h_1(z)}
STATEMENT_SOURCE: source/paper.txt#lem-3.1-holder@L1048-L1063
PROOF_SOURCE: source/paper.txt#lem-3.1-holder@L1048-L1063
CONTRACT_ID: C.lem_3_1_holder
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: q>1 with qp < 4d_γ/γ^2; p in (0,4d_γ/γ^2); K compact; z in K
SOURCE_QUANTIFIERS: p, K, q fixed; r->0
SOURCE_CONCLUSION: E[(sup_{u,v in B_r(z)} D_h(u,v;B_{2r}(z)))^p] <= E[e^{ξ p q h_1(z)/(q-1)}]^{1-1/q} E[(e^{-ξ h_1(z)} sup ... )^{pq}]^{1/q} = O_r(r^{ξQp - ξ^2 p^2 q/2})   (3.4)
CONSTANT_SCOPE: implied constant depends on p, q, K; uniform in z in K
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:3.1#moment-scaled, lem:3.1#variance-bound, ext:standard-holder-inequality
ROUTES: -
ROUTE_FOR: -
EDGE: lem:3.1#moment-scaled | source/paper.txt#lem-3.1-holder@L1048-L1062 | (3.3) applied with exponent pq in place of p
EDGE: lem:3.1#variance-bound | source/paper.txt#lem-3.1-holder@L1047-L1048 | Gaussian mgf of h_1(z) controlled by the variance bound V(K)
EDGE: ext:standard-holder-inequality | source/paper.txt#lem-3.1-holder@L1048-L1060 | Hölder inequality with conjugate exponents q and q/(q-1)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-P4/T3 (the displayed first factor omits the factor p; correct constant exp(ξ^2 p^2 q V/(2(q-1))) which blows up as q->1, relevant to the next step).

NODE: lem:3.1#q-to-one
KIND: step
TITLE: Sending q -> 1 slowly with r -> 0
STATEMENT_SOURCE: source/paper.txt#lem-3.1-q-to-one@L1065-L1066
PROOF_SOURCE: source/paper.txt#lem-3.1-q-to-one@L1065-L1066
CONTRACT_ID: C.lem_3_1_q_to_one
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: p in (0,4d_γ/γ^2); K compact
SOURCE_QUANTIFIERS: p, K fixed; then q=q(r) depending on r; z in K
SOURCE_CONCLUSION: (3.2): E[(sup_{B_r(z)} D_h)^p] <= r^{ξQp - ξ^2 p^2/2 + o_r(1)} with o_r(1) depending only on p and K (note D_h(u,v) <= D_h(u,v;B_{2r}(z)))
CONSTANT_SCOPE: o_r(1) depends only on p, K
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:3.1#holder, lem:2.4
ROUTES: -
ROUTE_FOR: -
EDGE: lem:3.1#holder | source/paper.txt#lem-3.1-q-to-one@L1065-L1066 | (3.4) for every admissible q>1, then q=q(r) -> 1 with (q-1) log(1/r) -> infinity
EDGE: lem:2.4 | source/paper.txt#lem-3.1-q-to-one@L1065-L1066 | the O_r constant of (3.3) at exponent pq must be uniform for pq in a compact subinterval of (0,4d_γ/γ^2)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-G1 (uniform-on-compacts constant in p, e.g. via Lyapunov interpolation) and S2-P4 (choice of rate, e.g. q-1=(log(1/r))^{-1/2}).

NODE: lem:3.1
KIND: lemma
TITLE: Moment bound for the quantum diameter of a Euclidean ball
STATEMENT_SOURCE: source/paper.txt#lem-3.1@L1020-L1028
PROOF_SOURCE: source/paper.txt#lem-3.1@L1029-L1066
CONTRACT_ID: C.lem_3_1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: p in (0,4d_γ/γ^2); K compact subset of C; z in K; h normalized whole-plane GFF (WLOG)
SOURCE_QUANTIFIERS: p, K, then z in K, then r->0
SOURCE_CONCLUSION: E[(sup_{u,v in B_r(z)} D_h(u,v))^p] <= r^{ξQp - ξ^2 p^2/2 + o_r(1)} as r->0
CONSTANT_SCOPE: the rate of o_r(1) depends only on p and K
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, red:normalize, lem:3.1#q-to-one
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#lem-3.1@L1020-L1028 | setting
EDGE: red:normalize | source/paper.txt#lem-3.1@L1005-L1006 | WLOG normalization of h
EDGE: lem:3.1#q-to-one | source/paper.txt#lem-3.1@L1065-L1066 | final limiting argument yields (3.2)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Under R2 and the plane reduction, the statement is about the field h only (no X).

NODE: thm:1.4#lower-reduction
KIND: step
TITLE: Reduction of the lower bound for dim0 X to a.s. statements for each ell
STATEMENT_SOURCE: source/paper.txt#thm-1.4-lower-reduction@L1067-L1068
PROOF_SOURCE: source/paper.txt#thm-1.4-lower-reduction@L1067-L1068
CONTRACT_ID: C.thm_1_4_lower_reduction
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X bounded deterministic Borel; F(ℓ)=ξQℓ-ξ^2ℓ^2/2
SOURCE_QUANTIFIERS: ell ranges over a set fixed before omega
SOURCE_CONCLUSION: dim0 X >= F(dimγ X) a.s. is equivalent to: for every ell in (0,4d_γ/γ^2) with F(ell) > dim0 X, a.s. dimγ X <= ell
CONSTANT_SCOPE: ell deterministic (fixed before omega)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, ext:dzz18-dgamma
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#thm-1.4-lower-reduction@L1067-L1068 | xi, Q, d_γ and the definition of dimγ
EDGE: ext:dzz18-dgamma | source/paper.txt#thm-1.4-lower-reduction@L1068-L1068 | d_γ>2 and F(d_γ)=2 used to decide which ell are admissible
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-P2/Q1 (AUTO-11): the source range ell in [0,d_γ] is vacuous when dim0 X = 2 and cannot give dimγ X <= d_γ; repaired range is (0,4d_γ/γ^2), the range of Lemma 3.1. ell=0 is vacuous.

NODE: thm:1.4#lower-cover
KIND: step
TITLE: Euclidean ball cover of X with small sum of r_i^x
STATEMENT_SOURCE: source/paper.txt#thm-1.4-lower-cover@L1069-L1073
PROOF_SOURCE: source/paper.txt#thm-1.4-lower-cover@L1069-L1073
CONTRACT_ID: C.thm_1_4_lower_cover
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X bounded deterministic Borel; x in (dim0 X, F(ell)); eps>0
SOURCE_QUANTIFIERS: x and ell fixed; then eps; cover chosen from X, x, eps only (deterministic)
SOURCE_CONCLUSION: there exist z_i in X and r_i>0 with X ⊂ ∪_i B_{r_i}(z_i) and sum_i r_i^x < eps
CONSTANT_SCOPE: the cover depends on X, x, eps only, not on omega
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: aux:ballcontent, ext:standard-hausdorff-measure
ROUTES: -
ROUTE_FOR: -
EDGE: aux:ballcontent | source/paper.txt#thm-1.4-lower-cover@L1069-L1073 | definition of Euclidean Hausdorff dimension in terms of ball covers (content) with centres in X
EDGE: ext:standard-hausdorff-measure | source/paper.txt#thm-1.4-lower-cover@L1069-L1073 | Hausdorff content vanishes below the dimension
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2-T4: 'if eps >= max r_i^x is sufficiently small' should read r_i <= eps^{1/x}. Centres lie in X.

NODE: thm:1.4#lower-expectation
KIND: application
TITLE: Expectation bound for the sum of ell-th powers of quantum diameters
STATEMENT_SOURCE: source/paper.txt#thm-1.4-lower-expectation@L1074-L1082
PROOF_SOURCE: source/paper.txt#thm-1.4-lower-expectation@L1074-L1082
CONTRACT_ID: C.thm_1_4_lower_expectation
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: cover from lower-cover with x<F(ell); X bounded; eps small enough
SOURCE_QUANTIFIERS: eps small depending on ell, x, X; expectation over omega
SOURCE_CONCLUSION: E[sum_i (sup_{u,v in B_{r_i}(z_i)} D_h(u,v))^ell] <= sum_i r_i^{F(ell)+o(1)} <= sum_i r_i^x < eps
CONSTANT_SCOPE: o(1) from Lemma 3.1 with K = closure of X, p = ell; chosen so that F(ell)-o(1) >= x
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:3.1, thm:1.4#lower-cover, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: lem:3.1 | source/paper.txt#thm-1.4-lower-expectation@L1074-L1081 | Lemma 3.1 with p=ell and K=closure of X bounds each term (z_i in X is in K)
EDGE: thm:1.4#lower-cover | source/paper.txt#thm-1.4-lower-expectation@L1074-L1075 | the cover B_{r_i}(z_i) with sum r_i^x<eps
EDGE: asm:setting | source/paper.txt#thm-1.4-lower-expectation@L1074-L1075 | setting
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Parameter choice: eta = F(ell)-x gives r_i^{F(ell)-eta}=r_i^x and r_i<1 for eps small (S2 2.3). Exchange of expectation and sum by Tonelli (G3: measurability of sup over balls).

NODE: thm:1.4#lower-markov-bc
KIND: step
TITLE: Markov inequality and Borel-Cantelli over eps = 2^{-n}
STATEMENT_SOURCE: source/paper.txt#thm-1.4-lower-markov-bc@L1083-L1091
PROOF_SOURCE: source/paper.txt#thm-1.4-lower-markov-bc@L1083-L1091
CONTRACT_ID: C.thm_1_4_lower_markov_bc
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: bound of lower-expectation holds for all small eps
SOURCE_QUANTIFIERS: ell fixed; eps=2^{-n}; n -> infinity
SOURCE_CONCLUSION: a.s. for all large n there is a cover B_{r_i}(z_i) of X with sum_i (sup_{B_{r_i}(z_i)} D_h)^ell <= 2^{-n/2}
CONSTANT_SCOPE: ell deterministic
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.4#lower-expectation, ext:standard-borel-cantelli
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.4#lower-expectation | source/paper.txt#thm-1.4-lower-markov-bc@L1083-L1089 | Markov: P[sum <= sqrt(eps)] >= 1 - sqrt(eps)
EDGE: ext:standard-borel-cantelli | source/paper.txt#thm-1.4-lower-markov-bc@L1090-L1091 | sum_n 2^{-n/2}<infinity
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: thm:1.4#lower-content-to-dim
KIND: step
TITLE: From small covering sums to dimγ X <= ell
STATEMENT_SOURCE: source/paper.txt#thm-1.4-lower-content-to-dim@L1090-L1091
PROOF_SOURCE: source/paper.txt#thm-1.4-lower-content-to-dim@L1090-L1091
CONTRACT_ID: C.thm_1_4_lower_content_to_dim
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a.s. covers with sum_i diam_{D_h}(B_i)^ell <= 2^{-n/2} for all large n
SOURCE_QUANTIFIERS: ell fixed; a.s.
SOURCE_CONCLUSION: a.s. dimγ X <= ell (the D_h Hausdorff measure of dimension ell vanishes)
CONSTANT_SCOPE: ell deterministic
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.4#lower-markov-bc, aux:ballcontent, ext:standard-hausdorff-measure
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.4#lower-markov-bc | source/paper.txt#thm-1.4-lower-content-to-dim@L1090-L1091 | covers with summable small sums
EDGE: aux:ballcontent | source/paper.txt#thm-1.4-lower-content-to-dim@L1090-L1091 | dimγ (D_h-Hausdorff dimension) via covers; carrier change Euclidean balls -> D_h-diameters
EDGE: ext:standard-hausdorff-measure | source/paper.txt#thm-1.4-lower-content-to-dim@L1090-L1091 | H^ell_{D_h}(X)=0 implies dimension <= ell; max D_h-diameter <= (sum)^{1/ell} -> 0
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2 2.3: need max D_h-diameter of the cover to tend to 0 so that the Hausdorff measure (not just a content) vanishes.

NODE: thm:1.4#lower-dgamma-bound
KIND: step
TITLE: A-priori bound dimγ X <= d_γ for bounded X
STATEMENT_SOURCE: source/paper.txt#thm-1.4-lower-dgamma-bound@L1067-L1068
PROOF_SOURCE: source/paper.txt#thm-1.4-lower-dgamma-bound@L1067-L1068
CONTRACT_ID: C.thm_1_4_lower_dgamma_bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X bounded deterministic Borel; h normalized
SOURCE_QUANTIFIERS: a.s.
SOURCE_CONCLUSION: a.s. dimγ X <= d_γ (in particular for X=[0,1]^2)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.4#lower-reduction, thm:1.4#lower-content-to-dim, ext:dzz18-dgamma
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.4#lower-reduction | source/paper.txt#thm-1.4-lower-dgamma-bound@L1067-L1068 | extended range ell in (d_γ,4d_γ/γ^2), where F(ell)>2>=dim0 X
EDGE: thm:1.4#lower-content-to-dim | source/paper.txt#thm-1.4-lower-dgamma-bound@L1067-L1091 | the same argument gives dimγ X <= ell for each rational ell in that range
EDGE: ext:dzz18-dgamma | source/paper.txt#thm-1.4-lower-dgamma-bound@L1068-L1068 | F(ell)>2 for ell in (d_γ,4d_γ/γ^2)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-P2/Q1/P6 (AUTO-11). Not stated in the source; it is the by-product of the repaired ell range. It feeds both the upper bound of Theorem 1.4 (upper-invert) and the d_γ branch of (1.14) (thm:1.8.quantum#dgamma-branch), and for X=ℂ it is the upper half of Cor 1.7 by countable stability.

NODE: thm:1.4#lower-conclude
KIND: step
TITLE: Countable intersection over ell and the infimum: dim0 X >= F(dimγ X)
STATEMENT_SOURCE: source/paper.txt#thm-1.4-lower-conclude@L1067-L1068
PROOF_SOURCE: source/paper.txt#thm-1.4-lower-conclude@L1067-L1068
CONTRACT_ID: C.thm_1_4_lower_conclude
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X bounded deterministic Borel
SOURCE_QUANTIFIERS: a.s. event built from rational ell in (0,4d_γ/γ^2) fixed before omega
SOURCE_CONCLUSION: a.s. dim0 X >= ξQ dimγ X - ξ^2 (dimγ X)^2/2 (lower bound for dim0 X in (1.9)); dimγ X finite
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.4#lower-reduction, thm:1.4#lower-content-to-dim, thm:1.4#lower-dgamma-bound
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.4#lower-reduction | source/paper.txt#thm-1.4-lower-conclude@L1067-L1068 | equivalence with the statements for each ell
EDGE: thm:1.4#lower-content-to-dim | source/paper.txt#thm-1.4-lower-conclude@L1067-L1091 | a.s. dimγ X <= ell for each admissible rational ell
EDGE: thm:1.4#lower-dgamma-bound | source/paper.txt#thm-1.4-lower-conclude@L1067-L1068 | dimγ X <= d_γ finite so F(dimγ X) is defined, and the case dim0 X = 2
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-P2 (ℝ≥0∞ handling; rational ell plus density).

NODE: thm:1.4#proof-lower
KIND: step
TITLE: Proof of Theorem 1.4, lower bound for dim0 X
STATEMENT_SOURCE: source/paper.txt#thm-1.4-proof-lower@L1067-L1068
PROOF_SOURCE: source/paper.txt#thm-1.4-proof-lower@L1067-L1091
CONTRACT_ID: C.thm_1_4_proof_lower
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X bounded deterministic Borel; h normalized whole-plane GFF
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: a.s. dim0 X >= ξQ dimγ X - ξ^2 (dimγ X)^2/2
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, red:normalize, thm:1.4#lower-reduction, thm:1.4#lower-conclude
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#thm-1.4-proof-lower@L1005-L1006 | setting
EDGE: red:normalize | source/paper.txt#thm-1.4-proof-lower@L1005-L1006 | WLOG reduction
EDGE: thm:1.4#lower-reduction | source/paper.txt#thm-1.4-proof-lower@L1067-L1068 | opening equivalence
EDGE: thm:1.4#lower-conclude | source/paper.txt#thm-1.4-proof-lower@L1090-L1091 | conclusion of the argument
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Chain: lower-cover -> lower-expectation (Lemma 3.1) -> lower-markov-bc -> lower-content-to-dim -> lower-conclude, all reached through lower-conclude.

NODE: thm:1.4#proof
KIND: step
TITLE: Assembly of the proof of Theorem 1.4 (Section 3)
STATEMENT_SOURCE: source/paper.txt#thm-1.4-proof@L1004-L1008
PROOF_SOURCE: source/paper.txt#thm-1.4-proof@L1004-L1091
CONTRACT_ID: C.thm_1_4_proof
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: as in Theorem 1.4 with X bounded deterministic, h normalized (WLOG)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: a.s. dim0 X = ξQ dimγ X - ξ^2 (dimγ X)^2 / 2 for bounded deterministic X
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, red:normalize, thm:1.4#proof-upper, thm:1.4#proof-lower
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#thm-1.4-proof@L1005-L1006 | setting
EDGE: red:normalize | source/paper.txt#thm-1.4-proof@L1005-L1006 | WLOG reduction stated at the start of Section 3
EDGE: thm:1.4#proof-upper | source/paper.txt#thm-1.4-proof@L1007-L1018 | upper bound for dim0 X
EDGE: thm:1.4#proof-lower | source/paper.txt#thm-1.4-proof@L1018-L1091 | lower bound for dim0 X
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Root thm:1.4.det / thm:1.4.indep (slice A) record DEPS on this assembly; the R2 product-space companion is a slice-A step. Theorem 1.4 is the equality of the two bounds.

NODE: def:Dn
KIND: definition
TITLE: Dyadic squares D_n of side 2^{-n} in [0,1]^2
STATEMENT_SOURCE: source/paper.txt#def-Dn@L1105-L1106
PROOF_SOURCE: -
CONTRACT_ID: C.def_Dn
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in N
SOURCE_QUANTIFIERS: n in N
SOURCE_CONCLUSION: D_n = set of 2^{-n} x 2^{-n} squares contained in [0,1]^2 with corners in 2^{-n} Z^2 (so #D_n = 4^n)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Closed squares (S2 §7); |S| denotes side length (L1101-L1102).

NODE: thm:1.8#bounds-monotone
KIND: step
TITLE: Monotonicity of the bounds in (1.14) and (1.15) (reduction input)
STATEMENT_SOURCE: source/paper.txt#thm-1.8-bounds-monotone@L1098-L1100
PROOF_SOURCE: source/paper.txt#thm-1.8-bounds-monotone@L1098-L1100
CONTRACT_ID: C.thm_1_8_bounds_monotone
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: gamma in (0,2); the right side of (1.14) as function of dim0 X and the left side of (1.15) as function of dimγ X
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the maps x -> x/(ξ(Q-sqrt(4-2x))) (continued by d_γ for x>=2-γ^2/2) and ell -> ξell(Q-ξell+sqrt(4-2Qξell+ξ^2ell^2)) (continued by 2 for ell>=2/(ξQ)) are nondecreasing and continuous
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#thm-1.8-bounds-monotone@L1098-L1100 | xi=γ/d_γ, Q: continuity at the threshold x=2-γ^2/2 uses (2-γ^2/2)/(ξ(Q-γ)) = d_γ
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-P5 (the reduction to X in [0,1]^2 needs monotonicity of both bounds; the paper does not state it).

NODE: thm:1.8#reduce-unit-square
KIND: step
TITLE: Reduction of Theorem 1.8 to U=C, normalized h, X in [0,1]^2
STATEMENT_SOURCE: source/paper.txt#thm-1.8-reduce-unit-square@L1095-L1103
PROOF_SOURCE: source/paper.txt#thm-1.8-reduce-unit-square@L1095-L1103
CONTRACT_ID: C.thm_1_8_reduce_unit_square
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Theorem 1.8 setting; X Borel (possibly depending on h)
SOURCE_QUANTIFIERS: a.s. over h, then all Borel X
SOURCE_CONCLUSION: it suffices to prove (1.14) and (1.15) a.s. for every Borel X ⊂ [0,1]^2 when h is a normalized whole-plane GFF; the good event involves only h
CONSTANT_SCOPE: the good event is X-free (built from countably many translates z_j + [0,1]^2, S2 3.1, P11)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, red:normalize, thm:1.8#bounds-monotone, ext:standard-hausdorff-measure
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#thm-1.8-reduce-unit-square@L1095-L1100 | Axioms III (Weyl) and IV (translation) for a countable family of translations
EDGE: red:normalize | source/paper.txt#thm-1.8-reduce-unit-square@L1095-L1096 | normalization of h (Weyl with random constants, S1-G1)
EDGE: thm:1.8#bounds-monotone | source/paper.txt#thm-1.8-reduce-unit-square@L1098-L1100 | dim(X) = sup_j dim(X_j) and monotone bounds give the claim for X from the claims for X_j
EDGE: ext:standard-hausdorff-measure | source/paper.txt#thm-1.8-reduce-unit-square@L1096-L1100 | countable stability of dimension for the pieces z_j+[0,1]^2
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-G4/P5 (the reduction with all quantifiers, a.s. for all j, translation Axiom for a countable family, h^{(j)} normalized on the same Omega).

NODE: lem:4.1#per-square
KIND: application
TITLE: Per-square probability bound (4.2) from DFG+19 Lemma 3.19
STATEMENT_SOURCE: source/paper.txt#lem-4.1-per-square@L1133-L1141
PROOF_SOURCE: source/paper.txt#lem-4.1-per-square@L1133-L1141
CONTRACT_ID: C.lem_4_1_per_square
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: s in (0,ξQ); n in N; S in D_n; r=1, K=[0,1]^2; c_r = r^{ξQ}; h normalized
SOURCE_QUANTIFIERS: s, then n, then S in D_n
SOURCE_CONCLUSION: P[sup_{u,v in S} D_h(u,v) > 2^{-sn}] <= 2^{-((ξQ-s)^2/(2ξ^2) - o_n(1)) n}   (4.2)
CONSTANT_SCOPE: o_n(1) depends on s and gamma only, uniform in S in D_n
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:dfg19-lem3.19, red:normalize, asm:setting, def:Dn
ROUTES: -
ROUTE_FOR: -
EDGE: ext:dfg19-lem3.19 | source/paper.txt#lem-4.1-per-square@L1133-L1134 | square version of Lemma 3.19 with r=1, K=[0,1]^2, centre of S in K, eps=2^{-n}
EDGE: red:normalize | source/paper.txt#lem-4.1-per-square@L1133-L1134 | c_1 e^{ξ h_1(0)} = 1 a.s., so the threshold is exactly 2^{-sn}
EDGE: asm:setting | source/paper.txt#lem-4.1-per-square@L1133-L1134 | c_r = r^{ξQ} for a strong gamma-LQG metric
EDGE: def:Dn | source/paper.txt#lem-4.1-per-square@L1133-L1133 | the squares S in D_n over which the bound is uniform
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-P7/G5 (DFG+19 gives the internal diameter in the open square centred at z; the source needs the global sup over the closed dyadic square; sup over closed equals sup over open by continuity, and D_h <= internal).

NODE: lem:4.1#markov-count
KIND: step
TITLE: Counting bound (4.1) by Markov's inequality
STATEMENT_SOURCE: source/paper.txt#lem-4.1-markov-count@L1144-L1144
PROOF_SOURCE: source/paper.txt#lem-4.1-markov-count@L1144-L1144
CONTRACT_ID: C.lem_4_1_markov_count
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: s in (0,ξQ); zeta in (0,1); n in N
SOURCE_QUANTIFIERS: s, zeta fixed; then n
SOURCE_CONCLUSION: with probability >= 1-O_n(2^{-αn}), #{S in D_n: sup D_h > 2^{-sn}} <= 2^{(2-(ξQ-s)^2/(2ξ^2)+zeta)n}
CONSTANT_SCOPE: alpha = alpha(s,zeta) > 0 (e.g. zeta/2) depending only on s, zeta, gamma
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.1#per-square, def:Dn
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.1#per-square | source/paper.txt#lem-4.1-markov-count@L1144-L1144 | E[count] <= 4^n 2^{-n(a-zeta/2)} from (4.2) summed over the 4^n squares
EDGE: def:Dn | source/paper.txt#lem-4.1-markov-count@L1144-L1144 | #D_n = 4^n
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Measurability of the bad event / count: S2-G6a (measurable hulls; events are outer-measure events in the base).

NODE: lem:4.1#empty
KIND: step
TITLE: Empty-set case of Lemma 4.1 for s < ξ(Q-2)
STATEMENT_SOURCE: source/paper.txt#lem-4.1-empty@L1129-L1131
PROOF_SOURCE: source/paper.txt#lem-4.1-empty@L1144-L1146
CONTRACT_ID: C.lem_4_1_empty
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: s in (0,ξ(Q-2))
SOURCE_QUANTIFIERS: s fixed; zeta chosen depending on s, gamma
SOURCE_CONCLUSION: there is alpha' = alpha'(s) > 0 with probability >= 1-O_n(2^{-alpha' n}) the set {S in D_n: sup D_h > 2^{-sn}} is empty
CONSTANT_SCOPE: alpha' depends on s and gamma only
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.1#markov-count, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.1#markov-count | source/paper.txt#lem-4.1-empty@L1144-L1146 | (4.1) with zeta small makes the bound 2^{(negative)n} < 1
EDGE: asm:setting | source/paper.txt#lem-4.1-empty@L1145-L1146 | (ξQ-s)^2 > 4ξ^2 iff s < ξ(Q-2), so 2-(ξQ-s)^2/(2ξ^2) < 0
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2-P10: s_0 = ξ(Q-2)-zeta must be positive, i.e. zeta < ξ(Q-2); consumer-side.

NODE: lem:4.1
KIND: lemma
TITLE: Lemma 4.1: number of dyadic squares with large quantum diameter
STATEMENT_SOURCE: source/paper.txt#lem-4.1@L1116-L1131
PROOF_SOURCE: source/paper.txt#lem-4.1@L1133-L1146
CONTRACT_ID: C.lem_4_1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: s in (0,ξQ); zeta in (0,1); h normalized whole-plane GFF (WLOG)
SOURCE_QUANTIFIERS: s, zeta, then alpha=alpha(s,zeta), then n in N
SOURCE_CONCLUSION: with probability >= 1-O_n(2^{-alpha n}): #{S in D_n: sup_{u,v in S} D_h(u,v) > 2^{-sn}} <= 2^{(2-(ξQ-s)^2/(2ξ^2)+zeta)n}; if s<ξ(Q-2) then with probability >= 1-O_n(2^{-alpha' n}) the set is empty
CONSTANT_SCOPE: alpha=alpha(s,zeta), alpha'=alpha'(s)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, red:normalize, def:Dn, lem:4.1#markov-count, lem:4.1#empty
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#lem-4.1@L1116-L1131 | setting
EDGE: red:normalize | source/paper.txt#lem-4.1@L1095-L1096 | normalized h
EDGE: def:Dn | source/paper.txt#lem-4.1@L1116-L1117 | the squares counted
EDGE: lem:4.1#markov-count | source/paper.txt#lem-4.1@L1144-L1144 | (4.1)
EDGE: lem:4.1#empty | source/paper.txt#lem-4.1@L1144-L1146 | the last statement
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The consumer uses it also at s=ξQ (trivial case 4^n <= 2^{(2+zeta)n}, S2-P9).

NODE: thm:1.8.quantum#partition
KIND: step
TITLE: Parameter partition (4.3) and classes D_{n,k} (4.4), (4.5)
STATEMENT_SOURCE: source/paper.txt#thm-1.8.quantum-partition@L1148-L1166
PROOF_SOURCE: source/paper.txt#thm-1.8.quantum-partition@L1148-L1166
CONTRACT_ID: C.thm_1_8_quantum_partition
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: zeta in (0,1) small; s_0=ξ(Q-2)-zeta < ... < s_K=ξQ with mesh <= zeta
SOURCE_QUANTIFIERS: zeta fixed; s_k depend only on zeta; n in N, k=1..K+1
SOURCE_CONCLUSION: D_{n,k} = {S in D_n: sup D_h in [2^{-s_k n}, 2^{-s_{k-1} n}]} for k=1..K, D_{n,K+1} = {sup D_h < 2^{-s_K n}}
CONSTANT_SCOPE: K and s_k depend only on zeta (and gamma)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:Dn, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: def:Dn | source/paper.txt#thm-1.8.quantum-partition@L1156-L1157 | classes partition the squares of D_n
EDGE: asm:setting | source/paper.txt#thm-1.8.quantum-partition@L1148-L1155 | ξ,Q for the partition endpoints
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2-P10: need zeta < ξ(Q-2) (s_0>0); T6: k(x) in [1,K].

NODE: thm:1.8.quantum#bc-closure
KIND: step
TITLE: Event (4.6) and Borel-Cantelli over n
STATEMENT_SOURCE: source/paper.txt#thm-1.8.quantum-bc-closure@L1168-L1178
PROOF_SOURCE: source/paper.txt#thm-1.8.quantum-bc-closure@L1168-L1178
CONTRACT_ID: C.thm_1_8_quantum_bc_closure
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: partition of (4.3); zeta=1/j
SOURCE_QUANTIFIERS: zeta in {1/j}; then n >= n_1(omega)
SOURCE_CONCLUSION: a.s. there is n_1(omega) such that for all n >= n_1: ∪_k D_{n,k}=D_n and #D_{n,k} <= 2^{(2-(ξQ-s_k)^2/(2ξ^2)+zeta)n} for k=1..K
CONSTANT_SCOPE: the good event is X-free; n_1 depends on omega, zeta
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.1, thm:1.8.quantum#partition, ext:standard-borel-cantelli
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.1 | source/paper.txt#thm-1.8.quantum-bc-closure@L1168-L1170 | applied at each s_k (k=1..K) for the counts and, via the empty case at s_0<ξ(Q-2), for the union claim
EDGE: thm:1.8.quantum#partition | source/paper.txt#thm-1.8.quantum-bc-closure@L1156-L1170 | classes whose sizes are bounded
EDGE: ext:standard-borel-cantelli | source/paper.txt#thm-1.8.quantum-bc-closure@L1177-L1178 | failure probabilities 2^{-alpha n} summable, so (4.6) holds for large n
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-P8 (strict versus closed class boundaries), S2-P9 (s_K=ξQ outside Lemma 4.1: trivial case), S2-P11 (zeta ranges over {1/j} so the a.s. event does not depend on X, x, ell).

NODE: thm:1.8.quantum#dgamma-branch
KIND: step
TITLE: Branch dim0 X >= 2-γ^2/2: the bound d_γ
STATEMENT_SOURCE: source/paper.txt#thm-1.8.quantum-dgamma-branch@L1179-L1181
PROOF_SOURCE: source/paper.txt#thm-1.8.quantum-dgamma-branch@L1179-L1181
CONTRACT_ID: C.thm_1_8_quantum_dgamma_branch
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X ⊂ [0,1]^2 Borel (possibly random); dim0 X >= 2-γ^2/2
SOURCE_QUANTIFIERS: a.s. over h, all X
SOURCE_CONCLUSION: a.s. dimγ X <= d_γ, so (1.14) holds in the second branch; hence one may assume dim0 X < 2-γ^2/2
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.4#lower-dgamma-bound, ext:standard-hausdorff-measure
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.4#lower-dgamma-bound | source/paper.txt#thm-1.8.quantum-dgamma-branch@L1179-L1181 | dimγ [0,1]^2 <= d_γ a.s. (AUTO-11 edge from Theorem 1.4 lower half)
EDGE: ext:standard-hausdorff-measure | source/paper.txt#thm-1.8.quantum-dgamma-branch@L1179-L1181 | dimγ X <= dimγ [0,1]^2 for X ⊂ [0,1]^2
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-P6/Q2 (the source says only 'the right side of (1.14) equals d_γ'; the needed bound dimγ X <= d_γ is not proved in Section 4).

NODE: thm:1.8.quantum#choose-x-ell
KIND: step
TITLE: Choice of x and ell (4.7)
STATEMENT_SOURCE: source/paper.txt#thm-1.8.quantum-choose-x-ell@L1182-L1188
PROOF_SOURCE: source/paper.txt#thm-1.8.quantum-choose-x-ell@L1182-L1188
CONTRACT_ID: C.thm_1_8_quantum_choose_x_ell
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: dim0 X < 2-γ^2/2; x in (dim0 X, 2-γ^2/2); ell > x/(ξ(Q-sqrt(4-2x)))
SOURCE_QUANTIFIERS: x then ell, both after X (X may depend on h); zeta later chosen depending on x, ell
SOURCE_CONCLUSION: it suffices to show dimγ X <= ell for each such pair, since x -> dim0 X and ell -> x/(ξ(Q-sqrt(4-2x))) is continuous on [0,2-γ^2/2)
CONSTANT_SCOPE: zeta threshold depends on x, ell, gamma (S2-T5)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.8.quantum#dgamma-branch, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.8.quantum#dgamma-branch | source/paper.txt#thm-1.8.quantum-choose-x-ell@L1179-L1182 | WLOG dim0 X<2-γ^2/2
EDGE: asm:setting | source/paper.txt#thm-1.8.quantum-choose-x-ell@L1182-L1186 | ξ, Q, γ in (4.7)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2 4.1: sqrt(4-2x) in (γ,2] for x in (0,2-γ^2/2); the argument stops exactly at the threshold (equality ℓξ = sqrt(4-2x)).

NODE: thm:1.8.quantum#dyadic-cover
KIND: step
TITLE: Dyadic cover S(n_0) with sum |S|^x <= 1 (4.8)
STATEMENT_SOURCE: source/paper.txt#thm-1.8.quantum-dyadic-cover@L1189-L1196
PROOF_SOURCE: source/paper.txt#thm-1.8.quantum-dyadic-cover@L1189-L1196
CONTRACT_ID: C.thm_1_8_quantum_dyadic_cover
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X ⊂ [0,1]^2 Borel; x > dim0 X; n_0 in N
SOURCE_QUANTIFIERS: x, n_0 fixed; cover chosen from X, x, n_0 only
SOURCE_CONCLUSION: a countable set S=S(n_0) of dyadic squares in [0,1]^2 with X ⊂ ∪_{S in S} S, sum_{S in S} |S|^x <= 1, max |S| <= 2^{-n_0}
CONSTANT_SCOPE: S depends on X, x, n_0 only
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: aux:ballcontent, def:Dn, ext:standard-hausdorff-measure
ROUTES: -
ROUTE_FOR: -
EDGE: aux:ballcontent | source/paper.txt#thm-1.8.quantum-dyadic-cover@L1189-L1191 | dim0 X < x gives covers with small sum of diameters^x
EDGE: def:Dn | source/paper.txt#thm-1.8.quantum-dyadic-cover@L1189-L1191 | the squares are dyadic squares of D_n, n >= n_0
EDGE: ext:standard-hausdorff-measure | source/paper.txt#thm-1.8.quantum-dyadic-cover@L1189-L1191 | Hausdorff content of dimension x is zero
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-G7 (a set of diameter d lies in at most 4 dyadic squares of side in [d,2d), giving sum |S|^x <= 4·2^x sum d^x; degenerate d=0 and squares inside [0,1]^2 need handling).

NODE: thm:1.8.quantum#count-bound
KIND: step
TITLE: Count bound #(S ∩ D_n) <= 2^{xn} (4.10)
STATEMENT_SOURCE: source/paper.txt#thm-1.8.quantum-count-bound@L1205-L1207
PROOF_SOURCE: source/paper.txt#thm-1.8.quantum-count-bound@L1205-L1207
CONTRACT_ID: C.thm_1_8_quantum_count_bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: S=S(n_0) with sum |S|^x <= 1 (S a set of distinct squares)
SOURCE_QUANTIFIERS: n >= n_0
SOURCE_CONCLUSION: #(S ∩ D_n) <= 2^{xn} for all n >= n_0   (4.10)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.8.quantum#dyadic-cover, def:Dn
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.8.quantum#dyadic-cover | source/paper.txt#thm-1.8.quantum-count-bound@L1205-L1206 | sum_{n>=n_0} 2^{-xn} #(S ∩ D_n) <= 1
EDGE: def:Dn | source/paper.txt#thm-1.8.quantum-count-bound@L1205-L1207 | abs(S)=2^{-n} for S in D_n
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: thm:1.8.quantum#worst-case
KIND: step
TITLE: Rearrangement: worst case is the 2^{xn} squares of largest D_h-diameter
STATEMENT_SOURCE: source/paper.txt#thm-1.8.quantum-worst-case@L1208-L1209
PROOF_SOURCE: source/paper.txt#thm-1.8.quantum-worst-case@L1208-L1209
CONTRACT_ID: C.thm_1_8_quantum_worst_case
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (4.10) holds; n >= n_0
SOURCE_QUANTIFIERS: n >= n_0
SOURCE_CONCLUSION: sum_{S in S ∩ D_n} (sup_S D_h)^ell <= sum of the ell-th powers of the floor(2^{xn}) largest D_h-diameters among squares of D_n
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.8.quantum#count-bound
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.8.quantum#count-bound | source/paper.txt#thm-1.8.quantum-worst-case@L1208-L1209 | (4.10) bounds the number of squares of S in D_n
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: thm:1.8.quantum#class-sum
KIND: step
TITLE: Class-wise bound (4.11)-(4.12) for the largest squares
STATEMENT_SOURCE: source/paper.txt#thm-1.8.quantum-class-sum@L1210-L1226
PROOF_SOURCE: source/paper.txt#thm-1.8.quantum-class-sum@L1210-L1226
CONTRACT_ID: C.thm_1_8_quantum_class_sum
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (4.6) holds for n >= n_0; k(x) smallest index with 2-(ξQ-s_k)^2/(2ξ^2)+zeta > x; ell>0
SOURCE_QUANTIFIERS: n >= n_0; zeta small depending on x
SOURCE_CONCLUSION: sum over the largest floor(2^{xn}) squares of (sup D_h)^ell <= C_zeta 2^{(max over classes of (e_k - ell s_{k-1}) or (x - ell s_{k(x)-1}))n}; with k(x) the smallest index, s_{k(x)} = ξ(Q-sqrt(4-2x)) + o_zeta(1)
CONSTANT_SCOPE: o_zeta(1) depends on zeta, gamma, x, ell (S2-T5); constants depend on zeta
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.8.quantum#worst-case, thm:1.8.quantum#bc-closure, thm:1.8.quantum#partition
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.8.quantum#worst-case | source/paper.txt#thm-1.8.quantum-class-sum@L1217-L1218 | the top squares are the ones summed
EDGE: thm:1.8.quantum#bc-closure | source/paper.txt#thm-1.8.quantum-class-sum@L1218-L1219 | class counts #D_{n,k} from (4.6) for k<k(x)
EDGE: thm:1.8.quantum#partition | source/paper.txt#thm-1.8.quantum-class-sum@L1211-L1218 | classes and diameter bounds 2^{-ell s_{k-1} n}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-F1 (AUTO-8): the claim that the top 2^{xn} squares lie in classes k <= k(x) is false from upper bounds on class sizes; repair: sum_{k<k(x)} 2^{(e_k-ell s_{k-1})n} + 2^{(x-ell s_{k(x)-1})n} using the total count 2^{xn} and s_{k(x)-1} >= s_{k(x)}-zeta (cost ell*zeta). Also class D_{n,K+1}. Source typo: (4.12) uses -ℓs_{k-1} in the first sum.

NODE: thm:1.8.quantum#dominant-term
KIND: step
TITLE: Dominant term and exponent (4.13)
STATEMENT_SOURCE: source/paper.txt#thm-1.8.quantum-dominant-term@L1229-L1247
PROOF_SOURCE: source/paper.txt#thm-1.8.quantum-dominant-term@L1229-L1247
CONTRACT_ID: C.thm_1_8_quantum_dominant_term
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: x<2-γ^2/2; ell > x/(ξ(Q-sqrt(4-2x))) close to the bound; zeta small depending on x, ell
SOURCE_QUANTIFIERS: x, ell fixed; zeta chosen small afterwards
SOURCE_CONCLUSION: f(s)=2-(ξQ-s)^2/(2ξ^2)-ell s has unique max at s*=ξ(Q-ellξ) and is increasing below; xi(Q-sqrt(4-2x)) < s* for ell near (4.7); so s_{k(x)} < s* and sum_{S in S ∩ D_n} (sup D_h)^ell <= 2^{(x-ell ξ(Q-sqrt(4-2x))+o_zeta(1))n}   (4.13)
CONSTANT_SCOPE: o_zeta(1) depends on zeta, gamma, x, ell
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.8.quantum#class-sum, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.8.quantum#class-sum | source/paper.txt#thm-1.8.quantum-dominant-term@L1239-L1246 | (4.12) bounded by constant times the k(x) summand, then (4.11)
EDGE: asm:setting | source/paper.txt#thm-1.8.quantum-dominant-term@L1229-L1239 | Q^2-4=(2/γ-γ/2)^2 so Q-sqrt(Q^2-4)=γ; roots of a^2-2Qa+4 are γ and 4/γ
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Real-analysis lemma G12: a=sqrt(4-2x) in (γ,2] implies a^2-2Qa+4<0 so a<ellξ-type bound holds for ell close to (4.7); at x=2-γ^2/2 there is equality (no room).

NODE: thm:1.8.quantum#sum-over-n
KIND: step
TITLE: Summation over n >= n_0: (4.14) and the claim (4.9)
STATEMENT_SOURCE: source/paper.txt#thm-1.8.quantum-sum-over-n@L1249-L1258
PROOF_SOURCE: source/paper.txt#thm-1.8.quantum-sum-over-n@L1249-L1258
CONTRACT_ID: C.thm_1_8_quantum_sum_over_n
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (4.13); exponent x-ellξ(Q-sqrt(4-2x))+o_zeta(1) < 0 for zeta small by (4.7)
SOURCE_QUANTIFIERS: zeta small; n_0 -> infinity
SOURCE_CONCLUSION: sum_{S in S} (sup_{u,v in S} D_h(u,v))^ell <= sum_{n>=n_0} 2^{(negative)n} -> 0 as n_0 -> infinity   (4.9)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.8.quantum#dominant-term
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.8.quantum#dominant-term | source/paper.txt#thm-1.8.quantum-sum-over-n@L1249-L1252 | (4.13) summed over n >= n_0, negativity from (4.7)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: thm:1.8.quantum#cover-to-dimension
KIND: step
TITLE: From (4.9) to dimγ X <= ell (carrier change)
STATEMENT_SOURCE: source/paper.txt#thm-1.8.quantum-cover-to-dimension@L1197-L1203
PROOF_SOURCE: source/paper.txt#thm-1.8.quantum-cover-to-dimension@L1258-L1258
CONTRACT_ID: C.thm_1_8_quantum_cover_to_dimension
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (4.9): sums over S(n_0) of (sup D_h)^ell tend to 0; S(n_0) covers X with max |S| <= 2^{-n_0}
SOURCE_QUANTIFIERS: ell fixed; n_0 -> infinity
SOURCE_CONCLUSION: dimγ X <= ell (the D_h-Hausdorff measure of dimension ell of X vanishes)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.8.quantum#sum-over-n, thm:1.8.quantum#dyadic-cover, aux:ballcontent, ext:standard-hausdorff-measure
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.8.quantum#sum-over-n | source/paper.txt#thm-1.8.quantum-cover-to-dimension@L1258-L1258 | (4.9)
EDGE: thm:1.8.quantum#dyadic-cover | source/paper.txt#thm-1.8.quantum-cover-to-dimension@L1189-L1196 | the squares of S(n_0) cover X
EDGE: aux:ballcontent | source/paper.txt#thm-1.8.quantum-cover-to-dimension@L1199-L1203 | dimγ via covers by sets of small D_h-diameter (dimH = content dimension)
EDGE: ext:standard-hausdorff-measure | source/paper.txt#thm-1.8.quantum-cover-to-dimension@L1199-L1203 | max D_h diameter <= (sum)^{1/ell} -> 0 so H^ell_{D_h}(X)=0
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2 4.1 conclusion: Euclid-square cover to D_h-diameters.

NODE: thm:1.8.quantum#limit-x-ell
KIND: step
TITLE: Limits x -> dim0 X, ell -> bound: (1.14) in the first branch
STATEMENT_SOURCE: source/paper.txt#thm-1.8.quantum-limit-x-ell@L1187-L1188
PROOF_SOURCE: source/paper.txt#thm-1.8.quantum-limit-x-ell@L1187-L1188
CONTRACT_ID: C.thm_1_8_quantum_limit_x_ell
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: dimγ X <= ell holds for every admissible (x, ell)
SOURCE_QUANTIFIERS: x, ell varied after the a.s. event is fixed (event X-free)
SOURCE_CONCLUSION: dimγ X <= dim0 X/(ξ(Q-sqrt(4-2 dim0 X))) for dim0 X < 2-γ^2/2
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.8.quantum#cover-to-dimension, thm:1.8.quantum#choose-x-ell
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.8.quantum#cover-to-dimension | source/paper.txt#thm-1.8.quantum-limit-x-ell@L1187-L1188 | dimγ X <= ell for all admissible ell, x
EDGE: thm:1.8.quantum#choose-x-ell | source/paper.txt#thm-1.8.quantum-limit-x-ell@L1187-L1188 | continuity of x/(ξ(Q-sqrt(4-2x))) lets x, ell approach the infimum
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: thm:1.8.quantum#proof
KIND: step
TITLE: Assembly of the proof of (1.14)
STATEMENT_SOURCE: source/paper.txt#thm-1.8.quantum-proof@L1148-L1148
PROOF_SOURCE: source/paper.txt#thm-1.8.quantum-proof@L1148-L1259
CONTRACT_ID: C.thm_1_8_quantum_proof
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: as in Theorem 1.8 (1.14); X Borel, possibly random
SOURCE_QUANTIFIERS: a.s., for all Borel X
SOURCE_CONCLUSION: a.s. for every Borel X: dimγ X <= dim0 X/(ξ(Q-sqrt(4-2 dim0 X))) if dim0 X<2-γ^2/2, and <= d_γ otherwise
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, red:normalize, thm:1.8#reduce-unit-square, thm:1.8.quantum#bc-closure, thm:1.8.quantum#dgamma-branch, thm:1.8.quantum#limit-x-ell
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#thm-1.8.quantum-proof@L1095-L1096 | setting
EDGE: red:normalize | source/paper.txt#thm-1.8.quantum-proof@L1095-L1096 | normalization
EDGE: thm:1.8#reduce-unit-square | source/paper.txt#thm-1.8.quantum-proof@L1095-L1103 | WLOG X ⊂ [0,1]^2
EDGE: thm:1.8.quantum#bc-closure | source/paper.txt#thm-1.8.quantum-proof@L1168-L1178 | a.s. event (4.6), purely deterministic afterwards
EDGE: thm:1.8.quantum#dgamma-branch | source/paper.txt#thm-1.8.quantum-proof@L1179-L1181 | second branch
EDGE: thm:1.8.quantum#limit-x-ell | source/paper.txt#thm-1.8.quantum-proof@L1187-L1188 | first branch, final limit (Steps 2-4)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Root thm:1.8.quantum (slice A) records DEPS on this assembly.

NODE: def:Rm
KIND: definition
TITLE: Random dyadic collection R_m (4.15)
STATEMENT_SOURCE: source/paper.txt#def-Rm@L1279-L1284
PROOF_SOURCE: -
CONTRACT_ID: C.def_Rm
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m in N; S' denotes the dyadic parent of S (unique dyadic square of side 2|S| containing S)
SOURCE_QUANTIFIERS: m in N; random (depends on h)
SOURCE_CONCLUSION: R_m = {S dyadic square in [0,1]^2 : D_h(S, ∂B_{|S|}(S)) <= 2^{-m} and D_h(S', ∂B_{|S'|}(S')) > 2^{-m}}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#def-Rm@L1279-L1284 | D_h and Euclidean neighbourhoods B_r(S)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Defined as a Set of squares, not as a partition (AUTO-9). B_r(S) is the open Euclidean r-neighbourhood; for S=[0,1]^2 the parent [0,2]^2 is not inside [0,1]^2 (S2 4.2).

NODE: def:Rm#covering
KIND: step
TITLE: Covering of [0,1]^2 by R_m (the 'tiling' claim)
STATEMENT_SOURCE: source/paper.txt#def-Rm-covering@L1285-L1286
PROOF_SOURCE: source/paper.txt#def-Rm-covering@L1285-L1286
CONTRACT_ID: C.def_Rm_covering
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m >= m_1(omega)
SOURCE_QUANTIFIERS: a.s. over h; m_1 depends on omega
SOURCE_CONCLUSION: for m >= m_1(omega) the squares of R_m cover [0,1]^2 (the claim that they intersect only along boundaries is not used)
CONSTANT_SCOPE: m_1(omega) random
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:Rm, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: def:Rm | source/paper.txt#def-Rm-covering@L1285-L1286 | the definition (4.15)
EDGE: asm:setting | source/paper.txt#def-Rm-covering@L1285-L1286 | D_h is a continuous length metric: D_h(S,∂B_{abs(S)}(S)) -> 0 uniformly as abs(S) -> 0 and D_h([0,1]^2,∂B_1([0,1]^2))>0
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-F2 (AUTO-9): 'R_m is a tiling' does not follow from (4.15) (f(S)=D_h(S,∂B_{|S|}(S)) is not monotone along dyadic chains) and is not used. Covering needs m_1(omega) (S2-P12: root square [0,1]^2).

NODE: lem:4.2#boundary-distance
KIND: step
TITLE: D_h(S', C \ B_{|S'|}(S')) = D_h(S', ∂B_{|S'|}(S'))
STATEMENT_SOURCE: source/paper.txt#lem-4.2-boundary-distance@L1289-L1291
PROOF_SOURCE: source/paper.txt#lem-4.2-boundary-distance@L1289-L1291
CONTRACT_ID: C.lem_4_2_boundary_distance
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: S' a dyadic square; D_h a length metric
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: D_h(S', C \ B_{|S'|}(S')) = D_h(S', ∂B_{|S'|}(S'))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#lem-4.2-boundary-distance@L1289-L1291 | D_h is a length metric (Axiom I): a path from S' to the complement hits the frontier
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-G8 (equality asserted without argument; first-hit argument using the length property).

NODE: lem:4.2
KIND: lemma
TITLE: Lemma 4.2: sets of small D_h-diameter meeting S in R_m lie in B_{4|S|}(S)
STATEMENT_SOURCE: source/paper.txt#lem-4.2@L1287-L1288
PROOF_SOURCE: source/paper.txt#lem-4.2@L1289-L1292
CONTRACT_ID: C.lem_4_2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: S in R_m; A ⊂ C with sup_{u,v in A} D_h(u,v) <= 2^{-m}; A ∩ S nonempty
SOURCE_QUANTIFIERS: m, S, A
SOURCE_CONCLUSION: A ⊂ B_{4|S|}(S)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:Rm, lem:4.2#boundary-distance, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: def:Rm | source/paper.txt#lem-4.2@L1289-L1292 | S in R_m gives D_h(S',∂B_{abs(S')}(S')) > 2^{-m}
EDGE: lem:4.2#boundary-distance | source/paper.txt#lem-4.2@L1289-L1291 | D_h(S', C\B(S')) = D_h(S',∂B(S')) > 2^{-m}, so A ⊂ B_{abs(S')}(S')
EDGE: asm:setting | source/paper.txt#lem-4.2@L1289-L1292 | D_h metric/diameter
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Geometry B_{|S'|}(S') ⊂ B_{4|S|}(S) (2+sqrt2<4) is elementary and not a node (S2 4.2).

NODE: lem:4.3#prob-all-scales
KIND: step
TITLE: Probability bound (4.17) for all scales n <= tm
STATEMENT_SOURCE: source/paper.txt#lem-4.3-prob-all-scales@L1304-L1313
PROOF_SOURCE: source/paper.txt#lem-4.3-prob-all-scales@L1304-L1313
CONTRACT_ID: C.lem_4_3_prob_all_scales
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: t in (0,1/(ξQ)); m in N; n in {0,...,floor(tm)}; S in D_n
SOURCE_QUANTIFIERS: t, then m, n, S
SOURCE_CONCLUSION: P[S in R_m] <= P[D_h(S,∂B_{|S|}(S)) <= 2^{-m}] <= 2^{-m((1-tξQ)^2/(2ξ^2 t)+o_m(1))}   (4.17)
CONSTANT_SCOPE: o_m(1) depends on t and gamma only, uniform in n <= tm and S in D_n
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, red:normalize, def:Rm, def:Dn
ROUTES: lem:4.3#route-paper, lem:4.3#route-direct
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#lem-4.3-prob-all-scales@L1304-L1313 | setting; c_r=r^{ξQ}
EDGE: red:normalize | source/paper.txt#lem-4.3-prob-all-scales@L1304-L1313 | normalized h
EDGE: def:Rm | source/paper.txt#lem-4.3-prob-all-scales@L1309-L1309 | S in R_m implies D_h(S,∂B_{abs(S)}(S)) <= 2^{-m} (first inequality)
EDGE: def:Dn | source/paper.txt#lem-4.3-prob-all-scales@L1304-L1305 | S in D_n
EDGE: lem:4.3#route-paper | source/paper.txt#lem-4.3-prob-all-scales@L1304-L1313 | alternative route to the per-scale estimate (4.17); one route suffices
EDGE: lem:4.3#route-direct | source/paper.txt#lem-4.3-prob-all-scales@L1304-L1313 | alternative route to the per-scale estimate (4.17); one route suffices
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The first inequality in (4.17) is immediate from (4.15). The second is proved by one of the two routes (AUTO-12): the paper's route (route-paper) or the direct route (route-direct).

NODE: lem:4.3#route-paper
KIND: route
TITLE: Paper's route: DFG+19 Lemma 3.21 plus Axiom IV extension
STATEMENT_SOURCE: source/paper.txt#lem-4.3-route-paper@L1304-L1313
PROOF_SOURCE: source/paper.txt#lem-4.3-route-paper@L1304-L1313
CONTRACT_ID: C.lem_4_3_route_paper
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: as prob-all-scales
SOURCE_QUANTIFIERS: as prob-all-scales
SOURCE_CONCLUSION: (4.17) at all scales n<=tm, by 'the same proof as DFG+19 Lemma 3.21' at n=floor(tm) and 'easily seen' for smaller n
CONSTANT_SCOPE: as prob-all-scales
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.3#paper-axiomIV-extension
ROUTES: -
ROUTE_FOR: lem:4.3#prob-all-scales
EDGE: lem:4.3#paper-axiomIV-extension | source/paper.txt#lem-4.3-route-paper@L1313-L1313 | extension of (4.17) from n=floor(tm) to all n<=tm
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-G6 (the literal route hides a substantial gap; see its steps). The paper's own route per the spec; kept beside route-direct.

NODE: lem:4.3#paper-apply-lem3.21
KIND: application
TITLE: Application of DFG+19 Lemma 3.21 at scale n=floor(tm), s=1/t
STATEMENT_SOURCE: source/paper.txt#lem-4.3-paper-apply-lem3.21@L1304-L1312
PROOF_SOURCE: source/paper.txt#lem-4.3-paper-apply-lem3.21@L1304-L1312
CONTRACT_ID: C.lem_4_3_paper_apply_lem3_21
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: t in (0,1/(ξQ)); r=1; eps=2^{-floor(tm)}; s=1/t > ξQ; S in D_{floor(tm)}
SOURCE_QUANTIFIERS: t, m; S
SOURCE_CONCLUSION: P[D_h(S,∂B_{|S|}(S)) <= 2^{-m}] <= 2^{-m((1-tξQ)^2/(2ξ^2 t)+o_m(1))}   (4.17) for S in D_{floor(tm)}
CONSTANT_SCOPE: o_m(1) depends on t, gamma
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:dfg19-lem3.21, red:normalize, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: ext:dfg19-lem3.21 | source/paper.txt#lem-4.3-paper-apply-lem3.21@L1304-L1305 | Lemma 3.21 with r=1, eps=2^{-floor(tm)}, s=1/t: eps^s = 2^{-floor(tm)/t} >= 2^{-m}, exponent (s-ξQ)^2/(2ξ^2) at eps gives m(1-tξQ)^2/(2ξ^2 t)
EDGE: red:normalize | source/paper.txt#lem-4.3-paper-apply-lem3.21@L1304-L1305 | c_1 e^{ξ h_1(0)} = 1
EDGE: asm:setting | source/paper.txt#lem-4.3-paper-apply-lem3.21@L1304-L1305 | c_r = r^{ξQ}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-G6 (Lemma 3.21 is for balls B_{eps r}(z) and ∂B_{2 eps r}(z), not for a square S and ∂B_{|S|}(S); strict vs weak inequality; eps<eps_0 only for m large).

NODE: lem:4.3#paper-axiomIV-extension
KIND: step
TITLE: Extension of (4.17) to all n <= tm by Axiom IV
STATEMENT_SOURCE: source/paper.txt#lem-4.3-paper-axiomIV-extension@L1313-L1313
PROOF_SOURCE: source/paper.txt#lem-4.3-paper-axiomIV-extension@L1313-L1313
CONTRACT_ID: C.lem_4_3_paper_axiomIV_extension
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in {0,...,floor(tm)}; S in D_n
SOURCE_QUANTIFIERS: t, m, n, S
SOURCE_CONCLUSION: (4.17) holds for S in D_n, n in [0,tm] ∩ Z
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.3#paper-apply-lem3.21, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.3#paper-apply-lem3.21 | source/paper.txt#lem-4.3-paper-axiomIV-extension@L1313-L1313 | (4.17) at n=floor(tm) is the input
EDGE: asm:setting | source/paper.txt#lem-4.3-paper-axiomIV-extension@L1313-L1313 | Axiom IV (translation and scaling) to move S to the origin
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-G6 (the claim is asserted as 'easily seen'; the fixed-s monotone inclusion gives only 2^{-n c} with c=(1/t-ξQ)^2/(2ξ^2), which fails exactly for t <= 1/(ξ(Q+2)), the range used for the empty case).

NODE: lem:4.3#direct-geometry
KIND: step
TITLE: Geometry: D_h(S,∂B_{|S|}(S)) >= D_h(closedBall(z,3|S|/4), sphere(z,3|S|/2); ball(z,2|S|))
STATEMENT_SOURCE: source/paper.txt#lem-4.3-direct-geometry@L1304-L1312
PROOF_SOURCE: review/source-audit/S2.md#g6@L159-L160
CONTRACT_ID: C.lem_4_3_direct_geometry
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: S a dyadic square with centre z, side s=|S|; D_h a length metric
SOURCE_QUANTIFIERS: S
SOURCE_CONCLUSION: D_h(S,∂B_s(S)) >= D_h(closedBall(z,3s/4), sphere(z,3s/2); ball(z,2s)) (internal distance in ball(z,2s)) by path truncation
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#lem-4.3-direct-geometry@L1304-L1312 | D_h length metric (Axiom I): a path from S to ∂B_s(S) hits sphere(z,3s/2) while inside ball(z,3s/2) ⊂ ball(z,2s)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Adopted repair AUTO-12; route-direct only (S2 G9 ≈ 80 lines). Locator is the S2 audit §4.3, not the source.

NODE: lem:4.3#direct-gaussian-tail
KIND: step
TITLE: Gaussian tail for h_{2^{-n}}(z) - h_1(0) uniformly in z in [0,1]^2
STATEMENT_SOURCE: source/paper.txt#lem-4.3-direct-gaussian-tail@L1304-L1312
PROOF_SOURCE: review/source-audit/S2.md#g6@L159-L160
CONTRACT_ID: C.lem_4_3_direct_gaussian_tail
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n>=0; z in [0,1]^2; h normalized
SOURCE_QUANTIFIERS: n, z
SOURCE_CONCLUSION: P[A^{-1} 2^{-nξQ} e^{ξ h_{2^{-n}}(z)} <= 2^{-m}] <= exp(-(m-nξQ-o(m))^2 log2/(2ξ^2 n)) with Var(h_{2^{-n}}(z)-h_1(0)) = n log 2 + O(1) uniformly in z in [0,1]^2
CONSTANT_SCOPE: O(1) and o(m) uniform in n<=tm, z in [0,1]^2
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: red:normalize, asm:setting, ext:standard-gaussian-tail
ROUTES: -
ROUTE_FOR: -
EDGE: red:normalize | source/paper.txt#lem-4.3-direct-gaussian-tail@L1304-L1312 | h_1(0)=0 a.s., so the Gaussian is h_{2^{-n}}(z)-h_1(0)
EDGE: asm:setting | source/paper.txt#lem-4.3-direct-gaussian-tail@L1304-L1312 | variance of circle-average increments from the whole-plane GFF covariance
EDGE: ext:standard-gaussian-tail | source/paper.txt#lem-4.3-direct-gaussian-tail@L1304-L1312 | Gaussian upper tail bound
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Adopted repair AUTO-12 (S2 §4.3, G6). Uniformity in z over [0,1]^2 is G2.

NODE: lem:4.3#direct-combine
KIND: step
TITLE: Prop 3.1 at every centre combined with the Gaussian tail: P[S in R_m] <= 2^{-g(n)+o(m)}
STATEMENT_SOURCE: source/paper.txt#lem-4.3-direct-combine@L1304-L1313
PROOF_SOURCE: review/source-audit/S2.md#g6@L159-L160
CONTRACT_ID: C.lem_4_3_direct_combine
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: t in (0,1/(ξQ)); n<=tm; S in D_n; g(n)=(m-nξQ)^2/(2ξ^2 n)
SOURCE_QUANTIFIERS: t, m, n, S
SOURCE_CONCLUSION: P[D_h(S,∂B_{|S|}(S)) <= 2^{-m}] <= 2^{-(g(n)-o(m))} and g is decreasing in n, so for n<=tm this is <= 2^{-m((1-tξQ)^2/(2ξ^2 t)+o_m(1))}
CONSTANT_SCOPE: o(m) depends on t, gamma only
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:dfg19-prop3.1, lem:4.3#direct-geometry, lem:4.3#direct-gaussian-tail, asm:setting, red:normalize
ROUTES: -
ROUTE_FOR: -
EDGE: ext:dfg19-prop3.1 | source/paper.txt#lem-4.3-direct-combine@L1304-L1313 | Prop 3.1 for closedBall(z,3abs(S)/4) and sphere(z,3abs(S)/2) in ball(z,2abs(S)) at scale 2^{-n}, A=2^{eta m}, constants uniform in z, n
EDGE: lem:4.3#direct-geometry | source/paper.txt#lem-4.3-direct-combine@L1304-L1312 | lower bound of D_h(S,∂B_{abs(S)}(S)) by an internal two-set distance
EDGE: lem:4.3#direct-gaussian-tail | source/paper.txt#lem-4.3-direct-combine@L1304-L1312 | Gaussian tail of the scale factor c_{2^{-n}} e^{ξ h_{2^{-n}}(z)}
EDGE: asm:setting | source/paper.txt#lem-4.3-direct-combine@L1304-L1313 | c_r=r^{ξQ}
EDGE: red:normalize | source/paper.txt#lem-4.3-direct-combine@L1304-L1313 | normalized h
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Adopted repair AUTO-12. Exponent monotonicity: g decreasing and 2n-g increasing on (0,tm], so the maximum of the sum is at n=floor(tm) (S2 4.3).

NODE: lem:4.3#route-direct
KIND: route
TITLE: Direct route (AUTO-12): Prop 3.1 at every centre, geometry, Gaussian tail
STATEMENT_SOURCE: source/paper.txt#lem-4.3-route-direct@L1304-L1313
PROOF_SOURCE: review/source-audit/S2.md#g6@L159-L160
CONTRACT_ID: C.lem_4_3_route_direct
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: as prob-all-scales
SOURCE_QUANTIFIERS: as prob-all-scales
SOURCE_CONCLUSION: (4.17) at all scales n<=tm via lem:4.3#direct-combine
CONSTANT_SCOPE: as prob-all-scales
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.3#direct-combine
ROUTES: -
ROUTE_FOR: lem:4.3#prob-all-scales
EDGE: lem:4.3#direct-combine | source/paper.txt#lem-4.3-route-direct@L1304-L1313 | the full per-scale probability estimate
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Adopted re-route beside route-paper (AUTO-12); proof text is the S2 audit §4.3/G6, not the paper. PROOF_SOURCE records the audit lines.

NODE: lem:4.3#sum-scales
KIND: step
TITLE: Summation over scales and squares: expectation bound (4.18)
STATEMENT_SOURCE: source/paper.txt#lem-4.3-sum-scales@L1314-L1319
PROOF_SOURCE: source/paper.txt#lem-4.3-sum-scales@L1314-L1319
CONTRACT_ID: C.lem_4_3_sum_scales
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: t in (0,1/(ξQ)); m in N
SOURCE_QUANTIFIERS: t, m
SOURCE_CONCLUSION: E[#{S in R_m: |S|>2^{-tm}}] <= 2^{(2t-(1-tξQ)^2/(2ξ^2 t)+o_m(1))m}   (4.18)
CONSTANT_SCOPE: o_m(1) depends on t, gamma
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.3#prob-all-scales, def:Dn, def:Rm
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.3#prob-all-scales | source/paper.txt#lem-4.3-sum-scales@L1314-L1315 | (4.17) summed over n=0..floor(tm) and S in D_n
EDGE: def:Dn | source/paper.txt#lem-4.3-sum-scales@L1314-L1315 | #D_n=4^n; abs(S)>2^{-tm} iff n<tm
EDGE: def:Rm | source/paper.txt#lem-4.3-sum-scales@L1314-L1315 | counting squares of R_m
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Sum has <= (tm+1) scales; 4^n <= 4^{tm}; factors absorbed in o_m(1).

NODE: lem:4.3#markov-count
KIND: step
TITLE: Markov step (4.18) -> (4.16)
STATEMENT_SOURCE: source/paper.txt#lem-4.3-markov-count@L1321-L1321
PROOF_SOURCE: source/paper.txt#lem-4.3-markov-count@L1321-L1321
CONTRACT_ID: C.lem_4_3_markov_count
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: t in (0,1/(ξQ)); zeta in (0,1)
SOURCE_QUANTIFIERS: t, zeta, alpha=alpha(t,zeta); then m
SOURCE_CONCLUSION: with probability >= 1-O_m(2^{-alpha m}): #{S in R_m: |S|>2^{-tm}} <= 2^{(2t-(1-tξQ)^2/(2ξ^2 t)+zeta)m}
CONSTANT_SCOPE: alpha depends on t, zeta, gamma
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.3#sum-scales
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.3#sum-scales | source/paper.txt#lem-4.3-markov-count@L1321-L1321 | (4.18) and Markov's inequality
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Measurability of the count (S2-G6a).

NODE: lem:4.3#empty
KIND: step
TITLE: Empty-set case of Lemma 4.3 for t < ξ^{-1}(Q+2)^{-1}
STATEMENT_SOURCE: source/paper.txt#lem-4.3-empty@L1302-L1303
PROOF_SOURCE: source/paper.txt#lem-4.3-empty@L1321-L1323
CONTRACT_ID: C.lem_4_3_empty
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: t in (0,1/(ξ(Q+2)))
SOURCE_QUANTIFIERS: t fixed; zeta small depending on t
SOURCE_CONCLUSION: there is alpha'=alpha'(t) > 0 with probability >= 1-O_m(2^{-alpha' m}) the set {S in R_m: |S|>2^{-tm}} is empty
CONSTANT_SCOPE: alpha' depends on t, gamma
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.3#markov-count, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.3#markov-count | source/paper.txt#lem-4.3-empty@L1321-L1323 | (4.16) with zeta small gives exponent < 0
EDGE: asm:setting | source/paper.txt#lem-4.3-empty@L1321-L1323 | 2t-(1-tξQ)^2/(2ξ^2 t) < 0 iff t < 1/(ξ(Q+2))
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2-T7: 'alpha'(s)' should be alpha'(t).

NODE: lem:4.3
KIND: lemma
TITLE: Lemma 4.3: number of large squares of R_m
STATEMENT_SOURCE: source/paper.txt#lem-4.3@L1294-L1303
PROOF_SOURCE: source/paper.txt#lem-4.3@L1304-L1323
CONTRACT_ID: C.lem_4_3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: t in (0,1/(ξQ)); zeta in (0,1); h normalized whole-plane GFF (WLOG)
SOURCE_QUANTIFIERS: t, zeta, then alpha=alpha(t,zeta), then m in N
SOURCE_CONCLUSION: with probability >= 1-O_m(2^{-alpha m}): #{S in R_m: |S|>2^{-tm}} <= 2^{(2t-(1-tξQ)^2/(2ξ^2 t)+zeta)m}; if t<ξ^{-1}(Q+2)^{-1} the set is empty with probability >= 1-O_m(2^{-alpha' m})
CONSTANT_SCOPE: alpha=alpha(t,zeta), alpha'=alpha'(t)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, red:normalize, def:Dn, def:Rm, lem:4.3#sum-scales, lem:4.3#markov-count, lem:4.3#empty
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#lem-4.3@L1294-L1303 | setting
EDGE: red:normalize | source/paper.txt#lem-4.3@L1095-L1096 | normalized h
EDGE: def:Dn | source/paper.txt#lem-4.3@L1294-L1295 | squares of D_n
EDGE: def:Rm | source/paper.txt#lem-4.3@L1294-L1300 | the set R_m
EDGE: lem:4.3#sum-scales | source/paper.txt#lem-4.3@L1314-L1319 | (4.18)
EDGE: lem:4.3#markov-count | source/paper.txt#lem-4.3@L1321-L1321 | (4.16)
EDGE: lem:4.3#empty | source/paper.txt#lem-4.3@L1321-L1323 | empty case
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The two proofs of the per-scale estimate (route-paper, route-direct) are alternatives under lem:4.3#prob-all-scales, which sum-scales consumes. The consumer uses t=1/(ξQ) trivially (S2 §4.3 P13: #{|S|>=2^{-m/(ξQ)}} <= 2*4^{m/(ξQ)}).

NODE: thm:1.8.euclid#partition
KIND: step
TITLE: Parameter partition (4.19) and classes R_{m,k} (4.20)
STATEMENT_SOURCE: source/paper.txt#thm-1.8.euclid-partition@L1326-L1343
PROOF_SOURCE: source/paper.txt#thm-1.8.euclid-partition@L1326-L1343
CONTRACT_ID: C.thm_1_8_euclid_partition
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: zeta in (0,1) small; t_0=ξ^{-1}(Q+2)^{-1}-zeta < ... < t_K=1/(ξQ), mesh <= zeta
SOURCE_QUANTIFIERS: zeta fixed; t_k depend only on zeta; m, k
SOURCE_CONCLUSION: R_{m,k} = {S in R_m: |S| in [2^{-t_k m}, 2^{-t_{k-1} m}]} (k=1..K), R_{m,K+1} = {S in R_m: |S|<2^{-t_K m}}
CONSTANT_SCOPE: K, t_k depend only on zeta
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:Rm, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: def:Rm | source/paper.txt#thm-1.8.euclid-partition@L1334-L1335 | R_m and its partition by side length
EDGE: asm:setting | source/paper.txt#thm-1.8.euclid-partition@L1326-L1333 | ξ,Q in the partition endpoints
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2-P10': t_0 > 0 needs zeta < 1/(ξ(Q+2)).

NODE: thm:1.8.euclid#bc-closure
KIND: step
TITLE: Event (4.21) and Borel-Cantelli over m
STATEMENT_SOURCE: source/paper.txt#thm-1.8.euclid-bc-closure@L1345-L1355
PROOF_SOURCE: source/paper.txt#thm-1.8.euclid-bc-closure@L1345-L1355
CONTRACT_ID: C.thm_1_8_euclid_bc_closure
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: partition (4.19); zeta=1/j
SOURCE_QUANTIFIERS: zeta in {1/j}; then m >= m_1(omega)
SOURCE_CONCLUSION: a.s. there is m_1(omega) with, for m >= m_1: ∪_k R_{m,k}=R_m and #R_{m,k} <= 2^{(2t_k-(1-t_kξQ)^2/(2ξ^2 t_k)+zeta)m} for k=1..K
CONSTANT_SCOPE: event X-free
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.3, thm:1.8.euclid#partition, ext:standard-borel-cantelli
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.3 | source/paper.txt#thm-1.8.euclid-bc-closure@L1345-L1351 | counts at t=t_k and the empty case at t_0<ξ^{-1}(Q+2)^{-1}; the source cites 'Lemma 4.1' here
EDGE: thm:1.8.euclid#partition | source/paper.txt#thm-1.8.euclid-bc-closure@L1334-L1351 | classes whose sizes are bounded
EDGE: ext:standard-borel-cantelli | source/paper.txt#thm-1.8.euclid-bc-closure@L1354-L1355 | summable failure probabilities
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-T8 (typo: 'By Lemma 4.1' should be Lemma 4.3), S2-P9/P13 (endpoint t_K=1/(ξQ) outside Lemma 4.3's range, trivial case), S2-P11 (zeta in {1/j}), S2-P8.

NODE: thm:1.8.euclid#reduce-sum
KIND: step
TITLE: Reduction: WLOG dimγ X < 2/(ξQ), choice of ell and x (4.22)
STATEMENT_SOURCE: source/paper.txt#thm-1.8.euclid-reduce-sum@L1356-L1363
PROOF_SOURCE: source/paper.txt#thm-1.8.euclid-reduce-sum@L1356-L1363
CONTRACT_ID: C.thm_1_8_euclid_reduce_sum
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X ⊂ [0,1]^2 Borel (possibly random); dimγ X < 2/(ξQ); ell in (dimγ X,2/(ξQ)); x in (0,2) with x > ellξ(Q-ellξ+sqrt(4-2Qellξ+ell^2ξ^2))
SOURCE_QUANTIFIERS: ell, then x; both after X
SOURCE_CONCLUSION: it suffices to show dim0 X <= x for each such pair; if dimγ X >= 2/(ξQ) the right side of (1.15) is 2 and (1.15) is vacuous since dim0 X <= 2
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, ext:standard-hausdorff-measure
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#thm-1.8.euclid-reduce-sum@L1356-L1360 | ξ, Q, γ in (4.22)
EDGE: ext:standard-hausdorff-measure | source/paper.txt#thm-1.8.euclid-reduce-sum@L1357-L1358 | dim0 X <= 2 for X ⊂ [0,1]^2
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: h(ell)=ellξ(Q-ellξ+sqrt(4-2Qellξ+ell^2ξ^2)) < 2 for ell<2/(ξQ) (S2 4.4). ell>0 since ell>dimγ X>=0.

NODE: thm:1.8.euclid#ball-cover
KIND: step
TITLE: Cover of X by D_h-balls with sum of diameters^ell <= 1 (4.23)
STATEMENT_SOURCE: source/paper.txt#thm-1.8.euclid-ball-cover@L1364-L1372
PROOF_SOURCE: source/paper.txt#thm-1.8.euclid-ball-cover@L1364-L1372
CONTRACT_ID: C.thm_1_8_euclid_ball_cover
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X ⊂ [0,1]^2; ell>dimγ X; m_0 in N
SOURCE_QUANTIFIERS: ell, m_0; cover chosen from X, ell, m_0 and h (X may depend on h)
SOURCE_CONCLUSION: a countable family A of D_h-metric balls meeting [0,1]^2 with X ⊂ ∪ A, sum_A (sup_A D_h)^ell <= 1, sup_A sup_{u,v in A} D_h(u,v) <= 2^{-m_0}
CONSTANT_SCOPE: A depends on X, ell, m_0, omega
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: aux:ballcontent, thm:1.8.euclid#reduce-sum
ROUTES: -
ROUTE_FOR: -
EDGE: aux:ballcontent | source/paper.txt#thm-1.8.euclid-ball-cover@L1364-L1368 | dimγ X<ell gives D_h-ball covers with small sum of diameters^ell
EDGE: thm:1.8.euclid#reduce-sum | source/paper.txt#thm-1.8.euclid-ball-cover@L1358-L1358 | ell > dimγ X
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Balls of radius r have diameter <= 2r (constant 2^ell); D_h has no isolated points so diam>0 (S2 4.4). m_0 later chosen >= m_1(omega) and large enough for (4.21).

NODE: thm:1.8.euclid#assign-squares
KIND: step
TITLE: Assigning squares S_A in R_{m_A} and Euclidean cover B_{4|S|}(S)
STATEMENT_SOURCE: source/paper.txt#thm-1.8.euclid-assign-squares@L1373-L1381
PROOF_SOURCE: source/paper.txt#thm-1.8.euclid-assign-squares@L1373-L1381
CONTRACT_ID: C.thm_1_8_euclid_assign_squares
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A in the family; m_A>=m_0 with 2^{-m_A-1} <= sup D_h on A <= 2^{-m_A}; m_0 >= m_1(omega)
SOURCE_QUANTIFIERS: A, then m_A, S_A
SOURCE_CONCLUSION: there is S_A in R_{m_A} with S_A ∩ A nonempty; A ⊂ B_{4|S_A|}(S_A); the neighbourhoods B_{4|S|}(S), S in S={S_A}, cover X and have Euclidean diameter <= c|S| for a universal c
CONSTANT_SCOPE: c universal
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.2, def:Rm#covering, thm:1.8.euclid#ball-cover
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.2 | source/paper.txt#thm-1.8.euclid-assign-squares@L1374-L1374 | A of D_h-diameter <= 2^{-m_A} meeting S_A lies in B_{4abs(S_A)}(S_A)
EDGE: def:Rm#covering | source/paper.txt#thm-1.8.euclid-assign-squares@L1373-L1374 | existence of S_A in R_{m_A} meeting A (needs m_A >= m_1(omega))
EDGE: thm:1.8.euclid#ball-cover | source/paper.txt#thm-1.8.euclid-assign-squares@L1373-L1373 | the sets A and their diameters
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2-P12/P13: the cover A depends on m_0 and X only; m_0 >= max(m_1(omega), N(omega)). Carrier change D_h -> Euclidean via Lemma 4.2.

NODE: thm:1.8.euclid#count-bound
KIND: step
TITLE: Count bound #(S ∩ R_m) <= 2^{ell(m+1)} (4.25)
STATEMENT_SOURCE: source/paper.txt#thm-1.8.euclid-count-bound@L1388-L1399
PROOF_SOURCE: source/paper.txt#thm-1.8.euclid-count-bound@L1388-L1399
CONTRACT_ID: C.thm_1_8_euclid_count_bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (4.23); S={S_A}; m >= m_0
SOURCE_QUANTIFIERS: m >= m_0
SOURCE_CONCLUSION: #(S ∩ R_m) <= 2^{ell(m+1)} for all m >= m_0 (source: 2^{ell m+1})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.8.euclid#assign-squares, thm:1.8.euclid#ball-cover
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.8.euclid#assign-squares | source/paper.txt#thm-1.8.euclid-count-bound@L1388-L1389 | each S in S ∩ R_m is S_A for an A with 2^{-m-1} <= sup D_h on A
EDGE: thm:1.8.euclid#ball-cover | source/paper.txt#thm-1.8.euclid-count-bound@L1390-L1396 | (4.23): sum_A (sup D_h)^ell <= 1
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-F3 (AUTO-10): each A with m_A=m contributes >= 2^{-ell(m+1)}, which is >= 2^{-ell m-1} only for ell<=1; correct bound 2^{ell(m+1)} (changes only constants).

NODE: thm:1.8.euclid#worst-case
KIND: step
TITLE: Rearrangement: worst case is the largest side lengths
STATEMENT_SOURCE: source/paper.txt#thm-1.8.euclid-worst-case@L1400-L1401
PROOF_SOURCE: source/paper.txt#thm-1.8.euclid-worst-case@L1400-L1401
CONTRACT_ID: C.thm_1_8_euclid_worst_case
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (4.25) holds; m >= m_0
SOURCE_QUANTIFIERS: m >= m_0
SOURCE_CONCLUSION: sum_{S in S ∩ R_m} |S|^x <= sum of x-th powers of the 2^{ell(m+1)} largest side lengths among squares of R_m
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.8.euclid#count-bound
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.8.euclid#count-bound | source/paper.txt#thm-1.8.euclid-worst-case@L1400-L1401 | (4.25) bounds the number of squares
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: thm:1.8.euclid#class-sum
KIND: step
TITLE: Class-wise bound (4.26)-(4.27)
STATEMENT_SOURCE: source/paper.txt#thm-1.8.euclid-class-sum@L1402-L1419
PROOF_SOURCE: source/paper.txt#thm-1.8.euclid-class-sum@L1402-L1419
CONTRACT_ID: C.thm_1_8_euclid_class_sum
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (4.21) for m>=m_0; k(ell) smallest index with 2t_k-(1-t_kξQ)^2/(2ξ^2 t_k)+zeta>ell; ell<2/(ξQ)
SOURCE_QUANTIFIERS: m>=m_0; zeta small depending on ell
SOURCE_CONCLUSION: sum over the largest 2^{ell(m+1)} squares of |S|^x <= sum_{k<k(ell)} 2^{(e'_k - x t_{k-1})m} + 2^{ell(m+1)} 2^{-x t_{k(ell)-1} m}, with t_{k(ell)} = 1/(ξ(Q-ellξ+sqrt(4-2ellξQ+ell^2ξ^2))) + o_zeta(1) < 1/(ξQ)
CONSTANT_SCOPE: o_zeta(1) depends on zeta, gamma, ell
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.8.euclid#worst-case, thm:1.8.euclid#bc-closure, thm:1.8.euclid#partition
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.8.euclid#worst-case | source/paper.txt#thm-1.8.euclid-class-sum@L1411-L1413 | the top squares are the ones summed
EDGE: thm:1.8.euclid#bc-closure | source/paper.txt#thm-1.8.euclid-class-sum@L1411-L1413 | class counts #R_{m,k} from (4.21) for k<k(ell)
EDGE: thm:1.8.euclid#partition | source/paper.txt#thm-1.8.euclid-class-sum@L1402-L1413 | classes and side length bounds 2^{-x t_{k-1} m}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-F1' (AUTO-8): the claim that the largest squares lie in classes k<=k(ell) does not follow from upper bounds on class sizes; same repair as in (1.14) (cap by the total count and use t_{k(ell)-1} >= t_{k(ell)}-zeta). T8: '(4.12)','(4.13)' cited at L1423, L1430, L1441 mean (4.27), (4.28).

NODE: thm:1.8.euclid#monotone
KIND: step
TITLE: Monotonicity of t -> 2t-(1-tξQ)^2/(2ξ^2 t)-xt on (0,1/(ξQ))
STATEMENT_SOURCE: source/paper.txt#thm-1.8.euclid-monotone@L1423-L1428
PROOF_SOURCE: source/paper.txt#thm-1.8.euclid-monotone@L1423-L1428
CONTRACT_ID: C.thm_1_8_euclid_monotone
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: x in (0,2); t in (0,1/(ξQ))
SOURCE_QUANTIFIERS: x then t
SOURCE_CONCLUSION: phi_x(t)=2t-(1-tξQ)^2/(2ξ^2 t)-xt is increasing on (0,1/(ξQ)); phi_x'(t) = 2-x-Q^2/2+1/(2ξ^2 t^2) > 2-x > 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#thm-1.8.euclid-monotone@L1423-L1428 | ξ, Q: 1/(2ξ^2 t^2) > Q^2/2 for t < 1/(ξQ)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-G12 (asserted 'is increasing' without proof; derivative verified in S2 4.4).

NODE: thm:1.8.euclid#dominant-term
KIND: step
TITLE: Dominant term and exponent (4.28)
STATEMENT_SOURCE: source/paper.txt#thm-1.8.euclid-dominant-term@L1430-L1439
PROOF_SOURCE: source/paper.txt#thm-1.8.euclid-dominant-term@L1430-L1439
CONTRACT_ID: C.thm_1_8_euclid_dominant_term
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: x<2; (4.22); zeta small depending on ell, x
SOURCE_QUANTIFIERS: ell, x fixed; zeta small
SOURCE_CONCLUSION: sum_{S in S ∩ R_m} |S|^x <= 2^{(ell - x t_{k(ell)} + o_zeta(1))m} = 2^{(ell - x/(ξ(Q-ellξ+sqrt(4-2ellξQ+ell^2ξ^2))) + o_zeta(1))m}, with negative exponent by (4.22)   (4.28)
CONSTANT_SCOPE: o_zeta(1) depends on zeta, gamma, ell, x
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.8.euclid#class-sum, thm:1.8.euclid#monotone
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.8.euclid#class-sum | source/paper.txt#thm-1.8.euclid-dominant-term@L1430-L1438 | (4.27) bounded by a zeta-dependent constant times the k(ell) summand, then (4.26)
EDGE: thm:1.8.euclid#monotone | source/paper.txt#thm-1.8.euclid-dominant-term@L1423-L1431 | phi_x increasing makes the k(ell) summand dominant
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Source cites '(4.12)' for (4.27) and 'sum (4.13)' for (4.28) (typos, S2-T8).

NODE: thm:1.8.euclid#sum-over-m
KIND: step
TITLE: Summation over m >= m_0: (4.29) and the claim (4.24)
STATEMENT_SOURCE: source/paper.txt#thm-1.8.euclid-sum-over-m@L1440-L1451
PROOF_SOURCE: source/paper.txt#thm-1.8.euclid-sum-over-m@L1440-L1451
CONTRACT_ID: C.thm_1_8_euclid_sum_over_m
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (4.28) with negative exponent
SOURCE_QUANTIFIERS: zeta small; m_0 -> infinity
SOURCE_CONCLUSION: sum_{S in S} |S|^x <= sum_{m>=m_0} 2^{(negative)m} -> 0 as m_0 -> infinity   (4.24), (4.29)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.8.euclid#dominant-term
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.8.euclid#dominant-term | source/paper.txt#thm-1.8.euclid-sum-over-m@L1440-L1449 | (4.28) summed over m >= m_0
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: thm:1.8.euclid#cover-to-dimension
KIND: step
TITLE: From (4.24) to dim0 X <= x (Euclidean content)
STATEMENT_SOURCE: source/paper.txt#thm-1.8.euclid-cover-to-dimension@L1378-L1387
PROOF_SOURCE: source/paper.txt#thm-1.8.euclid-cover-to-dimension@L1451-L1451
CONTRACT_ID: C.thm_1_8_euclid_cover_to_dimension
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (4.24): sum_{S in S} |S|^x -> 0 as m_0 -> infinity; B_{4|S|}(S) cover X with diameter <= c|S|
SOURCE_QUANTIFIERS: x fixed; m_0 -> infinity
SOURCE_CONCLUSION: dim0 X <= x
CONSTANT_SCOPE: c universal
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.8.euclid#sum-over-m, thm:1.8.euclid#assign-squares, thm:1.8.euclid#bc-closure, ext:standard-hausdorff-measure
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.8.euclid#sum-over-m | source/paper.txt#thm-1.8.euclid-cover-to-dimension@L1451-L1451 | (4.24)
EDGE: thm:1.8.euclid#assign-squares | source/paper.txt#thm-1.8.euclid-cover-to-dimension@L1378-L1380 | cover of X by B_{4abs(S)}(S) with diameter <= cabs(S)
EDGE: thm:1.8.euclid#bc-closure | source/paper.txt#thm-1.8.euclid-cover-to-dimension@L1372-L1372 | abs(S) <= 2^{-t_0 m} for S in R_m, m>=m_0, so max diameter -> 0
EDGE: ext:standard-hausdorff-measure | source/paper.txt#thm-1.8.euclid-cover-to-dimension@L1383-L1387 | H^x(X)=0 implies dimension <= x
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The decay of max |S| uses the empty case of Lemma 4.3 at t_0 (carried in bc-closure).

NODE: thm:1.8.euclid#limit-ell-x
KIND: step
TITLE: Limits ell -> dimγ X, x -> h(ell): (1.15) in the first branch
STATEMENT_SOURCE: source/paper.txt#thm-1.8.euclid-limit-ell-x@L1362-L1363
PROOF_SOURCE: source/paper.txt#thm-1.8.euclid-limit-ell-x@L1362-L1363
CONTRACT_ID: C.thm_1_8_euclid_limit_ell_x
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: dim0 X <= x holds for every admissible (ell,x)
SOURCE_QUANTIFIERS: ell, x varied after the a.s. event is fixed (event X-free)
SOURCE_CONCLUSION: dim0 X <= ξ dimγ X (Q - ξ dimγ X + sqrt(4-2Qξ dimγ X + ξ^2 (dimγ X)^2)) if dimγ X < 2/(ξQ)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.8.euclid#cover-to-dimension, thm:1.8.euclid#reduce-sum
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.8.euclid#cover-to-dimension | source/paper.txt#thm-1.8.euclid-limit-ell-x@L1362-L1363 | dim0 X <= x for all admissible ell, x
EDGE: thm:1.8.euclid#reduce-sum | source/paper.txt#thm-1.8.euclid-limit-ell-x@L1362-L1363 | continuity of ell -> h(ell) and arbitrariness of x subject to (4.22)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: thm:1.8.euclid#proof
KIND: step
TITLE: Assembly of the proof of (1.15)
STATEMENT_SOURCE: source/paper.txt#thm-1.8.euclid-proof@L1326-L1326
PROOF_SOURCE: source/paper.txt#thm-1.8.euclid-proof@L1326-L1451
CONTRACT_ID: C.thm_1_8_euclid_proof
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: as in Theorem 1.8 (1.15); X Borel, possibly random
SOURCE_QUANTIFIERS: a.s., for all Borel X
SOURCE_CONCLUSION: a.s. for every Borel X: dim0 X <= ξ dimγ X (Q-ξ dimγ X+sqrt(4-2Qξ dimγ X+ξ^2 (dimγ X)^2)) if dimγ X<2/(ξQ), and <= 2 otherwise
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, red:normalize, thm:1.8#reduce-unit-square, thm:1.8.euclid#bc-closure, thm:1.8.euclid#limit-ell-x
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#thm-1.8.euclid-proof@L1095-L1096 | setting
EDGE: red:normalize | source/paper.txt#thm-1.8.euclid-proof@L1095-L1096 | normalization
EDGE: thm:1.8#reduce-unit-square | source/paper.txt#thm-1.8.euclid-proof@L1095-L1103 | WLOG X ⊂ [0,1]^2
EDGE: thm:1.8.euclid#bc-closure | source/paper.txt#thm-1.8.euclid-proof@L1345-L1355 | a.s. event (4.21), purely deterministic afterwards
EDGE: thm:1.8.euclid#limit-ell-x | source/paper.txt#thm-1.8.euclid-proof@L1362-L1363 | final limits (Steps 2-4)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Root thm:1.8.euclid (slice A) records DEPS on this assembly.

NODE: ext:dfg19-lem3.19
KIND: external
TITLE: DFG+19 Lemma 3.19: diameter of small balls and squares
STATEMENT_SOURCE: source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#lem-ep-diam@L2264-L2275
PROOF_SOURCE: external:DFG+19#proof
CONTRACT_ID: C.ext_dfg19_lem3_19
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: s in (0,ξQ); r>0 (boldface); K compact; z in rK; c_r = r^{ξQ}; D weak gamma-LQG metric; h normalized whole-plane GFF
SOURCE_QUANTIFIERS: as stated in the cited source
SOURCE_CONCLUSION: P[sup_{u,v in B_{eps r}(z)} D_h(u,v;B_{2 eps r}(z)) <= eps^s c_r e^{ξ h_r(0)}] >= 1-eps^{(ξQ-s)^2/(2ξ^2)+o_eps(1)} uniformly in r, z in rK; same for the square S^{eps r}(z) of side eps r centred at z with internal diameter
CONSTANT_SCOPE: as in the cited source
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: In the base library (Lem3_19U, Lem3_19SqU). Used by lem:4.1#per-square.

NODE: ext:dfg19-lem3.21
KIND: external
TITLE: DFG+19 Lemma 3.21: distance across annuli
STATEMENT_SOURCE: source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#lem-ep-cross@L2337-L2344
PROOF_SOURCE: external:DFG+19#proof
CONTRACT_ID: C.ext_dfg19_lem3_21
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: s > ξQ; r>0; K compact; z in rK; c_r = r^{ξQ}; D weak gamma-LQG metric; h normalized whole-plane GFF
SOURCE_QUANTIFIERS: as stated in the cited source
SOURCE_CONCLUSION: P[D_h(B_{eps r}(z),∂B_{2 eps r}(z)) >= eps^s c_r e^{ξ h_r(0)}] >= 1-eps^{(s-ξQ)^2/(2ξ^2)+o_eps(1)} uniformly in r, z in rK
CONSTANT_SCOPE: as in the cited source
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: In the base library (Lem3_21U). Used only by the paper's route lem:4.3#route-paper.

NODE: ext:standard-holder-inequality
KIND: external
TITLE: Hölder inequality
STATEMENT_SOURCE: external:standard#holder-inequality
PROOF_SOURCE: external:standard#proof
CONTRACT_ID: C.ext_standard_holder_inequality
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: q>1; random variables X,Y >= 0
SOURCE_QUANTIFIERS: as stated in the cited source
SOURCE_CONCLUSION: E[XY] <= E[X^{q/(q-1)}]^{1-1/q} E[Y^q]^{1/q}
CONSTANT_SCOPE: as in the cited source
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Used explicitly at L1048 (Lemma 3.1).

NODE: ext:standard-gaussian-mgf
KIND: external
TITLE: Gaussian moment generating function
STATEMENT_SOURCE: external:standard#gaussian-mgf
PROOF_SOURCE: external:standard#proof
CONTRACT_ID: C.ext_standard_gaussian_mgf
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z centered Gaussian
SOURCE_QUANTIFIERS: as stated in the cited source
SOURCE_CONCLUSION: E[e^Z] = e^{Var(Z)/2}
CONSTANT_SCOPE: as in the cited source
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Used explicitly at L1034.

NODE: hmp10:lemA.4#chaining
KIND: step
TITLE: Dyadic chaining in the modified Kolmogorov-Centsov lemma (sup over R_n^T, K_i moment bound)
STATEMENT_SOURCE: source/secondary/0902.3842/tex/aop498.tex#lem-kolm_centsov@L2143-L2169
PROOF_SOURCE: source/secondary/0902.3842/tex/aop498.tex#lem-kolm_centsov-proof@L2176-L2259
CONTRACT_ID: E.hmp10_lemA_4_chaining
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X random field on U x (0,1] with moment bound E abs(X(a)-X(b))^alpha <= C (abs(a-b)/(r wedge s))^(d+1+beta)
SOURCE_QUANTIFIERS: alpha,beta fixed; T, n, i natural numbers; pairs a,b in dyadic grid R_n^T
SOURCE_CONCLUSION: E K_i^alpha = O(2^(-i beta)) for K_i = sup_T 2^(-gamma~ T) T^(-zeta) sup over neighbouring pairs of abs(X(a)-X(b)); hence E A^alpha < infinity for A = sup of the normalised increment ratio
CONSTANT_SCOPE: constants C, M depend on alpha, beta, zeta, gamma
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:standard-kolmogorov-centsov
ROUTES: -
ROUTE_FOR: -
EDGE: ext:standard-kolmogorov-centsov | source/secondary/0902.3842/tex/aop498.tex#lem-kolm_centsov-proof@L2172-L2176 | the proof follows the usual Kolmogorov-Centsov chaining (Revuz-Yor) with scale-dependent counting; standard theorem supplies the telescoping/chaining template
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Source asserts "almost exactly the same as the usual proof" and then writes it; the quantitative scale-dependent count (2^((i+1)(d+1)-T) pairs, 2^((T-i)(d+1+beta)) normalisation) is the substantive step.

NODE: hmp10:lemA.4
KIND: lemma
TITLE: HMP Lemma A.4: modified Kolmogorov-Centsov with logarithmic loss and scale-dependent Holder constant
STATEMENT_SOURCE: source/secondary/0902.3842/tex/aop498.tex#lem-kolm_centsov@L2143-L2169
PROOF_SOURCE: source/secondary/0902.3842/tex/aop498.tex#lem-kolm_centsov-proof@L2176-L2259
CONTRACT_ID: E.hmp10_lemA_4
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: U subset R^d bounded open; X:U x (0,1] -> R random field; E abs(X(z,r)-X(w,s))^alpha <= C (abs((z,r)-(w,s))/(r wedge s))^(d+1+beta) for some alpha,beta>0
SOURCE_QUANTIFIERS: for each zeta>1/alpha and gamma in (0,beta/alpha): there is a modification X~ and a random M
SOURCE_CONCLUSION: abs(X~(z,r)-X~(w,s)) <= M (log 1/r)^zeta abs((z,r)-(w,s))^gamma / r^(gamma~), gamma~=(d+beta)/alpha, for all z,w in U, r,s in (0,1] with 1/2<=r/s<=2
CONSTANT_SCOPE: M random; C, alpha, beta, zeta, gamma fixed
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: hmp10:lemA.4#chaining
ROUTES: -
ROUTE_FOR: -
EDGE: hmp10:lemA.4#chaining | source/secondary/0902.3842/tex/aop498.tex#lem-kolm_centsov-proof@L2176-L2259 | the lemma is exactly the output of the chaining estimate (A finite a.s. then extend by continuity on R = union R^T)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Appendix A.4 of HMP10. Numbered A.4 here following the order A.1 sine_square_sum, A.2 exp_norm, A.3 bm_bound, A.4 kolm_centsov (S3 section 1).

NODE: hmp10:prop2.1#moment-bound
KIND: step
TITLE: Moment bound for increments of the zero-boundary circle average: E abs(F(z,r)-F(w,s))^alpha <= C (abs(Delta)/(r wedge s))^(alpha/2)
STATEMENT_SOURCE: source/secondary/0902.3842/tex/aop498.tex#prop-holder@L626-L641
PROOF_SOURCE: source/secondary/0902.3842/tex/aop498.tex#prop-holder-proof@L643-L725
CONTRACT_ID: E.hmp10_prop2_1_moment_bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: F zero-boundary GFF on a bounded domain U with smooth boundary; z,w in U; r,s in (0,1]
SOURCE_QUANTIFIERS: alpha>1 arbitrary
SOURCE_CONCLUSION: E abs(F(z,r)-F(w,s))^alpha <= C (abs((z,r)-(w,s))/(r wedge s))^(alpha/2)
CONSTANT_SCOPE: C depends on U, alpha
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:ds11-circleavg-cov, ext:standard-gaussian-moments
ROUTES: -
ROUTE_FOR: -
EDGE: ext:ds11-circleavg-cov | source/secondary/0902.3842/tex/aop498.tex#prop-holder-proof@L652-L665 | covariance of circle averages is the Green function integrated on circles; xi_r^z = tau_r^z - psi_r^z (discussion after DS08 Prop 3.1)
EDGE: ext:standard-gaussian-moments | source/secondary/0902.3842/tex/aop498.tex#prop-holder-proof@L718-L725 | second moment bound upgrades to alpha-th moment by Gaussianity
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Covariance estimate (tau bound, harmonic extension derivatives O(1/r) by the maximum principle) then Var(F(z,r)-F(w,s)) <= C abs(Delta)/(r wedge s). Zero-boundary field on a bounded smooth domain: not asm:setting. circles must lie in U (S3-P1).

NODE: hmp10:prop2.1
KIND: proposition
TITLE: HMP Prop 2.1: Holder modulus of the circle-average process with logarithmic loss (zero-boundary GFF)
STATEMENT_SOURCE: source/secondary/0902.3842/tex/aop498.tex#prop-holder@L626-L641
PROOF_SOURCE: source/secondary/0902.3842/tex/aop498.tex#prop-holder-proof@L643-L725
CONTRACT_ID: E.hmp10_prop2_1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: F zero-boundary GFF on a bounded domain U with smooth boundary; (F(z,r)) its circle-average process
SOURCE_QUANTIFIERS: exists modification F~; for all gamma in (0,1/2) and eps,zeta>0 there is a random M
SOURCE_CONCLUSION: abs(F~(z,r)-F~(w,s)) <= M (log 1/r)^zeta abs((z,r)-(w,s))^gamma / r^(gamma+eps), for all z,w in U and r,s in (0,1] with 1/2<=r/s<=2
CONSTANT_SCOPE: M random depending on gamma, eps, zeta
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: hmp10:prop2.1#moment-bound, hmp10:lemA.4
ROUTES: -
ROUTE_FOR: -
EDGE: hmp10:prop2.1#moment-bound | source/secondary/0902.3842/tex/aop498.tex#prop-holder-proof@L715-L725 | puts F in the setting of the modified KC lemma with alpha,beta arbitrarily large and beta/alpha close to 1/2
EDGE: hmp10:lemA.4 | source/secondary/0902.3842/tex/aop498.tex#prop-holder-proof@L721-L725 | applied to X = F to get the modification and the stated Holder modulus
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Canonical for the circle-average continuity (2.11) together with ghm15:lem3.13 (spec section 9). Statement is for the zero-boundary field; the whole-plane statement is ghm15:lem3.13. S3-P1: circles D(z,r) must lie in U.

NODE: hmp10:lemA.3#girsanov
KIND: step
TITLE: Girsanov tilt: P(E_T^mu) = E[exp(mu B(T) - mu^2 T/2) 1_{E_T^0}] >= exp((mu sqrt T - mu^2 T)/2) P(E_T^0, B(T) >= sqrt T/2)
STATEMENT_SOURCE: source/secondary/0902.3842/tex/aop498.tex#lem-bm_bound@L2033-L2045
PROOF_SOURCE: source/secondary/0902.3842/tex/aop498.tex#lem-bm_bound-proof@L2047-L2069
CONTRACT_ID: E.hmp10_lemA_3_girsanov
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: B standard BM; mu>0; T>=1; E_T^mu = max over t<=T of abs(B(t)-mu t) <= sqrt T
SOURCE_QUANTIFIERS: mu, T fixed
SOURCE_CONCLUSION: P(E_T^mu) >= exp((mu sqrt T - mu^2 T)/2) P(E_T^0 and B(T)>=sqrt T/2)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:standard-girsanov-cm
ROUTES: -
ROUTE_FOR: -
EDGE: ext:standard-girsanov-cm | source/secondary/0902.3842/tex/aop498.tex#lem-bm_bound-proof@L2051-L2060 | Girsanov change of measure for drifted BM; on B(T)>=sqrt T/2 the density is >= exp(mu sqrt T/2 - mu^2 T/2)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S3 section 3.4 step 4. Requires T>=1.

NODE: hmp10:lemA.3#tube-constant
KIND: step
TITLE: Scaling: P(E_T^0, B(T)>=sqrt T/2) = P(max_{[0,1]} abs(B)<=1, B(1)>=1/2) =: C > 0 independent of T
STATEMENT_SOURCE: source/secondary/0902.3842/tex/aop498.tex#lem-bm_bound@L2033-L2045
PROOF_SOURCE: source/secondary/0902.3842/tex/aop498.tex#lem-bm_bound-proof@L2061-L2069
CONTRACT_ID: E.hmp10_lemA_3_tube_constant
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: B standard BM; T>=1
SOURCE_QUANTIFIERS: T fixed
SOURCE_CONCLUSION: P(E_T^0, B(T)>=sqrt T/2) = C := P(max_{[0,1]} abs(B)<=1, B(1)>=1/2) > 0
CONSTANT_SCOPE: C absolute
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:standard-bm-tube
ROUTES: -
ROUTE_FOR: -
EDGE: ext:standard-bm-tube | source/secondary/0902.3842/tex/aop498.tex#lem-bm_bound-proof@L2061-L2069 | positivity of the BM tube probability (support theorem / explicit series); Brownian scaling removes T
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Positivity of C is the only analytic input; S3 verified numerically C=0.05429 (tools/ref/s3_checks.py, not a source).

NODE: hmp10:lemA.3
KIND: lemma
TITLE: HMP Lemma A.3: BM stays in a tube around a drifted line with probability >= C exp((mu sqrt T - mu^2 T)/2)
STATEMENT_SOURCE: source/secondary/0902.3842/tex/aop498.tex#lem-bm_bound@L2033-L2045
PROOF_SOURCE: source/secondary/0902.3842/tex/aop498.tex#lem-bm_bound-proof@L2047-L2069
CONTRACT_ID: E.hmp10_lemA_3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: B standard BM; mu>0; T>=1
SOURCE_QUANTIFIERS: mu>0 and T>=1 fixed; C chosen independent of T
SOURCE_CONCLUSION: P(max_{0<=t<=T} abs(B(t)-mu t) <= sqrt T) >= C exp((mu sqrt T - mu^2 T)/2)
CONSTANT_SCOPE: C>0 independent of T (and of mu)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: hmp10:lemA.3#girsanov, hmp10:lemA.3#tube-constant
ROUTES: -
ROUTE_FOR: -
EDGE: hmp10:lemA.3#girsanov | source/secondary/0902.3842/tex/aop498.tex#lem-bm_bound-proof@L2051-L2060 | first displayed inequality
EDGE: hmp10:lemA.3#tube-constant | source/secondary/0902.3842/tex/aop498.tex#lem-bm_bound-proof@L2061-L2069 | choice of C
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S3-P8: alpha=0 needs a separate bound (mu>0 required). S3-P11: T>=1 iff j>=2 when T=log(j+1); the j=1 factor (T=log 2) is handled with a different constant.

NODE: hmp10:lem3.2
KIND: lemma
TITLE: HMP Lemma 3.2: perfect thick points are thick points, pathwise (P(a) subset of thick set)
STATEMENT_SOURCE: source/secondary/0902.3842/tex/aop498.tex#lem-perfect-subset-thick@L1025-L1027
PROOF_SOURCE: source/secondary/0902.3842/tex/aop498.tex#lem-perfect-subset-thick-proof@L1029-L1053
CONTRACT_ID: E.hmp10_lem3_2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: B(z,t) the log-scale circle average (continuous in (z,t)); E^n(z) the n-perfect events; z in P(a) := intersection over k of closure of union over n>=k and z in C_n(a) of S(z,s_n)
SOURCE_QUANTIFIERS: for every omega (almost surely), for all z in P(a)
SOURCE_CONCLUSION: z is an a-thick point: lim_{t->infinity} B(z,t)/t = sqrt(2a) (thick-point set T^C(a;U) in the HMP normalisation; GHM alpha^2/2 = a)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:base-circleavg-version, ghm15:def-perfect
ROUTES: -
ROUTE_FOR: -
EDGE: ext:base-circleavg-version | source/secondary/0902.3842/tex/aop498.tex#lem-perfect-subset-thick-proof@L1031-L1053 | spatial continuity of the circle-average version in z at fixed t is used to pass z_{n_k} -> z
EDGE: ghm15:def-perfect | source/secondary/0902.3842/tex/aop498.tex#lem-perfect-subset-thick-proof@L1031-L1040 | definitions of E_m, F_m, E^n(z), P(a)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Written in HMP for zero-boundary field and U; modelled whole plane with continuous version for every omega (AUTO-3, S3 section 2). S3-P7: only z_{n_k} -> z and n_k -> infinity are used (not abs(z_{n_k}-z)<=s_{n_k}). Summation: sum_{k<=m} sqrt(log(k+1)) = o(t_m) with t_{n+1}-t_n = log(n+1) is an elementary step inside.

NODE: hmp10:lem3.3#annulus-indep
KIND: step
TITLE: Independence of Brownian increments over separated annuli (Markov property / covariance zero across separated annuli), joint for countable families
STATEMENT_SOURCE: source/secondary/0902.3842/tex/aop498.tex#prop-markov@L839-L848
PROOF_SOURCE: source/secondary/0902.3842/tex/aop498.tex#lem-two-point-proof@L1072-L1133
CONTRACT_ID: E.hmp10_lem3_3_annulus_indep
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: annuli D(z,e^-t1)\D(z,e^-t2) and D(w,e^-s1)\D(w,e^-s2) disjoint (or nested or same centre with disjoint radius ranges)
SOURCE_QUANTIFIERS: families {E_i(z)}_{i>=l+2}, {E_j(w)}_{j<=l-2}, {E_j(w)}_{j>=l+2} for l>=2
SOURCE_CONCLUSION: the three families of events are mutually independent; each family is internally independent
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:ds11-circleavg-indep, ext:ds11-circleavg-cov
ROUTES: -
ROUTE_FOR: -
EDGE: ext:ds11-circleavg-indep | source/secondary/0902.3842/tex/aop498.tex#prop-markov@L839-L848 | one increment independent of the inner field (base lemma used for one increment only)
EDGE: ext:ds11-circleavg-cov | source/secondary/0902.3842/tex/aop498.tex#prop-markov@L839-L848 | whole-plane replacement: covariance of increments over separated annuli is zero because the log potential of nu_eps - nu_eps' vanishes off the outer disc; Gaussian + zero covariance gives independence
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-G-A3 (joint independence for countable increment families over separated annuli is cited as the Markov property of the zero-boundary GFF in HMP; the whole-plane statement needs the covariance lemma, about 250-400 lines). Modelled for the whole-plane field per AUTO-17; HMP uses the zero-boundary decomposition F = F_W + H_W.

NODE: hmp10:lem3.3
KIND: lemma
TITLE: HMP Lemma 3.3: two-point estimate for n-perfect events
STATEMENT_SOURCE: source/secondary/0902.3842/tex/aop498.tex#lem-two-point@L1059-L1070
PROOF_SOURCE: source/secondary/0902.3842/tex/aop498.tex#lem-two-point-proof@L1072-L1133
CONTRACT_ID: E.hmp10_lem3_3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z,w in H=[0,1]^2; l with w in S(z,s_l)\S(z,s_{l+1}); n>=l; a in (0,2] (alpha in (0,2]); E^n the perfect-point events
SOURCE_QUANTIFIERS: exists C>0 depending on D and a; for all l, z, w, n
SOURCE_CONCLUSION: P(E^n(z) cap E^n(w)) <= C^l gamma_l^(-a) s_l^(-a) P(E^n(z)) P(E^n(w)), gamma_l=prod_{k<=l} exp((1/2) sqrt(log k))
CONSTANT_SCOPE: C depends only on the domain (here fixed square) and a
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: hmp10:lem3.3#annulus-indep, hmp10:lemA.3, ghm15:def-perfect
ROUTES: -
ROUTE_FOR: -
EDGE: hmp10:lem3.3#annulus-indep | source/secondary/0902.3842/tex/aop498.tex#lem-two-point-proof@L1076-L1085 | independence of the retained families after dropping E_j(w), j in {l-1,l,l+1}, and E_i(z), i<=l+1
EDGE: hmp10:lemA.3 | source/secondary/0902.3842/tex/aop498.tex#lem-two-point-proof@L1086-L1100 | lower bounds P(E_m) >= C exp((a/2) sqrt(log m))/m^a for the dropped events, multiplied back to restore the full product
EDGE: ghm15:def-perfect | source/secondary/0902.3842/tex/aop498.tex#lem-two-point@L1059-L1070 | definitions of E^n(z), S_l(z) (same events as GHM, up to the normalisation alpha = sqrt(2a))
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S3-T4: claimed coefficient (a/2) vs derived sqrt(a/2) in the exponent: claimed <= derived iff a<=2, true on our range alpha in [-2,2]. F_{n+1} independent of E_m (m<=n) with P(F)>=c uniform. Source Markov property is for the zero-boundary field; whole-plane reading via hmp10:lem3.3#annulus-indep.

NODE: hmp10:lem3.4
KIND: lemma
TITLE: HMP Lemma 3.4: weak-limit argument: positive probability of a finite-energy measure supported on the perfect points (the usual argument)
STATEMENT_SOURCE: source/secondary/0902.3842/tex/aop498.tex#lem-lower-bound@L1137-L1144
PROOF_SOURCE: source/secondary/0902.3842/tex/aop498.tex#lem-lower-bound-proof@L1146-L1260
CONTRACT_ID: E.hmp10_lem3_4
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: nu_n measures from the n-perfect events with E nu_n(H)=1, E nu_n(H)^2 bounded, E I_b(nu_n) bounded uniformly in n
SOURCE_QUANTIFIERS: exists d,b>0; G_n = {b<=nu_n(H)<=1/b, I_b(nu_n)<=d}; G = limsup G_n
SOURCE_CONCLUSION: P(G)>0; on G a subsequence of nu_n converges weakly to a finite nonzero measure nu supported on P(a) with I_b(nu)<=d, so P(nu_b(P(a))>0)>0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:standard-paley-zygmund, ext:standard-prokhorov, ghm15:def-perfect
ROUTES: -
ROUTE_FOR: -
EDGE: ext:standard-paley-zygmund | source/secondary/0902.3842/tex/aop498.tex#lem-lower-bound-proof@L1177-L1186 | from E nu_n = 1 and bounded second moment: P(G_n) >= c>0 uniformly in n
EDGE: ext:standard-prokhorov | source/secondary/0902.3842/tex/aop498.tex#lem-lower-bound-proof@L1187-L1207 | compactness of M(b,d) in the weak topology (tightness on compact H), lower semicontinuity of I_b, support on P(a) via closed sets
EDGE: ghm15:def-perfect | source/secondary/0902.3842/tex/aop498.tex#lem-lower-bound-proof@L1146-L1260 | definitions of nu_n, P(a) and the events
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-G-A7 (GHM L1445 and HMP cite "the usual argument"; Paley-Zygmund + reverse Fatou + Prokhorov + Portmanteau, 400-600 lines). Only the first half of HMP Lemma 3.4 (positive probability) is used; the Hausdorff-measure-infinite part and the a=0 Fubini case are EXCLUDED (not used; S3-P8 treats alpha=0).

NODE: ghm15:version-unique
KIND: step
TITLE: Two jointly continuous versions of the circle-average process agree almost surely everywhere (uniqueness of the continuous modification)
STATEMENT_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-circle-cont@L1104-L1110
PROOF_SOURCE: source/secondary/0902.3842/tex/aop498.tex#prop-holder-proof@L643-L646
CONTRACT_ID: E.ghm15_version_unique
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: h whole-plane GFF; H, H~ : (0,infinity) x C -> R continuous in (eps,z) with H(eps,z)=h_eps(z)=H~(eps,z) almost surely for each fixed (eps,z)
SOURCE_QUANTIFIERS: for almost every omega, for all (eps,z)
SOURCE_CONCLUSION: H(eps,z)=H~(eps,z) for all (eps,z) simultaneously, almost surely
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:base-circleavg-version
ROUTES: -
ROUTE_FOR: -
EDGE: ext:base-circleavg-version | source/secondary/0902.3842/tex/aop498.tex#prop-holder-proof@L643-L646 | two modifications equal almost surely at each rational point; continuity extends to all points
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S3 section 2 and S1-Q2 (AUTO-3 uniqueness lemma, about 20-40 lines). May coincide with a node of slice A for aux:circleAvgVersion: orchestrator to merge. Used by thick-point invariance under adding a continuous function and by identification of GHM T^alpha with thickPts of the chosen version.

NODE: ghm15:lem3.13#exponent-matching
KIND: step
TITLE: From the Holder form of HMP (gamma, eps, zeta) to the GHM form C abs(Delta)^((1-r)/2)/eps^(1/2), and probability tending to 1 as C -> infinity
STATEMENT_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-circle-cont@L1104-L1110
PROOF_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-circle-cont-proof@L1111-L1113
CONTRACT_ID: E.ghm15_lem3_13_exponent_matching
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a random constant M(gamma,epsilon,zeta) finite almost surely with the HMP Holder bound on B_R x (0,1]
SOURCE_QUANTIFIERS: r in (0,1) given; choose gamma=(1-r)/2 < 1/2, HMP epsilon=r/4, zeta>0
SOURCE_CONCLUSION: on {M<=C} the GHM modulus holds with the same C up to constants (the logarithmic factor and the exponent surplus r^(-(gamma+eps)+1/2) are absorbed); P(union over C of C~(C)) = 1 gives P(C~(C)) -> 1
CONSTANT_SCOPE: C and the constant absorbing the logarithm depend on r
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S3 holder_exponents: g+e = 1/2 - r/4 < 1/2. Monotone continuity of measure (C~(C) increasing in C). Elementary calculus below the threshold except for the exponent bookkeeping, kept because it fixes which HMP parameters are used.

NODE: ghm15:lem3.13#abscont-transfer
KIND: step
TITLE: Transfer from the zero-boundary GFF on B_rho(0) to the whole-plane GFF by mutual absolute continuity of the laws restricted to B_R(0)
STATEMENT_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-circle-cont@L1104-L1110
PROOF_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-circle-cont-proof@L1111-L1113
CONTRACT_ID: E.ghm15_lem3_13_abscont_transfer
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: rho>R>0; h whole-plane GFF; h0 zero-boundary GFF on B_rho(0); laws of h restricted to B_R(0) (mod constant) and of h0 restricted to B_R(0) mutually absolutely continuous
SOURCE_QUANTIFIERS: R, rho fixed
SOURCE_CONCLUSION: P(union over C of C~(C)) = 1 for the whole-plane field, from the same statement for the zero-boundary field
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:ig1-prop3.2
ROUTES: -
ROUTE_FOR: -
EDGE: ext:ig1-prop3.2 | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-circle-cont-proof@L1112-L1113 | Miller-Sheffield Prop 3.2 mutual absolute continuity of whole-plane and zero-boundary GFF on B_R
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-Q1/P1: the base has no absolute-continuity theorem and the circle average itself depends on the additive constant of the whole-plane field (the event C~ concerns increments only, but the statement for h_eps(z) itself needs h_1(0)=0 normalisation or Lemma 2.3 style differences); circles must lie in B_rho (rho>R+1).

NODE: ghm15:lem3.13#incr-var
KIND: step
TITLE: Whole-plane increment variance bound: Var(h_r(z)-h_s(w)) <= 2(abs(r-s)+abs(z-w))/min(r,s)
STATEMENT_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-circle-cont@L1104-L1110
PROOF_SOURCE: source/secondary/0902.3842/tex/aop498.tex#prop-holder-proof@L690-L725
CONTRACT_ID: E.ghm15_lem3_13_incr_var
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: h whole-plane GFF; r,s in (0,1]; z,w in B_R(0)
SOURCE_QUANTIFIERS: pointwise in (z,w,r,s)
SOURCE_CONCLUSION: E abs(h_r(z)-h_s(w))^2 <= C (abs((z,r)-(w,s))/(r wedge s))
CONSTANT_SCOPE: C absolute (or depends on R)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:ds11-circleavg-cov
ROUTES: -
ROUTE_FOR: -
EDGE: ext:ds11-circleavg-cov | source/secondary/0902.3842/tex/aop498.tex#prop-holder-proof@L652-L690 | covariance Cov(h_r(z),h_s(w)) = -log max(r,s,abs(z-w)) (+const); the difference of variances is bounded by the Lipschitz estimate of log
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S3 section 4.2 (G-C1 input; the HMP derivation uses -Delta^{-1} and harmonic extension on a domain, the whole-plane analogue is the explicit log kernel and needs no harmonic extension).

NODE: ghm15:lem3.13#incr-moment
KIND: step
TITLE: Gaussian alpha-th moments of increments: E abs(h_r(z)-h_s(w))^alpha <= C (abs(Delta)/(r wedge s))^(alpha/2)
STATEMENT_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-circle-cont@L1104-L1110
PROOF_SOURCE: source/secondary/0902.3842/tex/aop498.tex#prop-holder-proof@L715-L725
CONTRACT_ID: E.ghm15_lem3_13_incr_moment
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: increments are centred Gaussian (jointly Gaussian field)
SOURCE_QUANTIFIERS: alpha>1
SOURCE_CONCLUSION: E abs(h_r(z)-h_s(w))^alpha <= C_alpha (abs(Delta)/(r wedge s))^(alpha/2)
CONSTANT_SCOPE: C_alpha depends on alpha
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ghm15:lem3.13#incr-var, ext:standard-gaussian-moments
ROUTES: -
ROUTE_FOR: -
EDGE: ghm15:lem3.13#incr-var | source/secondary/0902.3842/tex/aop498.tex#prop-holder-proof@L715-L725 | second moment bound
EDGE: ext:standard-gaussian-moments | source/secondary/0902.3842/tex/aop498.tex#prop-holder-proof@L715-L725 | even/absolute moments of a centred Gaussian
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S3 G-C1 (about 80 lines).

NODE: ghm15:lem3.13#route-paper
KIND: route
TITLE: Lemma 3.13 via HMP Prop 2.1 (zero-boundary) plus absolute continuity (the paper route)
STATEMENT_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-circle-cont@L1104-L1110
PROOF_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-circle-cont-proof@L1111-L1113
CONTRACT_ID: E.ghm15_lem3_13_route_paper
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: as ghm15:lem3.13
SOURCE_QUANTIFIERS: as ghm15:lem3.13
SOURCE_CONCLUSION: as ghm15:lem3.13
CONSTANT_SCOPE: as ghm15:lem3.13
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: hmp10:prop2.1, ghm15:lem3.13#abscont-transfer, ghm15:lem3.13#exponent-matching
ROUTES: -
ROUTE_FOR: ghm15:lem3.13
EDGE: hmp10:prop2.1 | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-circle-cont-proof@L1112-L1112 | "follows from [HMP, Proposition 2.1]" for the zero-boundary GFF
EDGE: ghm15:lem3.13#abscont-transfer | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-circle-cont-proof@L1112-L1113 | "if h is whole-plane ... mutually absolutely continuous" 
EDGE: ghm15:lem3.13#exponent-matching | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-circle-cont-proof@L1112-L1113 | matches the HMP exponents to (1-r)/2 and r^(-1/2)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Source route; carries the whole-plane transfer gap (see ghm15:lem3.13#abscont-transfer, S3-Q1: the base lacks absolute continuity). Alternative: ghm15:lem3.13#route-direct.

NODE: ghm15:lem3.13#route-direct
KIND: route
TITLE: Lemma 3.13 for the whole-plane field directly, by modified Kolmogorov-Centsov on B_R x (0,1] with the whole-plane increment moments (no absolute continuity)
STATEMENT_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-circle-cont@L1104-L1110
PROOF_SOURCE: source/secondary/0902.3842/tex/aop498.tex#prop-holder-proof@L715-L725
CONTRACT_ID: E.ghm15_lem3_13_route_direct
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: as ghm15:lem3.13
SOURCE_QUANTIFIERS: as ghm15:lem3.13
SOURCE_CONCLUSION: as ghm15:lem3.13
CONSTANT_SCOPE: as ghm15:lem3.13
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ghm15:lem3.13#incr-moment, hmp10:lemA.4, ghm15:lem3.13#exponent-matching
ROUTES: -
ROUTE_FOR: ghm15:lem3.13
EDGE: ghm15:lem3.13#incr-moment | source/secondary/0902.3842/tex/aop498.tex#prop-holder-proof@L715-L725 | moment hypothesis of the modified KC lemma with alpha large (alpha > 6/r)
EDGE: hmp10:lemA.4 | source/secondary/0902.3842/tex/aop498.tex#prop-holder-proof@L721-L725 | applied with U=B_R(0), d=2, X = whole-plane circle average, alpha/2 = d+1+beta
EDGE: ghm15:lem3.13#exponent-matching | source/secondary/0902.3842/tex/aop498.tex#prop-holder-proof@L721-L725 | converts the output form to the GHM form and P -> 1
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Adopted route (S3 section 4.2, Q1 reading A): the proof of HMP Prop 2.1 only uses the increment moment bound, which holds verbatim for the whole-plane field. Not stated in the source; an additional route beside the source route (like AUTO-16 pattern).

NODE: ghm15:lem3.13
KIND: lemma
TITLE: GHM Lemma 3.13: continuity modulus of the circle-average process
STATEMENT_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-circle-cont@L1104-L1110
PROOF_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-circle-cont-proof@L1111-L1113
CONTRACT_ID: E.ghm15_lem3_13
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: rho>R>0; h zero-boundary GFF on B_rho(0) or whole-plane GFF (modelled: whole-plane, normalised h_1(0)=0, R1); (h_eps) circle-average process
SOURCE_QUANTIFIERS: R>0, r>0 fixed; exists a modification (H) such that for every C>1 the event C~(C,R,r) is defined by: for all eps,eps' in (0,1] with 1/2<=eps/eps'<=2 and all z,z' in B_R(0)
SOURCE_CONCLUSION: P(C~(C,R,r)) -> 1 as C -> infinity, where C~(C,R,r) = { abs(h_eps(z)-h_eps'(z')) <= C abs((z,eps)-(z',eps'))^((1-r)/2) / eps^(1/2) }
CONSTANT_SCOPE: C random-threshold only; R fixed before C
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, ext:base-circleavg-version, ghm15:version-unique
ROUTES: ghm15:lem3.13#route-paper, ghm15:lem3.13#route-direct
ROUTE_FOR: -
EDGE: asm:setting | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-circle-cont@L1104-L1110 | whole-plane GFF h of the setting (field part only; continuous part f does not enter)
EDGE: ext:base-circleavg-version | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-circle-cont@L1104-L1106 | the modification is the jointly continuous circle-average version (AUTO-3)
EDGE: ghm15:version-unique | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-circle-cont@L1104-L1106 | the bound for one continuous version transfers to any other (a.s. equal)
EDGE: ghm15:lem3.13#route-paper | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-circle-cont-proof@L1111-L1113 | source route
EDGE: ghm15:lem3.13#route-direct | source/secondary/0902.3842/tex/aop498.tex#prop-holder-proof@L715-L725 | whole-plane route avoiding absolute continuity
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Canonical: with hmp10:prop2.1 this is the circle-average continuity (2.11) consumed by slice B (spec section 9). Statement fixes R and r before C (S3 section 4.1 L3.13_wp). The use at (2.21) needs the extra argument of S3-P2/P3, owned by slice B.

NODE: ghm15:lem3.14#same-centre-bm
KIND: step
TITLE: At a fixed centre w, t -> h_{e^-t eps^(1-r)}(w) - h_{eps^(1-r)}(w) is standard BM, so abs(h_eps(w)-h_{eps^(1-r)}(w)) >= a log(1/eps) - C has probability << eps^(a^2/(2r))
STATEMENT_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-circle-shift@L1118-L1124
PROOF_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-circle-shift-proof@L1125-L1135
CONTRACT_ID: E.ghm15_lem3_14_same_centre_bm
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: h whole-plane GFF; w in B_R(0); eps in (0,1); a>0; r in (0,1)
SOURCE_QUANTIFIERS: time t = r log(1/eps)
SOURCE_CONCLUSION: P(abs(h_eps(w)-h_{eps^(1-r)}(w)) >= a log eps^-1 - C) = P(abs(B_{r log eps^-1}) >= a log eps^-1 - C) <= c_{a,C} eps^(a^2/(2r))
CONSTANT_SCOPE: implicit constant depends on a, C, r (S3-T5)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:ds11-circleavg-bm, ext:standard-gaussian-tail
ROUTES: -
ROUTE_FOR: -
EDGE: ext:ds11-circleavg-bm | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-circle-shift-proof@L1128-L1131 | "by the calculations in [shef-kpz, Section 3.1], B is a standard linear Brownian motion"
EDGE: ext:standard-gaussian-tail | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-circle-shift-proof@L1131-L1133 | Gaussian tail P(abs(N(0,1)) >= x) <= 2 exp(-x^2/2) with variance r log eps^-1
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Reused in ghm15:lem3.15#pairfree-second-term.

NODE: ghm15:lem3.14#shift-continuity
KIND: step
TITLE: On C~(C): abs(h_{eps^(1-r)}(z)-h_{eps^(1-r)}(w)) << 1 when abs(z-w)<=c eps
STATEMENT_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-circle-shift@L1118-L1124
PROOF_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-circle-shift-proof@L1126-L1127
CONTRACT_ID: E.ghm15_lem3_14_shift_continuity
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z,w in B_R(0), abs(z-w)<=c eps; C~(C) occurs
SOURCE_QUANTIFIERS: C,c fixed
SOURCE_CONCLUSION: abs(h_{eps^(1-r)}(z)-h_{eps^(1-r)}(w)) <= C c^((1-r)/2)
CONSTANT_SCOPE: depends on C, c, r
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ghm15:lem3.13
ROUTES: -
ROUTE_FOR: -
EDGE: ghm15:lem3.13 | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-circle-shift-proof@L1126-L1127 | event C~(C) with eps' = eps = eps^(1-r), abs(Delta)<=c eps gives (c eps)^((1-r)/2) / eps^((1-r)/2)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ghm15:lem3.14
KIND: lemma
TITLE: GHM Lemma 3.14: shifted-centre tail for the circle average at nearby points
STATEMENT_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-circle-shift@L1118-L1124
PROOF_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-circle-shift-proof@L1125-L1135
CONTRACT_ID: E.ghm15_lem3_14
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: rho>R>1; r in (0,1); h zero-boundary GFF on B_rho(0) or whole-plane GFF (modelled whole-plane); C~(C)=C~(C,R,r) as in Lemma 3.13
SOURCE_QUANTIFIERS: a>0, c>0, C fixed; z,w in B_R(0) with abs(z-w)<=c eps
SOURCE_CONCLUSION: P(abs(h_eps(w)-h_{eps^(1-r)}(z)) >= a log eps^-1 and C~(C)) <= K eps^(a^2/(2r)), K depending on c,C,R,r (and a)
CONSTANT_SCOPE: K depends only on c, C, R, r, a
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, ghm15:lem3.13, ghm15:lem3.14#shift-continuity, ghm15:lem3.14#same-centre-bm
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-circle-shift@L1118-L1124 | whole-plane GFF of the setting (field part)
EDGE: ghm15:lem3.13 | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-circle-shift-proof@L1126-L1127 | event C~(C) is the one of Lemma 3.13
EDGE: ghm15:lem3.14#shift-continuity | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-circle-shift-proof@L1126-L1127 | replace h_{eps^(1-r)}(z) by h_{eps^(1-r)}(w) at cost O(1) on C~(C)
EDGE: ghm15:lem3.14#same-centre-bm | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-circle-shift-proof@L1128-L1135 | tail of the same-centre difference, then the triangle inequality
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Consumed only by Lemma 3.15 route-paper (S3 section 4.4). Typo S3-T5: implicit constant also depends on a.

NODE: ghm15:lem3.15#net
KIND: step
TITLE: Finite net S_delta in B_R(0) of mesh delta^(1/(1-r)) with O(delta^(-2/(1-r))) points and replacement of arbitrary points by net points on C~(C)
STATEMENT_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-gff-cont-spread@L1139-L1145
PROOF_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-gff-cont-spread-proof@L1151-L1154
CONTRACT_ID: E.ghm15_lem3_15_net
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: R>0, r in (0,1/2), delta in (0,1); C~(C) occurs
SOURCE_QUANTIFIERS: for each z in B_R(0) there is z' in S_delta with abs(z-z')<=delta^(1/(1-r))
SOURCE_CONCLUSION: abs(h_delta(z)-h_delta(z')) <= C and abs(h_{delta^(1-r)}(z)-h_{delta^(1-r)}(z')) <= C (for small delta)
CONSTANT_SCOPE: depends on C, R, r
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ghm15:lem3.13
ROUTES: -
ROUTE_FOR: -
EDGE: ghm15:lem3.13 | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-gff-cont-spread-proof@L1153-L1154 | modulus on C~(C) gives the two displayed bounds for nearby points
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Spacing delta^(1/(1-r)) is chosen so that the modulus error is O(1) at scale delta^(1-r).

NODE: ghm15:lem3.15#paper-union
KIND: step
TITLE: Union bound over pairs (z,w) in S_delta^2 with abs(z-w)<=6 delta, failure delta^5 each, total << delta (literal count)
STATEMENT_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-gff-cont-spread@L1139-L1145
PROOF_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-gff-cont-spread-proof@L1148-L1167
CONTRACT_ID: E.ghm15_lem3_15_paper_union
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: S_delta as in the net step; per-pair bound delta^5 from Lemma 3.14 with a = sqrt(10 r)
SOURCE_QUANTIFIERS: delta small depending on r, C
SOURCE_CONCLUSION: P((C_delta')^c and C~(C)) << delta where C_delta' = { abs(h_delta(w)-h_{delta^(1-r)}(z)) <= 2 sqrt(10 r) log delta^-1 for all abs(z-w)<=2 delta in B_R(0) }
CONSTANT_SCOPE: implicit constant depends on C, R, r
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ghm15:lem3.14, ghm15:lem3.15#net
ROUTES: -
ROUTE_FOR: -
EDGE: ghm15:lem3.14 | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-gff-cont-spread-proof@L1148-L1150 | per-pair probability bound delta^(a^2/(2r)) = delta^5 with a = sqrt(10 r)
EDGE: ghm15:lem3.15#net | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-gff-cont-spread-proof@L1151-L1166 | reduction from arbitrary points to net points
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-F1. The source asserts the total failure probability << delta; the pair count is delta^(2-4/(1-r)) for a separated net (arbitrary nets: up to delta^(-4/(1-r))), giving exponent 7-4/(1-r) which is < 1 for r > 1/3, and delta^(5-4/(1-r)) < 1 for every r>0 without separation; the sequence zeta_n exists only for r < 3/8. FALSE as stated for r > 1/3. The lemma itself is true (repaired net: exponent 5+2r-2/(1-r) >= 2.006 for r<1/2, or ghm15:lem3.15#route-pairfree).

NODE: ghm15:lem3.15#pairfree-split
KIND: step
TITLE: Pair-free triangle split: abs(h_delta(w)-h_{delta^(1-r)}(z)) <= abs(h_delta(w)-h_delta(z)) + abs(h_delta(z)-h_{delta^(1-r)}(z))
STATEMENT_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-gff-cont-spread@L1139-L1145
PROOF_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-gff-cont-spread-proof@L1157-L1164
CONTRACT_ID: E.ghm15_lem3_15_pairfree_split
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: abs(z-w)<=2 delta; z,w in B_R(0)
SOURCE_QUANTIFIERS: pointwise
SOURCE_CONCLUSION: the discrepancy of Lemma 3.15 is bounded by a same-scale term (two centres) plus a same-centre term (two scales)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Adopted route AUTO-16 / S3 section 4.4 (ii); not in the source.

NODE: ghm15:lem3.15#pairfree-first-term
KIND: step
TITLE: Same-scale term: P(abs(h_delta(w)-h_delta(z)) >= (3/2) sqrt(10 r) log delta^-1 ... ) is superpolynomially small (variance <= 8)
STATEMENT_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-gff-cont-spread@L1139-L1145
PROOF_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-gff-cont-spread-proof@L1157-L1164
CONTRACT_ID: E.ghm15_lem3_15_pairfree_first_term
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: abs(z-w)<=2 delta; z,w in B_R(0)
SOURCE_QUANTIFIERS: pointwise, then union over the net
SOURCE_CONCLUSION: Var(h_delta(w)-h_delta(z)) <= 2(4 delta)/delta = 8, so P(abs(...) >= x log delta^-1) <= 2 exp(-x^2 (log delta^-1)^2/16)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ghm15:lem3.13#incr-var, ext:standard-gaussian-tail
ROUTES: -
ROUTE_FOR: -
EDGE: ghm15:lem3.13#incr-var | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-gff-cont-spread-proof@L1157-L1160 | increment variance bound with abs(r-s)=0 and abs(z-w)<=2 delta
EDGE: ext:standard-gaussian-tail | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-gff-cont-spread-proof@L1157-L1160 | Gaussian tail with variance 8
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Adopted route (S3 section 4.4 (ii)).

NODE: ghm15:lem3.15#pairfree-second-term
KIND: step
TITLE: Same-centre term: P(abs(h_delta(z)-h_{delta^(1-r)}(z)) >= a log delta^-1) << delta^(a^2/(2r)) with a = 3 sqrt(10 r), exponent 45 > 2/(1-r)
STATEMENT_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-gff-cont-spread@L1139-L1145
PROOF_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-circle-shift-proof@L1128-L1135
CONTRACT_ID: E.ghm15_lem3_15_pairfree_second_term
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z in net; a=3 sqrt(10 r)
SOURCE_QUANTIFIERS: pointwise at net point
SOURCE_CONCLUSION: P(abs(B_{r log delta^-1}) >= a log delta^-1) <= 2 delta^(a^2/(2r)) = 2 delta^45
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ghm15:lem3.14#same-centre-bm
ROUTES: -
ROUTE_FOR: -
EDGE: ghm15:lem3.14#same-centre-bm | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-circle-shift-proof@L1128-L1135 | the same-centre Brownian tail with C=0
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Adopted route (S3 section 4.4 (ii)).

NODE: ghm15:lem3.15#pairfree-union
KIND: step
TITLE: Pair-free union bound over the net S_delta (size delta^(-2/(1-r))) and net pairs: failure << delta; margin 45 vs 2/(1-r) <= 4
STATEMENT_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-gff-cont-spread@L1139-L1145
PROOF_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-gff-cont-spread-proof@L1155-L1166
CONTRACT_ID: E.ghm15_lem3_15_pairfree_union
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: S_delta net; the two terms above
SOURCE_QUANTIFIERS: delta small depending on r, C
SOURCE_CONCLUSION: P((C_delta')^c and C~(C)) << delta with the constant 3 sqrt(10 r) (can even be improved)
CONSTANT_SCOPE: implicit constant depends on C, R, r
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ghm15:lem3.15#pairfree-split, ghm15:lem3.15#pairfree-first-term, ghm15:lem3.15#pairfree-second-term, ghm15:lem3.15#net
ROUTES: -
ROUTE_FOR: -
EDGE: ghm15:lem3.15#pairfree-split | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-gff-cont-spread-proof@L1157-L1164 | decomposition
EDGE: ghm15:lem3.15#pairfree-first-term | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-gff-cont-spread-proof@L1157-L1164 | first term
EDGE: ghm15:lem3.15#pairfree-second-term | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-gff-cont-spread-proof@L1157-L1164 | second term
EDGE: ghm15:lem3.15#net | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-gff-cont-spread-proof@L1151-L1166 | passage from the net to all points of B_R(0) on C~(C)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Adopted route AUTO-16 (S3 section 4.4 (ii)); no pair count, so F1 does not arise.

NODE: ghm15:lem3.15#route-paper
KIND: route
TITLE: Lemma 3.15 by the literal union bound over net pairs (the paper route)
STATEMENT_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-gff-cont-spread@L1139-L1145
PROOF_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-gff-cont-spread-proof@L1146-L1167
CONTRACT_ID: E.ghm15_lem3_15_route_paper
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: as ghm15:lem3.15
SOURCE_QUANTIFIERS: as ghm15:lem3.15
SOURCE_CONCLUSION: as ghm15:lem3.15
CONSTANT_SCOPE: as ghm15:lem3.15
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ghm15:lem3.15#paper-union
ROUTES: -
ROUTE_FOR: ghm15:lem3.15
EDGE: ghm15:lem3.15#paper-union | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-gff-cont-spread-proof@L1155-L1167 | discrete-good event (C_delta') with failure probability << delta
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-F1: the union bound over net pairs is false as stated for r > 1/3 (see ghm15:lem3.15#paper-union). The route is retained as the source route; the repaired-net variant (S3 section 4.4 (i), exponent 5+2r-2/(1-r) >= 2.006 on (0,1/2)) is a local repair of this route.

NODE: ghm15:lem3.15#route-pairfree
KIND: route
TITLE: Lemma 3.15 by the pair-free triangle split (adopted re-route, AUTO-16)
STATEMENT_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-gff-cont-spread@L1139-L1145
PROOF_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-gff-cont-spread-proof@L1157-L1164
CONTRACT_ID: E.ghm15_lem3_15_route_pairfree
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: as ghm15:lem3.15
SOURCE_QUANTIFIERS: as ghm15:lem3.15
SOURCE_CONCLUSION: as ghm15:lem3.15
CONSTANT_SCOPE: as ghm15:lem3.15
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ghm15:lem3.15#pairfree-union
ROUTES: -
ROUTE_FOR: ghm15:lem3.15
EDGE: ghm15:lem3.15#pairfree-union | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-gff-cont-spread-proof@L1155-L1167 | discrete-good event (C_delta') with failure probability << delta
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-16 re-route beside the literal route; keeps rho in (0,1/2). Not in the source.

NODE: ghm15:lem3.15#interpolate
KIND: step
TITLE: Interpolation from the discrete scales zeta_n to all delta in (0,eps], with zeta_n = n^-q, q in (1,(1-r)/r), and union over n >= n_eps
STATEMENT_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-gff-cont-spread@L1139-L1145
PROOF_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-gff-cont-spread-proof@L1169-L1187
CONTRACT_ID: E.ghm15_lem3_15_interpolate
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: discrete-good events C_delta' with P((C_delta')^c and C~(C)) << delta; C~(C) with P -> 1 as C -> infinity
SOURCE_QUANTIFIERS: r in (0,1/2) (window for q nonempty iff r<1/2); eps in (0,1); n_eps = greatest n with zeta_n >= eps^(1-r)
SOURCE_CONCLUSION: C~(C) cap bigcap_{n>=n_eps} C_{zeta_n}' subset C_eps, and P(C~(C) cap bigcap_n C_{zeta_n}') = P(C~(C)) - o_eps(1); consequently P(C_eps) -> 1 as eps -> 0
CONSTANT_SCOPE: q depends on r; implicit constants depend on C, R, r
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ghm15:lem3.13
ROUTES: -
ROUTE_FOR: -
EDGE: ghm15:lem3.13 | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-gff-cont-spread-proof@L1181-L1186 | modulus on C~(C) for abs(h_delta(w)-h_{zeta_n}(w)) <= C o_eps(1) and the analogue at scale delta^(1-r)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S3-T6: zeta_n=n^-q with q in (1,(1-r)/r) satisfies the two limits iff q<(1-r)/r (first) and q<1/r (second); summability iff q>1; window nonempty iff r<1/2. S3-T3: "liminf over zeta->0" should read eps->0. Together with ghm15:lem3.15 conclusion this is the passage "from a discrete net to all delta" (a union-bound closure over scales).

NODE: ghm15:lem3.15
KIND: lemma
TITLE: GHM Lemma 3.15: spread of circle averages across nearby centres and scales delta, delta^(1-r)
STATEMENT_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-gff-cont-spread@L1139-L1145
PROOF_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-gff-cont-spread-proof@L1146-L1187
CONTRACT_ID: E.ghm15_lem3_15
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: rho>R>0; h zero-boundary GFF on B_rho(0) or whole-plane GFF (modelled whole-plane); r in (0,1/2)
SOURCE_QUANTIFIERS: R>0 and r in (0,1/2) fixed; eps in (0,1); C_eps(R,r) := { for all delta in (0,eps] and all z,w in B_R(0) with abs(z-w)<=2 delta }
SOURCE_CONCLUSION: P(C_eps) -> 1 as eps -> 0, where C_eps = { abs(h_delta(w)-h_{delta^(1-r)}(z)) <= 3 sqrt(10 r) log delta^-1 }
CONSTANT_SCOPE: none (R, r fixed before eps)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, ghm15:lem3.13, ghm15:lem3.15#interpolate
ROUTES: ghm15:lem3.15#route-paper, ghm15:lem3.15#route-pairfree
ROUTE_FOR: -
EDGE: asm:setting | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-gff-cont-spread@L1139-L1145 | whole-plane GFF h of the setting (field part)
EDGE: ghm15:lem3.13 | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-gff-cont-spread-proof@L1147-L1148 | event C~(C), C chosen after the limit
EDGE: ghm15:lem3.15#interpolate | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-gff-cont-spread-proof@L1169-L1187 | closure over scales once the discrete-good event has failure probability << delta
EDGE: ghm15:lem3.15#route-paper | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-gff-cont-spread-proof@L1146-L1167 | source route to the discrete-good event (carries S3-F1)
EDGE: ghm15:lem3.15#route-pairfree | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-gff-cont-spread-proof@L1157-L1164 | AUTO-16 route to the discrete-good event
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Canonical: consumed by lem:2.3 (slice B). The routes supply the discrete-good estimate (C_delta') failure << delta that ghm15:lem3.15#interpolate consumes; DEPS lists the shared parts. Lemma 2.3 needs a.s. with fixed rho and countable R (S1-P5, S3-T8), owned by B.

NODE: ghm15:def-perfect
KIND: definition
TITLE: Perfect points: scales eps_n=1/n!, events E_{z,j}, F_{z,j}, E^n(z), squares S_n(z), sets D_n, D_n^*, and P^alpha(h,A)
STATEMENT_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#def-perfect@L1345-L1358
PROOF_SOURCE: -
CONTRACT_ID: E.ghm15_def_perfect
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: alpha>0 (alpha=0 and alpha<0 by reductions); A closed subset of [0,1]^2; h with continuous circle-average version H; eps_n=1/n!, t_n=log n!
SOURCE_QUANTIFIERS: z in the square-centre sets D~_n; j,n natural numbers
SOURCE_CONCLUSION: E_{z,j}: sup over eps in [eps_{j+1},eps_j] of abs(h_eps(z)-h_{eps_j}(z)-alpha(log eps^-1-log eps_j^-1)) <= sqrt(log eps_{j+1}^-1 - log eps_j^-1); F_{z,j}: abs(h_eps(z)-h_{eps_j}(z)) <= log eps^-1 - log eps_j^-1 + 1 for all eps<=eps_j; E^n(z)=F_{z,n+1} cap bigcap_{j<=n}E_{z,j}; S_n(z) square of side eps_n; D_n = centres with S_n(z) cap A nonempty; D_n^* = those with E^n(z); P^alpha = bigcap_k closure(bigcup_{n>=k} bigcup_{z in D_n^*} S_n(z))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, ext:base-circleavg-version
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#def-perfect@L1345-L1348 | field h with circle averages
EDGE: ext:base-circleavg-version | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#def-perfect@L1345-L1348 | events are expressed through the continuous version, measurable by continuity (supremum over rationals)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Source squares are closed and "intersect only along their boundaries"; S3-P4: use half-open squares in the definition of nu_n (so that they partition and E nu_n(A)=mu(A)) and closed squares in P^alpha. HMP normalisation sqrt(2a)=alpha, a=alpha^2/2. Convention for log: eps_{j+1}^-1/eps_j^-1 = j+1.

NODE: ghm15:lem4.5#cone-event
KIND: step
TITLE: Cone event: P(F_{z,n+1}) >= c > 0, with c uniform in n and z (BM stays in abs(B_t) <= t+1 for all t>=0)
STATEMENT_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-1pt@L1363-L1369
PROOF_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-1pt-proof@L1370-L1380
CONTRACT_ID: E.ghm15_lem4_5_cone_event
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: B(t)=h_{e^-t eps_{n+1}}(z)-h_{eps_{n+1}}(z) standard BM
SOURCE_QUANTIFIERS: uniform in z and n
SOURCE_CONCLUSION: P(F_{z,n+1}) >= c > 0
CONSTANT_SCOPE: c absolute
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:ds11-circleavg-bm, ext:standard-bm-tube, ext:standard-borel-cantelli
ROUTES: -
ROUTE_FOR: -
EDGE: ext:ds11-circleavg-bm | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-1pt-proof@L1371-L1372 | log-scale circle average is a standard BM; the event only concerns increments after time t_{n+1}
EDGE: ext:standard-bm-tube | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-1pt-proof@L1376-L1377 | positivity of a cone/tube event on [0,T0] by the support theorem, combined with the Markov property
EDGE: ext:standard-borel-cantelli | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-1pt-proof@L1376-L1377 | almost sure B_t/t -> 0 controls the tail beyond T0
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Source writes "P(F_j(z)) >= 1" (typo for >= c, i.e. "succeq 1"); S3 G-A2c (120-200 lines).

NODE: ghm15:lem4.5#product
KIND: step
TITLE: Independent-increments product: P(E^n(z)) = P(F_{n+1}) prod_{j<=n} P(E_{z,j}) >= eps_n^(alpha^2/2+o_n(1)), uniformly in z
STATEMENT_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-1pt@L1363-L1369
PROOF_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-1pt-proof@L1370-L1380
CONTRACT_ID: E.ghm15_lem4_5_product
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: events E_{z,j} (j<=n) and F_{z,n+1} live on disjoint time intervals of one BM
SOURCE_QUANTIFIERS: uniform in z in D~_n
SOURCE_CONCLUSION: P(E^n(z)) >= eps_n^(alpha^2/2+o_n(1)); o_n(1) uniform in z; the j=1 term (T=log 2<1) is handled separately
CONSTANT_SCOPE: o_n(1) depends on alpha only
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: hmp10:lemA.3, ghm15:lem4.5#cone-event, ext:ds11-circleavg-bm
ROUTES: -
ROUTE_FOR: -
EDGE: hmp10:lemA.3 | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-1pt-proof@L1372-L1375 | each factor: P(E_{z,j}) >= (eps_{j+1}/eps_j)^(alpha^2/2+o_j(1)) with T=log eps_{j+1}^-1 - log eps_j^-1 = log(j+1), mu=alpha
EDGE: ghm15:lem4.5#cone-event | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-1pt-proof@L1375-L1377 | factor P(F_{n+1})
EDGE: ext:ds11-circleavg-bm | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-1pt-proof@L1371-L1377 | Markov property / independent increments of the BM over disjoint time intervals
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Arithmetic: sum_j [ (alpha^2/2) log(j+1) + log C^-1 + o(...) ] = (alpha^2/2 + o(1)) log n! since log C^-n / log n! -> 0 slowly (0.37 at n=10^4, S3 perfect_point_arith). S3-P8: alpha=0 uses P(max abs(B)<=sqrt T)>=c in place of A.3.

NODE: ghm15:lem4.5
KIND: lemma
TITLE: GHM Lemma 4.5 (= HMP one-point estimate): P(E^n(z)) >= eps_n^(alpha^2/2+o_n(1)) uniformly in z
STATEMENT_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-1pt@L1363-L1369
PROOF_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-1pt-proof@L1370-L1380
CONTRACT_ID: E.ghm15_lem4_5
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z in D~_n, n natural; alpha>0 (extended to alpha in [-2,2] by sign/zero reductions)
SOURCE_QUANTIFIERS: o_n(1) uniform in z in D~_n
SOURCE_CONCLUSION: P(E^n(z)) >= eps_n^(alpha^2/2+o_n(1))
CONSTANT_SCOPE: o_n(1) depends on alpha only
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, ghm15:def-perfect, ghm15:lem4.5#product
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-1pt@L1363-L1369 | field h
EDGE: ghm15:def-perfect | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-1pt@L1363-L1369 | events E^n(z)
EDGE: ghm15:lem4.5#product | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-1pt-proof@L1372-L1380 | the product bound
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: GHM numbering Lemma 4.5 (G:L1363, S3 section 1).

NODE: ghm15:lem4.6
KIND: lemma
TITLE: GHM Lemma 4.6 (= HMP Lemma 3.3): two-point estimate for perfect events
STATEMENT_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-2pt@L1384-L1393
PROOF_SOURCE: source/secondary/0902.3842/tex/aop498.tex#lem-two-point-proof@L1072-L1133
CONTRACT_ID: E.ghm15_lem4_6
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: C>0 depending only on D and alpha; l natural; z,w in [0,1]^2 with w in S_l(z)\S_{l+1}(z); n>=l
SOURCE_QUANTIFIERS: exists C; for all l,z,w,n
SOURCE_CONCLUSION: P(E^n(z) cap E^n(w)) <= C^l beta_l^(-alpha^2/2) eps_l^(-alpha^2/2) P(E^n(z)) P(E^n(w)), beta_l=prod_{k<=l} exp((1/2) sqrt(log k))
CONSTANT_SCOPE: C depends only on the domain and alpha
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, ghm15:def-perfect, hmp10:lem3.3
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-2pt@L1384-L1393 | field h
EDGE: ghm15:def-perfect | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-2pt@L1384-L1393 | events E^n
EDGE: hmp10:lem3.3 | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-2pt@L1383-L1384 | "The following is a restatement of [HMP, Lemma 3.3]"
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: alpha in [-2,2] suffices (S3-T4: a=alpha^2/2<=2).

NODE: ghm15:lem4.6#distance-form
KIND: step
TITLE: Distance form of the two-point estimate: ratio <= abs(z-w)^(-alpha^2/2+o(1)) with o(1) depending only on abs(z-w) (l determined by abs(z-w)_inf)
STATEMENT_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-2pt@L1395-L1403
PROOF_SOURCE: review/source-audit/S3.md#sec3.4@L116-L159
CONTRACT_ID: E.ghm15_lem4_6_distance_form
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z,w centres, l with w in S_l(z)\S_{l+1}(z)
SOURCE_QUANTIFIERS: pointwise
SOURCE_CONCLUSION: P(E^n(z) cap E^n(w))/(P(E^n(z))P(E^n(w))) <= abs(z-w)^(-alpha^2/2+o_{abs(z-w)}(1)); eps_l = abs(z-w)^(1+o(1)), beta_l = abs(z-w)^(o(1))
CONSTANT_SCOPE: o(1) depends on abs(z-w) only (S3-P10)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ghm15:lem4.6
ROUTES: -
ROUTE_FOR: -
EDGE: ghm15:lem4.6 | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-2pt@L1395-L1403 | the two-point estimate in the (l,C^l,beta_l,eps_l) form
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Log-scale arithmetic (S3 perfect_point_arith: log eps_l/log abs(z-w) in [0.9974,0.9997] at l=500; C^l, beta_l = eps_l^(-o(1))); consumed with abs(z-w)^(-o(1)) <= C_eta abs(z-w)^(-eta).

NODE: ghm15:thm4.1.lower#reduce
KIND: step
TITLE: Reductions of the lower bound: compact K in A with H^d(K)>0 for rational d<dim A, dyadic square piece translated to [0,1]^2, sign flip for alpha<0, alpha=0 branch
STATEMENT_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#thm-thick-intersect@L1256-L1258
PROOF_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#sec-thick-lower@L1343-L1344
CONTRACT_ID: E.ghm15_thm4_1_lower_reduce
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A Borel; alpha in [-2,2]; d rational < dim_H A; h normalised whole-plane GFF
SOURCE_QUANTIFIERS: for each rational d<dim_H A there is a compact K subset of A with H^d(K)>0 and a unit-square piece K' with H^d(K')>0
SOURCE_CONCLUSION: suffices: for every rational d<dim_H A and every rational b<d-alpha^2/2, a.s. dim_H(T^alpha cap K') >= b, with K' subset of [0,1]^2 compact; alpha<0 via h -> -h (T^-alpha(-h)=T^alpha(h)); alpha=0 with the tube constant in place of the drifted bound; translation to [0,1]^2 uses translation invariance of the GFF modulo constants
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:standard-frostman-borel, ext:standard-hausdorff-measure, ext:ds11-wpgff-affine-invariance, ghm15:version-unique
ROUTES: -
ROUTE_FOR: -
EDGE: ext:standard-frostman-borel | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#thm-thick-intersect@L1256-L1258 | replaces [Peres, Thm B.2.5] (closed subset of Hausdorff dimension >= d) by Davies: compact subset of positive H^d measure
EDGE: ext:standard-hausdorff-measure | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#sec-thick-lower@L1343-L1344 | countable stability: one of countably many dyadic unit-square pieces has positive H^d measure
EDGE: ext:ds11-wpgff-affine-invariance | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#sec-thick-lower@L1343-L1344 | translation (and scaling) invariance of the normalised whole-plane GFF modulo constants; thick points unchanged by constants
EDGE: ghm15:version-unique | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#sec-thick-lower@L1343-L1344 | invariance of T^alpha under the transformations needs the version to be canonical
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-Q1/Q2/Q3 and G-A1 (about 200-300 lines): the source proves the zero-boundary statement for alpha>0 and A closed (A closed is needed because P^alpha subset A requires closedness); the whole-plane normalised statement for alpha in [-2,2] is proved directly (AUTO-17), without local absolute continuity (footnote tex:L386 of our paper). Frostman interface: compact K, not the frostman_borel form with mu(A^c)=0 (S3-Q3, AUTO-17).

NODE: ghm15:thm4.1.lower#frostman-energy
KIND: step
TITLE: Frostman measure on K' with mu(B(x,r)) <= C r^d, finite energy I_{d'}(mu) for d'<d, and the two-term splitting inequality (a+b<=d)
STATEMENT_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#thm-thick-intersect@L1248-L1254
PROOF_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#lower-proof@L1406-L1419
CONTRACT_ID: E.ghm15_thm4_1_lower_frostman_energy
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: K' compact subset of [0,1]^2 with H^d(K')>0; centres z,w of squares S_n; abs(x-y) <= (1+sqrt 2) abs(z-w) for x in S_n(z), y in S_n(w)
SOURCE_QUANTIFIERS: a,b>=0 with a+b<=d
SOURCE_CONCLUSION: finite measure mu != 0 with mu(B(x,r)) <= C r^d; sum_{z != w} abs(z-w)^(-a) int int abs(x-y)^(-b) dmu dmu + sum_z eps_n^(-a) int int abs(x-y)^(-b) dmu dmu << 1 (n-independent)
CONSTANT_SCOPE: implicit constants depend on d, mu
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:standard-frostman-borel
ROUTES: -
ROUTE_FOR: -
EDGE: ext:standard-frostman-borel | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#lower-proof@L1406-L1409 | Frostman lemma for the compact set (finite energy at exponents below d)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S3-P13: a Frostman measure with mu(B(x,r))<=C r^d has finite energy only for exponents d'<d; the final exponent d-alpha^2/2 is a supremum over d anyway. S3 energy_split: abs(x-y)^-d >= (1+sqrt 2)^-d abs(z-w)^-a abs(x-y)^-b (G-A6a).

NODE: ghm15:thm4.1.lower#moments
KIND: step
TITLE: Moments of nu_n: E nu_n(A)=1 (half-open squares), E nu_n(A)^2 <= K, E I_b(nu_n) <= K for b<d'-alpha^2/2
STATEMENT_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#lower-proof@L1421-L1445
PROOF_SOURCE: review/source-audit/S3.md#sec3.4@L116-L159
CONTRACT_ID: E.ghm15_thm4_1_lower_moments
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: nu_n(dx)=sum_z 1_{E^n(z)} 1_{S_n(z)}(x)/P(E^n(z)) mu(dx); half-open squares S_n(z)
SOURCE_QUANTIFIERS: b < d' - alpha^2/2 - eta for some eta>0; n>=1
SOURCE_CONCLUSION: E nu_n(K') = 1; E nu_n(K')^2 <= K; E I_b(nu_n) <= K, K independent of n
CONSTANT_SCOPE: K depends on alpha, d', b, mu
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ghm15:lem4.5, ghm15:lem4.6#distance-form, ghm15:thm4.1.lower#frostman-energy, ghm15:def-perfect
ROUTES: -
ROUTE_FOR: -
EDGE: ghm15:lem4.5 | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#lower-proof@L1429-L1445 | diagonal terms: 1/P(E^n(z)) <= eps_n^(-alpha^2/2-o(1))
EDGE: ghm15:lem4.6#distance-form | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#lower-proof@L1429-L1445 | off-diagonal terms: ratio <= abs(z-w)^(-alpha^2/2+o(1))
EDGE: ghm15:thm4.1.lower#frostman-energy | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#lower-proof@L1417-L1419 | (frostman-2terms) with b=0, resp. b>0, bounds both sums
EDGE: ghm15:def-perfect | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#lower-proof@L1421-L1428 | events E^n(z) and squares
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S3-P4 (closed squares make E nu_n(A)=2 when mu charges grid lines), S3-T2 (display typo dnu_n should be dmu in the diagonal term of E I_b(nu_n)); S3 section 3.4 step 6 (G-A6b, 500-800 lines with the splitting).

NODE: ghm15:thm4.1.lower#energy-dim
KIND: step
TITLE: Energy method: nu(P^alpha)>0 and I_b(nu)<infinity imply dim_H P^alpha >= b ([Peres-Moerters Thm 4.27])
STATEMENT_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#lower-proof@L1449-L1449
PROOF_SOURCE: review/source-audit/S3.md#sec3.4@L116-L159
CONTRACT_ID: E.ghm15_thm4_1_lower_energy_dim
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: nu finite Borel measure with nu(P)>0 and I_b(nu)<infinity
SOURCE_QUANTIFIERS: b>0
SOURCE_CONCLUSION: dim_H(P) >= b
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:standard-mass-distribution, ext:standard-hausdorff-measure
ROUTES: -
ROUTE_FOR: -
EDGE: ext:standard-mass-distribution | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#lower-proof@L1449-L1449 | cited [Peres-Moerters, Thm 4.27]; derived from the mass distribution principle after restricting nu to {x : nu(B(x,r)) <= r^b for r<=r_0} (Egorov-type) and a factor 2 for centres off it
EDGE: ext:standard-hausdorff-measure | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#lower-proof@L1449-L1449 | dimension via Hausdorff measure/content
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-G-A9: cited without proof; not in Mathlib (150-250 lines from the mass distribution principle).

NODE: ghm15:thm4.1.lower#positive-prob
KIND: step
TITLE: Positive probability of the lower bound: P(dim_H(T^alpha cap K') >= b) > 0
STATEMENT_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#lower-proof@L1445-L1449
PROOF_SOURCE: review/source-audit/S3.md#sec3.4@L116-L159
CONTRACT_ID: E.ghm15_thm4_1_lower_positive_prob
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: moments of nu_n as above; K' compact subset of A
SOURCE_QUANTIFIERS: b<d'-alpha^2/2
SOURCE_CONCLUSION: P(dim_H(T^alpha cap K') >= b) > 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ghm15:thm4.1.lower#moments, hmp10:lem3.4, hmp10:lem3.2, ghm15:thm4.1.lower#energy-dim
ROUTES: -
ROUTE_FOR: -
EDGE: ghm15:thm4.1.lower#moments | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#lower-proof@L1445-L1447 | moment bounds feed the weak-limit lemma
EDGE: hmp10:lem3.4 | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#lower-proof@L1445-L1447 | "usual argument (proof of [HMP, Lemma 3.4])": weak limit nu on P^alpha with finite energy and positive mass, with positive probability
EDGE: hmp10:lem3.2 | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#lower-proof@L1356-L1359 | P^alpha subset T^alpha pathwise; K' closed so P^alpha subset K' (eqn-perfect-contain)
EDGE: ghm15:thm4.1.lower#energy-dim | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#lower-proof@L1449-L1449 | finite energy => dimension >= b
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ghm15:lem4.2#cm-shift
KIND: step
TITLE: Shift invariance: for f in the Cameron-Martin directions (continuous), T^alpha(h+f) = T^alpha(h) because circleAverage(f; z, eps) -> f(z)
STATEMENT_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-zero-one@L1261-L1263
PROOF_SOURCE: review/source-audit/S3.md#sec3.5@L160-L174
CONTRACT_ID: E.ghm15_lem4_2_cm_shift
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: f continuous bounded (log-potential of a mean-zero test function); H_{h+f}=H_h + circleAverage(f) - circleAverage(f;0,1) a.s. everywhere
SOURCE_QUANTIFIERS: pointwise in omega
SOURCE_CONCLUSION: T^alpha(h+f)=T^alpha(h) for every omega
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ghm15:version-unique, ext:base-circleavg-version
ROUTES: -
ROUTE_FOR: -
EDGE: ghm15:version-unique | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-zero-one@L1264-L1266 | identifies the continuous version of h+f with H_h + continuous part
EDGE: ext:base-circleavg-version | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-zero-one@L1264-L1266 | continuous version for the field and for continuous functions (circleAverage of a continuous function is continuous)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S3 section 3.5 (b), G-A10 and S3 section 5 (shared with thick points of g+f vs g).

NODE: ghm15:lem4.2#cm-saturation
KIND: step
TITLE: Saturation: G* = union over rational combinations s of (G+s) is measurable, exactly invariant, P(G*)>=P(G)>0, hence P(G*)=1; and G* is contained in {dim >= b} up to a null set
STATEMENT_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-zero-one@L1261-L1263
PROOF_SOURCE: review/source-audit/S3.md#sec3.5@L160-L174
CONTRACT_ID: E.ghm15_lem4_2_cm_saturation
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: G = limsup G_n measurable with P(G)>0 on which dim(T^alpha cap K') >= b follows deterministically; countable group S of rational combinations sum q_k K(.,i_k)
SOURCE_QUANTIFIERS: countable index family of mean-zero pairings; X_i = <h,psi_i>
SOURCE_CONCLUSION: for each b: P(dim_H(T^alpha cap K') >= b) > 0 implies dim_H(T^alpha cap K') >= b almost surely (outer-measure a.e.)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:base-zero-one-ratshift, ghm15:lem4.2#cm-shift
ROUTES: -
ROUTE_FOR: -
EDGE: ext:base-zero-one-ratshift | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-zero-one@L1264-L1266 | Cameron-Martin 0-1 law for centred Gaussian processes: P(X in A) in {0,1} for A invariant under rational shifts
EDGE: ghm15:lem4.2#cm-shift | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-zero-one@L1264-L1266 | G* is contained in {dim>=b} up to a null set by shift invariance
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S3 section 3.5 (a)(c) and G-A10 (350-550 lines): avoids both the ONB and the measurability of {dim(T cap A) >= b}.

NODE: ghm15:lem4.2#route-paper
KIND: route
TITLE: Zero-one law by Hewitt-Savage on an orthonormal-basis expansion (the paper route)
STATEMENT_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-zero-one@L1261-L1263
PROOF_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-zero-one@L1264-L1266
CONTRACT_ID: E.ghm15_lem4_2_route_paper
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: as ghm15:lem4.2
SOURCE_QUANTIFIERS: as ghm15:lem4.2
SOURCE_CONCLUSION: as ghm15:lem4.2
CONSTANT_SCOPE: as ghm15:lem4.2
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:standard-hewitt-savage
ROUTES: -
ROUTE_FOR: ghm15:lem4.2
EDGE: ext:standard-hewitt-savage | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-zero-one@L1265-L1266 | finite permutations of the iid coefficients a_j in h=sum a_j f_j do not change T^alpha or the dimensions
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-Q6/section 3.5: (i) no canonical orthonormal basis in the whole-plane setting (IsWholePlaneGFF is stated through mean-zero pairings); (ii) measurability of {dim(T^alpha cap A) >= b} is not addressed (analytic sets, Davies) and is needed to invoke Hewitt-Savage. The statement itself (dim a.s. constant) is correct for the zero-boundary field. Hewitt-Savage is also Kolmogorov-style input.

NODE: ghm15:lem4.2#route-cm
KIND: route
TITLE: Zero-one law by the Cameron-Martin 0-1 law with shift saturation (adopted, AUTO-18)
STATEMENT_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-zero-one@L1261-L1263
PROOF_SOURCE: review/source-audit/S3.md#sec3.5@L160-L174
CONTRACT_ID: E.ghm15_lem4_2_route_cm
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: as ghm15:lem4.2
SOURCE_QUANTIFIERS: as ghm15:lem4.2
SOURCE_CONCLUSION: as ghm15:lem4.2
CONSTANT_SCOPE: as ghm15:lem4.2
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ghm15:lem4.2#cm-saturation
ROUTES: -
ROUTE_FOR: ghm15:lem4.2
EDGE: ghm15:lem4.2#cm-saturation | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-zero-one@L1264-L1266 | G* saturation yields the a.s. statement without measurability of the dimension event
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-18 re-route beside the source route. Statement shape: positive probability => almost sure (not "a.s. constant").

NODE: ghm15:lem4.2
KIND: lemma
TITLE: GHM Lemma 4.2: zero-one law for the dimension of T^alpha cap A
STATEMENT_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-zero-one@L1261-L1263
PROOF_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-zero-one@L1264-L1266
CONTRACT_ID: E.ghm15_lem4_2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting of GHM Thm 4.1 (zero-boundary GFF on simply connected D, A deterministic Borel); modelled: normalised whole-plane GFF, A compact in [0,1]^2, alpha in [-2,2]
SOURCE_QUANTIFIERS: alpha, A fixed; constants a, a^ deterministic
SOURCE_CONCLUSION: there are deterministic constants a,a^ >= 0 with dim_H(T^alpha cap A) = a and dim_H(T^^alpha cap A) = a^ almost surely; consumed form: for each b, P(dim_H(T^alpha cap A) >= b) > 0 implies dim_H(T^alpha cap A) >= b a.s.
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, ghm15:version-unique
ROUTES: ghm15:lem4.2#route-paper, ghm15:lem4.2#route-cm
ROUTE_FOR: -
EDGE: asm:setting | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-zero-one@L1261-L1263 | whole-plane GFF h of the setting (field part)
EDGE: ghm15:version-unique | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-zero-one@L1264-L1266 | T^alpha defined through the canonical continuous version
EDGE: ghm15:lem4.2#route-paper | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-zero-one@L1264-L1266 | source route (Hewitt-Savage on ONB)
EDGE: ghm15:lem4.2#route-cm | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-zero-one@L1264-L1266 | Cameron-Martin 0-1 route (AUTO-18)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The source typo (S3-T1): the second dimension should be of T^hat. Only the dimension of T^alpha cap A is consumed.

NODE: ghm15:thm4.1.lower#conclude
KIND: step
TITLE: Closure over rationals: for all rational d<dim A and b<d-alpha^2/2 the a.s. events intersect to give dim(T^alpha cap A) >= max(dim A - alpha^2/2, 0)
STATEMENT_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#thm-thick-intersect@L1248-L1254
PROOF_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#lower-proof@L1449-L1450
CONTRACT_ID: E.ghm15_thm4_1_lower_conclude
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: countably many (d,b,K') and countably many dyadic pieces
SOURCE_QUANTIFIERS: alpha, A fixed
SOURCE_CONCLUSION: a.s. dim_H(T^alpha cap A) >= max(dim_H A - alpha^2/2, 0) in R>=0 infinity; trivial when alpha^2/2 >= dim_H A
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:standard-hausdorff-measure
ROUTES: -
ROUTE_FOR: -
EDGE: ext:standard-hausdorff-measure | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#lower-proof@L1449-L1450 | monotonicity of dimension (K' subset A) and supremum over rational d, b
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Statement in R>=0 infinity with the outer-measure a.e. quantifier: no measurability of omega -> dim(T^alpha cap A) is claimed (AUTO-17, S3-Q6).

NODE: ghm15:thm4.1.lower
KIND: theorem
TITLE: GHM Theorem 4.1, lower bound (PDF (1.11)): dim_H(X cap T^alpha) >= max(dim_H X - alpha^2/2, 0), for alpha in [-2,2], whole plane (AUTO-17)
STATEMENT_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#thm-thick-intersect@L1248-L1254
PROOF_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#lower-proof@L1405-L1450
CONTRACT_ID: E.ghm15_thm4_1_lower
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: h normalised whole-plane GFF (h_1(0)=0); H jointly continuous circle-average version; alpha in [-2,2]; A subset of C a deterministic Borel set (R2: random X independent of h reduces to this pointwise in the X-coordinate)
SOURCE_QUANTIFIERS: A, alpha fixed; then almost surely
SOURCE_CONCLUSION: almost surely dim_H(T^alpha_H cap A) >= max(dim_H A - alpha^2/2, 0); GHM statement is an equality for 0<=alpha^2/2<=dim A with zero-boundary h; only this half is in scope; upper bound and emptiness branch EXCLUDED (AUTO-17)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, def:thickPts, ghm15:thm4.1.lower#reduce, ghm15:thm4.1.lower#positive-prob, ghm15:lem4.2, ghm15:thm4.1.lower#conclude
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#thm-thick-intersect@L1248-L1254 | whole-plane GFF with continuous version in the setting (R1: U=C)
EDGE: def:thickPts | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#thm-thick-intersect@L1248-L1254 | T^alpha is the thick-point set (1.10) computed from the continuous version
EDGE: ghm15:thm4.1.lower#reduce | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#sec-thick-lower@L1343-L1344 | WLOG compact K' in [0,1]^2, rational parameters
EDGE: ghm15:thm4.1.lower#positive-prob | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#lower-proof@L1445-L1449 | positive probability of dim >= b
EDGE: ghm15:lem4.2 | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#lower-proof@L1449-L1449 | positive probability upgraded to probability one
EDGE: ghm15:thm4.1.lower#conclude | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#lower-proof@L1449-L1450 | countable closure and sup
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Canonical: consumed by slice B (thm:1.5#proof-lower via prop:2.5) and slice A (Cor 1.7); the thick-point dimension (1.11). Whole-plane normalised proof directly (S3 section 3, Q1 reading A): the zero-boundary route of the source needs absolute continuity [ig1, Prop 3.2], not available. Needs nothing from GHM section 3.4 except the jointly continuous version (S3 headline 2). SOURCE_GAP: S3-G-A1..A10 (the source proof is a sketch with citations to HMP; about 3,200-4,800 lines in total).

NODE: dfg19:thm1.7.holder#reduce-normalized
KIND: step
TITLE: Reduction from h = GFF + continuous f (and arbitrary additive constant) to the whole-plane GFF normalised by h_1(0)=0, via D_{h+f}=e^{xi f} D_h
STATEMENT_SOURCE: source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#thm-optimal-holder@L453-L458
PROOF_SOURCE: review/source-audit/S2.md#sec5.5@L199-L206
CONTRACT_ID: E.dfg19_thm1_7_holder_reduce_normalized
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: D strong gamma-LQG metric; h = g + f with g whole-plane GFF, f continuous; K compact
SOURCE_QUANTIFIERS: K fixed; f bounded on K x K
SOURCE_CONCLUSION: it suffices to prove the Holder bounds for D_g with g normalised; for h=g+f, e^{xi min f} D_g <= D_h <= e^{xi max f} D_g on K, and the constants are absorbed by shrinking epsilon and using slightly different exponents
CONSTANT_SCOPE: constants depend on omega through f on K
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#thm-optimal-holder@L453-L458 | Weyl scaling / coordinate-change axiom of the metric (D_{h+f}=e^{xi f}D_h) and h = GFF plus continuous function
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-G1 (same Weyl-scaling reduction as red:normalize of slice B: the DFG+19 statement is for the whole-plane GFF h and U bounded open; our setting has a continuous part and possibly an additive constant). S2 section 5.5 step (4), about 30 lines.

NODE: dfg19:thm1.7.holder#apply-prop3.18
KIND: application
TITLE: Apply [DFG+19, Prop 3.18] with bold-r = 1, c_1 = 1, h_1(0) = 0: failure probability <= C eps^p for eps < eps_0
STATEMENT_SOURCE: source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#prop-holder-uniform@L2247-L2253
PROOF_SOURCE: source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#prop-holder-uniform@L2384-L2386
CONTRACT_ID: E.dfg19_thm1_7_holder_apply_prop3_18
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: K compact in C; chi in (0,xi(Q-2)); chi' > xi(Q+2); D strong gamma-LQG metric with scaling constants c_r = r^(xi Q)
SOURCE_QUANTIFIERS: for each K,chi,chi': exists p>0, C, eps_0
SOURCE_CONCLUSION: P(not good_eps) <= C eps^p for eps<eps_0 where good_eps = { abs(u-v)^(chi') <= D_h(u,v) <= abs(u-v)^chi for all u,v in K with abs(u-v) <= eps }
CONSTANT_SCOPE: p, C, eps_0 depend on gamma, K, chi, chi'
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:dfg19-prop3.18, ext:dfg19-thm1.5, dfg19:thm1.7.holder#reduce-normalized
ROUTES: -
ROUTE_FOR: -
EDGE: ext:dfg19-prop3.18 | source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#prop-holder-uniform@L2247-L2253 | Proposition 3.18 (uniform bi-Holder estimate with polynomially high probability)
EDGE: ext:dfg19-thm1.5 | source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#thm-metric-scaling@L429-L436 | identifies c_1 = 1 and the scaling c_r = r^(xi Q) used in Prop 3.18
EDGE: dfg19:thm1.7.holder#reduce-normalized | source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#thm-optimal-holder@L453-L458 | Prop 3.18 is stated for the normalised whole-plane GFF
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2 section 5.5 step (2); premises of Prop 3.18 (K, chi, chi') discharged here; with bold-r=1 the factor e^(-xi h_1(0))=1 a.s.

NODE: dfg19:thm1.7.holder#borel-cantelli
KIND: step
TITLE: Borel-Cantelli on eps_n = eps_0 2^-n (events monotone in eps): almost surely good_eps holds for some eps>0
STATEMENT_SOURCE: source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#prop-holder-uniform@L2247-L2253
PROOF_SOURCE: review/source-audit/S2.md#sec5.5@L199-L206
CONTRACT_ID: E.dfg19_thm1_7_holder_borel_cantelli
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: P(not good_{eps_n}) <= C eps_n^p; good_eps increasing as eps decreases
SOURCE_QUANTIFIERS: K, chi, chi' fixed
SOURCE_CONCLUSION: almost surely there is eps = eps(omega,K,chi,chi') > 0 with good_eps
CONSTANT_SCOPE: eps random
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dfg19:thm1.7.holder#apply-prop3.18, ext:standard-borel-cantelli
ROUTES: -
ROUTE_FOR: -
EDGE: dfg19:thm1.7.holder#apply-prop3.18 | source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#prop-holder-uniform@L2247-L2253 | summable failure probabilities
EDGE: ext:standard-borel-cantelli | source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#prop-holder-uniform@L2247-L2253 | first Borel-Cantelli lemma (outer-measure form)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2 section 5.5 step (3).

NODE: dfg19:thm1.7.holder#countable-intersection
KIND: step
TITLE: Countable intersection over compacts K_j = closed ball radius j, and rational chi, chi' (monotone in the exponents)
STATEMENT_SOURCE: source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#thm-optimal-holder@L453-L458
PROOF_SOURCE: review/source-audit/S2.md#sec5.5@L199-L206
CONTRACT_ID: E.dfg19_thm1_7_holder_countable_intersection
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a.s. events for each (j,chi,chi') in the countable index set
SOURCE_QUANTIFIERS: chi,chi' rational near the thresholds
SOURCE_CONCLUSION: almost surely, simultaneously for all j and all chi in (0,xi(Q-2)), chi' > xi(Q+2): exists eps_j(chi,chi') > 0 with the bi-Holder bounds on K_j
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dfg19:thm1.7.holder#borel-cantelli
ROUTES: -
ROUTE_FOR: -
EDGE: dfg19:thm1.7.holder#borel-cantelli | source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#thm-optimal-holder@L453-L458 | a.s. statement for each countable index
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2 section 5.5 step (4) consequence.

NODE: dfg19:thm1.7.holder#global-const
KIND: step
TITLE: Global Holder constant form: D_h(u,v) <= C_j abs(u-v)^chi on K_j (use boundedness of D_h on K_j x K_j when abs(u-v) > eps)
STATEMENT_SOURCE: source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#thm-optimal-holder@L453-L458
PROOF_SOURCE: review/source-audit/S2.md#sec5.5@L199-L206
CONTRACT_ID: E.dfg19_thm1_7_holder_global_const
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: bi-Holder bounds for abs(u-v)<=eps; D_h continuous so bounded on K_j x K_j
SOURCE_QUANTIFIERS: K_j compact
SOURCE_CONCLUSION: D_h(u,v) <= C_j abs(u-v)^chi for all u,v in K_j, C_j = max(1, M_j eps_j^(-chi)), M_j = sup of D_h on K_j x K_j
CONSTANT_SCOPE: C_j random
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dfg19:thm1.7.holder#countable-intersection, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: dfg19:thm1.7.holder#countable-intersection | source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#thm-optimal-holder@L453-L458 | local bound for abs(u-v)<=eps
EDGE: asm:setting | source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#thm-optimal-holder@L453-L458 | D_h is a continuous metric on C, hence bounded on compacts
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2 section 5.5 (a). This is the form HolderOnWith used by Remark 1.9 (slice A).

NODE: dfg19:thm1.7.holder#metric-to-euclid
KIND: step
TITLE: D_h-close implies Euclidean-close: D_h(u,v)<delta_j implies abs(u-v)<=eps_j, and then abs(u-v) <= D_h(u,v)^(1/chi'); radius form r_i < tilde r_i^chi'' with chi'' < 1/(xi(Q+2))
STATEMENT_SOURCE: source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#thm-optimal-holder@L453-L458
PROOF_SOURCE: source/paper.txt#prop2.5-holder@L971-L977
CONTRACT_ID: E.dfg19_thm1_7_holder_metric_to_euclid
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: D_h induces the Euclidean topology; K_j compact; bi-Holder lower bound for abs(u-v)<=eps_j
SOURCE_QUANTIFIERS: K_j compact
SOURCE_CONCLUSION: exists delta_j>0: D_h(u,v)<delta_j (u,v in K_j) implies abs(u-v)<=eps_j; and abs(u-v)^(chi') <= D_h(u,v), i.e. for D_h-radius r~<delta_j the ball lies in a Euclidean ball with radius sup abs(u-z) <= r~^(1/chi'), exponent 1/chi' < 1/(xi(Q+2))
CONSTANT_SCOPE: delta_j random
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dfg19:thm1.7.holder#countable-intersection, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: dfg19:thm1.7.holder#countable-intersection | source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#thm-optimal-holder@L453-L458 | lower bi-Holder bound
EDGE: asm:setting | source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#thm-optimal-holder@L453-L458 | D_h induces the Euclidean topology on C (continuous metric), so the function abs(u-v) tends to 0 uniformly on K_j x K_j as D_h(u,v) tends to 0 (compactness)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2 section 5.5 (b). This is the form used in the proof of Prop 2.5 (paper.txt L971-L977).

NODE: dfg19:thm1.7.holder
KIND: theorem
TITLE: DFG+19 Theorem 1.7 (positive Holder halves): D_h is locally bi-Holder with respect to the Euclidean metric with exponents chi<xi(Q-2) and 1/chi' with chi'>xi(Q+2)
STATEMENT_SOURCE: source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#thm-optimal-holder@L453-L458
PROOF_SOURCE: source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#prop-holder-uniform@L2384-L2386
CONTRACT_ID: E.dfg19_thm1_7_holder
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: gamma in (0,2); D strong gamma-LQG metric; h whole-plane GFF plus continuous function (asm:setting, R1: U = C); K compact; chi in (0,xi(Q-2)); chi' > xi(Q+2)
SOURCE_QUANTIFIERS: for all K, chi, chi' (rational suffices): then almost surely there exists eps>0 (random)
SOURCE_CONCLUSION: a.s. for all u,v in K with abs(u-v)<=eps: abs(u-v)^(chi') <= D_h(u,v) <= abs(u-v)^chi (up to constants for h with continuous part); consequently D_h(u,v) <= C_j abs(u-v)^chi on K_j and D_h(u,v)<delta_j implies abs(u-v) <= D_h(u,v)^(1/chi'); id:(C,abs) -> (C,D_h) locally Holder with every exponent < xi(Q-2); inverse locally Holder with every exponent < 1/(xi(Q+2))
CONSTANT_SCOPE: eps, C_j, delta_j random; exponents fixed before omega; sharpness (no Holder exponent above) EXCLUDED
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, dfg19:thm1.7.holder#countable-intersection, dfg19:thm1.7.holder#global-const, dfg19:thm1.7.holder#metric-to-euclid
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#thm-optimal-holder@L453-L458 | gamma-LQG metric, GFF plus continuous function, Q, xi
EDGE: dfg19:thm1.7.holder#countable-intersection | source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#prop-holder-uniform@L2384-L2386 | a.s. bi-Holder bounds on every K_j for all rational exponents
EDGE: dfg19:thm1.7.holder#global-const | source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#thm-optimal-holder@L453-L458 | constants form of the upper Holder bound
EDGE: dfg19:thm1.7.holder#metric-to-euclid | source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#thm-optimal-holder@L453-L458 | metric-to-Euclidean form of the lower Holder bound
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Canonical: consumed by slice B (prop:2.5 quantum-cover to Euclid) and slice A (rem:1.9). Not in the base at theorem level (S2 section 5.5); route Prop 3.18 + Borel-Cantelli + compactness, about 250 lines (S2). The source theorem is for U bounded open and h whole-plane GFF; whole-plane/compact form here via the reduction step. Source states "locally Holder" and Prop 3.18 is its quantitative form (DFG+19 section 3.5 proof of Prop 3.18 combines Lemmas 3.20 and 3.22).

NODE: ext:dfg19-prop3.18
KIND: external
TITLE: [DFG+19, Prop 3.18]: uniform bi-Holder estimate for D_h with polynomially high probability
STATEMENT_SOURCE: external:DFG19#prop3.18
PROOF_SOURCE: -
CONTRACT_ID: E.ext_dfg19_prop3_18
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: K compact; chi in (0,xi(Q-2)); chi' > xi(Q+2); bold-r > 0; D weak gamma-LQG metric with scaling constants c_r
SOURCE_QUANTIFIERS: as stated in the cited source
SOURCE_CONCLUSION: with polynomially high probability as eps->0, uniformly in bold-r: (abs(u-v)/r)^(chi') <= c_r^(-1) e^(-xi h_r(0)) D_h(u,v) <= (abs(u-v)/r)^chi for all u,v in rK with abs(u-v)<=eps r
CONSTANT_SCOPE: as in the cited source
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Cited at the proof of Thm 1.7 (DFG+19 section 3.5, tex L2247-L2253, label prop-holder-uniform); proved from Lemmas 3.20 and 3.22 (holder-upper, holder-inverse). Formalized in the base library (S2 section 5.5, audit; not checked here). Spec lists it as ext:dfg19-prop3.18.

NODE: ext:dfg19-thm1.5
KIND: external
TITLE: [DFG+19, Thm 1.5]: scaling of the constants c_r (c_r = r^(xi Q) for the strong metric)
STATEMENT_SOURCE: external:DFG19#thm1.5
PROOF_SOURCE: -
CONTRACT_ID: E.ext_dfg19_thm1_5
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: gamma in (0,2); D weak gamma-LQG metric; xi, Q=2/gamma+gamma/2
SOURCE_QUANTIFIERS: as stated in the cited source
SOURCE_CONCLUSION: c_{delta r}/c_r = delta^(xi Q + o_delta(1)) uniformly in r; for the strong metric c_r = r^(xi Q) (spec normalisation)
CONSTANT_SCOPE: as in the cited source
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Spec section 2 lists ext:dfg19-thm1.5 (c_r = r^(xi Q)). DFG+19 tex L429-L436 label thm-metric-scaling. Used here only to fix c_1 = 1 in Prop 3.18.

NODE: ext:standard-frostman-borel
KIND: external
TITLE: Frostman lemma for Borel sets with Davies capacitability (compact subset of positive Hausdorff measure and a Frostman measure on it)
STATEMENT_SOURCE: external:standard#frostman-borel-davies
PROOF_SOURCE: -
CONTRACT_ID: E.ext_standard_frostman_borel
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A Borel subset of R^n (here C); d < dim_H A (or H^d(A)>0)
SOURCE_QUANTIFIERS: as stated in the cited source
SOURCE_CONCLUSION: for rational d<dim_H A there is a compact K subset of A with H^d(K)>0 and a finite nonzero Borel measure mu on K with mu(B(x,r)) <= C r^d, hence finite d'-energy for d'<d
CONSTANT_SCOPE: as in the cited source
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Cited as [Peres, Thm B.2.5] and [Peres-Moerters, Thm 4.30] in GHM L1257, L1407. Replaces the Borel form mu(A^c)=0 by the compact form (AUTO-17, S3-Q3). Spec names this ext:standard-frostman-borel.

NODE: ext:standard-mass-distribution
KIND: external
TITLE: Mass distribution principle
STATEMENT_SOURCE: external:standard#mass-distribution
PROOF_SOURCE: -
CONTRACT_ID: E.ext_standard_mass_distribution
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: mu finite nonzero Borel measure on a set E with mu(B(x,r)) <= C r^b for all x, r<=r_0
SOURCE_QUANTIFIERS: as stated in the cited source
SOURCE_CONCLUSION: dim_H E >= b
CONSTANT_SCOPE: as in the cited source
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Used in the derivation of the energy method (Peres-Moerters Thm 4.27) for ghm15:thm4.1.lower#energy-dim.

NODE: ext:standard-kolmogorov-centsov
KIND: external
TITLE: Kolmogorov-Centsov continuity/chaining theorem
STATEMENT_SOURCE: external:standard#kolmogorov-centsov
PROOF_SOURCE: -
CONTRACT_ID: E.ext_standard_kolmogorov_centsov
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: process with E abs(X_s-X_t)^p <= C abs(s-t)^(d+q)
SOURCE_QUANTIFIERS: as stated in the cited source
SOURCE_CONCLUSION: continuous (Holder) modification; chaining template
CONSTANT_SCOPE: as in the cited source
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Cited by HMP Lemma A.4 ("almost exactly the same as the usual proof", [KS98, RY04]).

NODE: ext:standard-paley-zygmund
KIND: external
TITLE: Paley-Zygmund inequality
STATEMENT_SOURCE: external:standard#paley-zygmund
PROOF_SOURCE: -
CONTRACT_ID: E.ext_standard_paley_zygmund
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z>=0 with E Z = 1, E Z^2 <= K
SOURCE_QUANTIFIERS: as stated in the cited source
SOURCE_CONCLUSION: P(Z >= 1/2) >= 1/(4K)
CONSTANT_SCOPE: as in the cited source
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Used for P(G_n) >= c uniformly in n in the weak-limit argument (hmp10:lem3.4).

NODE: ext:standard-prokhorov
KIND: external
TITLE: Prokhorov theorem and Portmanteau theorem (tightness, weak compactness, lower semicontinuity)
STATEMENT_SOURCE: external:standard#prokhorov-portmanteau
PROOF_SOURCE: -
CONTRACT_ID: E.ext_standard_prokhorov
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: sequence of measures on compact [0,1]^2 with bounded mass
SOURCE_QUANTIFIERS: as stated in the cited source
SOURCE_CONCLUSION: weakly convergent subsequence; closed sets: limsup nu_n(F) <= nu(F); lower semicontinuity of energy
CONSTANT_SCOPE: as in the cited source
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Used for the weak limit nu supported on P^alpha with finite energy (hmp10:lem3.4).

NODE: ext:standard-hewitt-savage
KIND: external
TITLE: Hewitt-Savage zero-one law
STATEMENT_SOURCE: external:standard#hewitt-savage
PROOF_SOURCE: -
CONTRACT_ID: E.ext_standard_hewitt_savage
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: iid sequence; event invariant under finite permutations
SOURCE_QUANTIFIERS: as stated in the cited source
SOURCE_CONCLUSION: probability 0 or 1
CONSTANT_SCOPE: as in the cited source
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: GHM Lemma 4.2 route-paper; requires measurability of the event.

NODE: ext:base-zero-one-ratshift
KIND: external
TITLE: Cameron-Martin zero-one law for centred Gaussian processes under rational shifts (base)
STATEMENT_SOURCE: external:base#ZeroOneCM.ratShift
PROOF_SOURCE: -
CONTRACT_ID: E.ext_base_zero_one_ratshift
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X : I -> Omega -> R centred Gaussian process; A measurable subset of R^I invariant up to law-null sets under x -> x + q K(.,i), q rational, i in I
SOURCE_QUANTIFIERS: as stated in the cited source
SOURCE_CONCLUSION: P(X in A) in {0,1}
CONSTANT_SCOPE: as in the cited source
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Base-library zero-one law named in S3 section 3.5 (QuantumZipper.ZeroOneCM.measure_preimage_eq_zero_or_one_of_ratShift); cited from the audit, not inspected. Spec name ext:base-zero-one-ratshift; AUTO-18.

NODE: ext:standard-bm-tube
KIND: external
TITLE: Positivity of Brownian motion tube and cone probabilities (support theorem)
STATEMENT_SOURCE: external:standard#bm-tube
PROOF_SOURCE: -
CONTRACT_ID: E.ext_standard_bm_tube
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: B standard BM; continuous path phi with phi(0)=0; delta>0
SOURCE_QUANTIFIERS: as stated in the cited source
SOURCE_CONCLUSION: P(sup_{t<=T} abs(B_t-phi(t)) < delta) > 0
CONSTANT_SCOPE: as in the cited source
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Used for the constant C = P(max_{[0,1]} abs(B)<=1, B(1)>=1/2) > 0 and for P(F_{z,n+1}) >= c.

NODE: ext:standard-girsanov-cm
KIND: external
TITLE: Girsanov / Cameron-Martin theorem for Brownian motion with drift
STATEMENT_SOURCE: external:standard#girsanov-cameron-martin
PROOF_SOURCE: -
CONTRACT_ID: E.ext_standard_girsanov_cm
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: B standard BM; mu real; T>0
SOURCE_QUANTIFIERS: as stated in the cited source
SOURCE_CONCLUSION: law of B + mu t on [0,T] has density exp(mu B_T - mu^2 T/2) with respect to the law of B
CONSTANT_SCOPE: as in the cited source
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: HMP Lemma A.3 proof (H L2051).

NODE: ext:ds11-circleavg-bm
KIND: external
TITLE: [DS11, Section 3.1]: t -> h_{e^-t}(z) - h_1(z) is a standard linear Brownian motion (continuous version)
STATEMENT_SOURCE: external:DS11#sec3.1-bm
PROOF_SOURCE: -
CONTRACT_ID: E.ext_ds11_circleavg_bm
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: h whole-plane GFF; z in C
SOURCE_QUANTIFIERS: as stated in the cited source
SOURCE_CONCLUSION: B_t = h_{e^-t eps}(z) - h_eps(z) is a standard BM in t>=0 for each eps>0, z
CONSTANT_SCOPE: as in the cited source
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Cited as [shef-kpz, Section 3.1] in GHM L1128, in HMP via Markov property. Sibling of ext:ds11-circleavg-indep (other slices). Base: IsPreBrownianReal for circle averages (S3, from the audit).

NODE: ext:ds11-circleavg-cov
KIND: external
TITLE: [DS11, Section 3.1]: covariance of circle averages Cov(h_r(z),h_s(w)) = -log max(r,s,abs(z-w)) (+ normalisation constant)
STATEMENT_SOURCE: external:DS11#sec3.1-covariance
PROOF_SOURCE: -
CONTRACT_ID: E.ext_ds11_circleavg_cov
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: h whole-plane GFF normalised h_1(0)=0; z,w in C; r,s>0
SOURCE_QUANTIFIERS: as stated in the cited source
SOURCE_CONCLUSION: Cov(h_r(z),h_s(w)) = -log max(r,s,abs(z-w)) (if r+s<=abs(z-w) or discs disjoint; general formula with the common-disc case); increments over separated annuli are uncorrelated
CONSTANT_SCOPE: as in the cited source
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Used for increment variance bounds and independence over annuli. Zero-boundary analogue: [DS08] discussion after Prop 3.1 (HMP L652).

NODE: ext:standard-gaussian-moments
KIND: external
TITLE: Absolute moments of a centred Gaussian: E abs(N(0,s^2))^alpha = c_alpha s^alpha
STATEMENT_SOURCE: external:standard#gaussian-moments
PROOF_SOURCE: -
CONTRACT_ID: E.ext_standard_gaussian_moments
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: N centred Gaussian
SOURCE_QUANTIFIERS: as stated in the cited source
SOURCE_CONCLUSION: E abs(N)^alpha = c_alpha (Var N)^(alpha/2)
CONSTANT_SCOPE: as in the cited source
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Used to upgrade second-moment increment bounds to alpha-th moments.

NODE: ext:ig1-prop3.2
KIND: external
TITLE: [IG1, Proposition 3.2]: mutual absolute continuity of whole-plane and zero-boundary GFF restricted to a smaller ball
STATEMENT_SOURCE: external:MS16-ig1#prop3.2
PROOF_SOURCE: -
CONTRACT_ID: E.ext_ig1_prop3_2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: rho>R>0; h whole-plane GFF (mod constant); h0 zero-boundary GFF on B_rho(0)
SOURCE_QUANTIFIERS: as stated in the cited source
SOURCE_CONCLUSION: law of h restricted to B_R(0) (mod an additive constant) is mutually absolutely continuous with the law of h0 restricted to B_R(0)
CONSTANT_SCOPE: as in the cited source
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Cited in GHM L1112 (Lemma 3.13 proof) and L1318. Only on the paper route of ghm15:lem3.13; not in the base (S3-Q1).

NODE: ext:ds11-wpgff-affine-invariance
KIND: external
TITLE: Translation and scale invariance of the whole-plane GFF modulo additive constants
STATEMENT_SOURCE: external:DS11#wpgff-affine-invariance
PROOF_SOURCE: -
CONTRACT_ID: E.ext_ds11_wpgff_affine_invariance
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: h whole-plane GFF mod constants; affine map z -> a z + b
SOURCE_QUANTIFIERS: as stated in the cited source
SOURCE_CONCLUSION: h(a z + b) - const has the law of h mod constants (circle averages shift accordingly)
CONSTANT_SCOPE: as in the cited source
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Used to translate a dyadic unit square piece to [0,1]^2 and rescale in GHM L1343 (modelled via base affine invariance by S3, audit).

## Append-only structural amendments

<!-- BEGIN PROOF DEPGRAPH GENERATED -->
Regenerated by `proof_depgraph.py`; do not hand-edit.

### Dashboard

* Total nodes: **251**
* Frozen anchors: **20**
* Versioned statement contracts: **251**
* Total edges: **539**
* Root-closure nodes: **251**
* Dependency leaves in root closure: **40**
* Assumption boundary leaves: **1**
* External boundary leaves: **33**
* Alternative routes: **8**
* Topology review queue: **251**
* Explicit source gaps: **57**
* Coverage items: **292**; excluded: **75**

### Roots

* `thm:1.3` [PROPOSED; frozen] — contract `paper.thm_1_3@1`
* `thm:1.4.det` [PROPOSED; frozen] — contract `paper.thm_1_4_det@1`
* `thm:1.4.indep` [PROPOSED; frozen] — contract `paper.thm_1_4_indep@1`
* `thm:1.5.det` [PROPOSED; frozen] — contract `paper.thm_1_5_det@1`
* `thm:1.5.indep` [PROPOSED; frozen] — contract `paper.thm_1_5_indep@1`
* `cor:1.6.det` [PROPOSED; frozen] — contract `paper.cor_1_6_det@1`
* `cor:1.6.indep` [PROPOSED; frozen] — contract `paper.cor_1_6_indep@1`
* `cor:1.7` [PROPOSED; frozen] — contract `paper.cor_1_7@1`
* `thm:1.8.quantum` [PROPOSED; frozen] — contract `paper.thm_1_8_quantum@1`
* `thm:1.8.euclid` [PROPOSED; frozen] — contract `paper.thm_1_8_euclid@1`
* `rem:1.9` [PROPOSED; frozen] — contract `paper.remark_1_9@1`
* `cor:1.10.rectifiable` [PROPOSED; frozen] — contract `paper.cor_1_10_rectifiable@1`
* `cor:1.10.geodesic` [PROPOSED; frozen] — contract `paper.cor_1_10_geodesic@1`
* `cor:1.10.sqrt83` [PROPOSED; frozen] — contract `paper.cor_1_10_sqrt83_of_dGamma@1`
* `cor:1.11` [PROPOSED; frozen] — contract `paper.cor_1_11_of_dGamma@1`
* `prop:2.5` [PROPOSED; frozen] — contract `paper.prop_2_5@1`
* `aux:circleAvgVersion` [PROPOSED; frozen] — contract `paper.exists_circleAvgVersion@1`
* `aux:nonvacuity` [PROPOSED; frozen] — contract `paper.hypotheses_satisfiable@1`

### Topology review queue

* `asm:setting` [PROPOSED] — Standing setting: gamma-LQG metric D and field h (whole plane GFF plus a continuous function)
* `aux:ballcontent` [PROPOSED] — Ball-content dimension of (1.8) equals Mathlib/Hausdorff-measure dimension dimH
* `aux:circleAvgVersion` [PROPOSED] — Existence of a circle-average version for a whole-plane GFF plus a continuous function
* `aux:circleAvgVersion#add-continuous` [PROPOSED] — Circle-average version for GFF plus continuous function: add the circle average of f to the GFF version
* `aux:dimQ-finite` [PROPOSED] — A.s. the quantum dimension of every subset of C is finite
* `aux:nonvacuity` [PROPOSED] — Non-vacuity: hypotheses of the anchors are jointly satisfiable for every gamma in (0,2)
* `aux:version-unique` [PROPOSED] — Two circle-average versions agree a.s. everywhere (modification uniqueness)
* `cor:1.10#apply-1.15` [PROPOSED] — Apply (1.15) to the path image: 1<2/(xi*Q), so dim^0 <= h(1)=xi*(Q-xi+sqrt(xi^2-2Q*xi+4))
* `cor:1.10#geodesic-rectifiable` [PROPOSED] — A D_h-geodesic is D_h-rectifiable (finite length D_h(eta(a),eta(b)))
* `cor:1.10#image-borel` [PROPOSED] — The image of a D_h-continuous curve on [a,b] is compact, hence Borel, in the Euclidean topology
* `cor:1.10#rect-dim` [PROPOSED] — A D_h-rectifiable curve has D_h-Hausdorff dimension at most 1 (the paper says 'is 1')
* `cor:1.10#sqrt83-arith` [PROPOSED] — Evaluate h(1) at gamma=sqrt(8/3): (4+sqrt15)/6 (about 1.31216)
* `cor:1.10.geodesic` [PROPOSED] — Corollary 1.10 for D_h-geodesics
* `cor:1.10.rectifiable` [PROPOSED] — Corollary 1.10: a.s. every D_h-rectifiable path has Euclidean Hausdorff dimension at most xi*(Q-xi+sqrt(xi^2-2Q*xi+4))
* `cor:1.10.sqrt83` [PROPOSED] — Corollary 1.10 at gamma=sqrt(8/3): dimension at most (4+sqrt15)/6 (conditional on d=4, R3)
* `cor:1.11` [PROPOSED] — Corollary 1.11: Euclidean dimension of boundaries of complementary components of the sqrt(8/3)-LQG metric ball is at most (3+2*sqrt2)/3 (conditional, R3 and R7)
* `cor:1.11#apply-1.15` [PROPOSED] — Apply (1.15) to the boundary component with dim^gamma<=2: 2<2/(xi*Q)=12/5, so dim^0 <= h(2)
* `cor:1.11#arith` [PROPOSED] — Evaluate h(2) at gamma=sqrt(8/3): (3+2*sqrt2)/3 (about 1.9428)
* `cor:1.11#boundary-borel` [PROPOSED] — The frontier of a complementary component of the closed ball is closed, hence Borel
* `cor:1.6#alpha-star` [PROPOSED] — Choice alpha*=Q-sqrt(Q^2-2 dim^0 X) lies in [0,gamma], is in [-2,2], and makes the max in (1.12) inactive
* `cor:1.6#indep-reduce` [PROPOSED] — R2 reduction for Corollary 1.6
* `cor:1.6#select-root` [PROPOSED] — Select the smaller root: the KPZ equation (1.9) has two roots in s and a.s. dim^gamma_H X<=d_gamma excludes the larger
* `cor:1.6.det` [PROPOSED] — Corollary 1.6: dim^gamma X = dim^gamma(X cap T^alpha) for alpha=Q-sqrt(Q^2-2 dim^0 X), deterministic Borel set
* `cor:1.6.indep` [PROPOSED] — Corollary 1.6, random Borel set independent from h (R2 product form)
* `cor:1.7` [PROPOSED] — Corollary 1.7: a.s. dim^gamma_H(C)=dim^gamma_H(T_h^gamma)=d_gamma
* `cor:1.7#apply-1.6` [PROPOSED] — Apply Cor 1.6 with X=C: dim^0 C=2, alpha*=gamma, so dim^gamma C = dim^gamma(C cap T^gamma)
* `cor:1.7#value-d` [PROPOSED] — Evaluate (1.12) at X=C, alpha=gamma: dim^gamma T^gamma=(2-gamma^2/2)/(xi(Q-gamma))=gamma/xi=d_gamma
* `def:1.1` [PROPOSED] — Definition 1.1: D-length of a curve, length space, internal metric, continuous metric
* `def:Dn` [PROPOSED] — Dyadic squares D_n of side 2^{-n} in [0,1]^2
* `def:Rm` [PROPOSED] — Random dyadic collection R_m (4.15)
* `def:Rm#covering` [PROPOSED] — Covering of [0,1]^2 by R_m (the 'tiling' claim)
* `def:dimQ` [PROPOSED] — Quantum dimension dim^gamma_H X of a set X as Hausdorff dimension of (X,D_h)
* `def:thickPts` [PROPOSED] — alpha-thick points of the field via a circle-average version
* `dfg19:thm1.7.holder` [PROPOSED] — DFG+19 Theorem 1.7 (positive Holder halves): D_h is locally bi-Holder with respect to the Euclidean metric with exponents chi<xi(Q-2) and 1/chi' with chi'>xi(Q+2)
* `dfg19:thm1.7.holder#apply-prop3.18` [PROPOSED] — Apply [DFG+19, Prop 3.18] with bold-r = 1, c_1 = 1, h_1(0) = 0: failure probability <= C eps^p for eps < eps_0
* `dfg19:thm1.7.holder#borel-cantelli` [PROPOSED] — Borel-Cantelli on eps_n = eps_0 2^-n (events monotone in eps): almost surely good_eps holds for some eps>0
* `dfg19:thm1.7.holder#countable-intersection` [PROPOSED] — Countable intersection over compacts K_j = closed ball radius j, and rational chi, chi' (monotone in the exponents)
* `dfg19:thm1.7.holder#global-const` [PROPOSED] — Global Holder constant form: D_h(u,v) <= C_j abs(u-v)^chi on K_j (use boundedness of D_h on K_j x K_j when abs(u-v) > eps)
* `dfg19:thm1.7.holder#metric-to-euclid` [PROPOSED] — D_h-close implies Euclidean-close: D_h(u,v)<delta_j implies abs(u-v)<=eps_j, and then abs(u-v) <= D_h(u,v)^(1/chi'); radius form r_i < tilde r_i^chi'' with chi'' < 1/(xi(Q+2))
* `dfg19:thm1.7.holder#reduce-normalized` [PROPOSED] — Reduction from h = GFF + continuous f (and arbitrary additive constant) to the whole-plane GFF normalised by h_1(0)=0, via D_{h+f}=e^{xi f} D_h
* `eq:1.15#h-monotone` [PROPOSED] — The bound function h(s)=xi*s*(Q-xi*s+sqrt(4-2Q*xi*s+xi^2*s^2)) of (1.15) is increasing on [0,2/(xi*Q))
* `eq:1.5` [PROPOSED] — Parameters Q_gamma, xi_gamma and the exponent d_gamma
* `eq:1.8` [PROPOSED] — Hausdorff content (1.8) and Hausdorff dimension of a metric space
* `eq:2.1` [PROPOSED] — The sets X^{alpha,zeta} of points with uniformly alpha-like circle averages
* `eq:2.3` [PROPOSED] — The constants m_{alpha,zeta} and M_{alpha,zeta}
* `ext:base-circleavg-version` [PROPOSED] — Jointly continuous circle-average version of a whole-plane GFF (base library, Kolmogorov-Centsov)
* `ext:base-gff-existence` [PROPOSED] — Existence of a whole-plane GFF on a probability space (base library)
* `ext:base-zero-one-ratshift` [PROPOSED] — Cameron-Martin zero-one law for centred Gaussian processes under rational shifts (base)
* `ext:dfg19-lem3.19` [PROPOSED] — DFG+19 Lemma 3.19: diameter of small balls and squares
* `ext:dfg19-lem3.21` [PROPOSED] — DFG+19 Lemma 3.21: distance across annuli
* `ext:dfg19-prop3.1` [PROPOSED] — [DFG+19, Proposition 3.1]: lower tail for D_h-distance between two continua (base LQGMetric)
* `ext:dfg19-prop3.18` [PROPOSED] — [DFG+19, Prop 3.18]: uniform bi-Holder estimate for D_h with polynomially high probability
* `ext:dfg19-prop3.9` [PROPOSED] — [DFG+19, Proposition 3.9]: moment bound for the sup of D_h over a ball (base LQGMetric)
* `ext:dfg19-thm1.5` [PROPOSED] — [DFG+19, Thm 1.5]: scaling of the constants c_r (c_r = r^(xi Q) for the strong metric)
* `ext:dg18-dgamma` [PROPOSED] — LQG dimension exponent d_gamma (Ding-Gwynne, convergence of ball-growth exponent)
* `ext:ds11-circleavg-bm` [PROPOSED] — [DS11, Section 3.1]: t -> h_{e^-t}(z) - h_1(z) is a standard linear Brownian motion (continuous version)
* `ext:ds11-circleavg-cov` [PROPOSED] — [DS11, Section 3.1]: covariance of circle averages Cov(h_r(z),h_s(w)) = -log max(r,s,abs(z-w)) (+ normalisation constant)
* `ext:ds11-circleavg-indep` [PROPOSED] — [DS11, Section 3.1]: circle average of the GFF is independent of the field minus its circle average inside the ball
* `ext:ds11-wpgff-affine-invariance` [PROPOSED] — Translation and scale invariance of the whole-plane GFF modulo additive constants
* `ext:dzz18-dgamma` [PROPOSED] — LQG dimension exponent d_gamma exists, d_gamma>2 (Ding-Zeitouni-Zhang)
* `ext:gm19c-thm1.2` [PROPOSED] — Gwynne-Miller: existence and uniqueness of the gamma-LQG metric (whole plane)
* `ext:ig1-prop3.2` [PROPOSED] — [IG1, Proposition 3.2]: mutual absolute continuity of whole-plane and zero-boundary GFF restricted to a smaller ball
* `ext:ms17-prop2.8` [PROPOSED] — [MS17, Proposition 2.8]: Markov property of the whole-plane GFF
* `ext:standard-bm-tube` [PROPOSED] — Positivity of Brownian motion tube and cone probabilities (support theorem)
* `ext:standard-borel-cantelli` [PROPOSED] — Borel-Cantelli lemma
* `ext:standard-frostman-borel` [PROPOSED] — Frostman lemma for Borel sets with Davies capacitability (compact subset of positive Hausdorff measure and a Frostman measure on it)
* `ext:standard-gaussian-mgf` [PROPOSED] — Gaussian moment generating function
* `ext:standard-gaussian-moments` [PROPOSED] — Absolute moments of a centred Gaussian: E abs(N(0,s^2))^alpha = c_alpha s^alpha
* `ext:standard-gaussian-tail` [PROPOSED] — Standard Gaussian tail bound
* `ext:standard-girsanov-cm` [PROPOSED] — Girsanov / Cameron-Martin theorem for Brownian motion with drift
* `ext:standard-hausdorff-measure` [PROPOSED] — Hausdorff measure and dimension basics (monotonicity, countable stability, dimension via measure)
* `ext:standard-hewitt-savage` [PROPOSED] — Hewitt-Savage zero-one law
* `ext:standard-holder-dim` [PROPOSED] — Hoelder/Lipschitz maps and Hausdorff dimension
* `ext:standard-holder-inequality` [PROPOSED] — Hölder inequality
* `ext:standard-kolmogorov-centsov` [PROPOSED] — Kolmogorov-Centsov continuity/chaining theorem
* `ext:standard-mass-distribution` [PROPOSED] — Mass distribution principle
* `ext:standard-paley-zygmund` [PROPOSED] — Paley-Zygmund inequality
* `ext:standard-prokhorov` [PROPOSED] — Prokhorov theorem and Portmanteau theorem (tightness, weak compactness, lower semicontinuity)
* `ghm15:def-perfect` [PROPOSED] — Perfect points: scales eps_n=1/n!, events E_{z,j}, F_{z,j}, E^n(z), squares S_n(z), sets D_n, D_n^*, and P^alpha(h,A)
* `ghm15:lem3.13` [PROPOSED] — GHM Lemma 3.13: continuity modulus of the circle-average process
* `ghm15:lem3.13#abscont-transfer` [PROPOSED] — Transfer from the zero-boundary GFF on B_rho(0) to the whole-plane GFF by mutual absolute continuity of the laws restricted to B_R(0)
* `ghm15:lem3.13#exponent-matching` [PROPOSED] — From the Holder form of HMP (gamma, eps, zeta) to the GHM form C abs(Delta)^((1-r)/2)/eps^(1/2), and probability tending to 1 as C -> infinity
* `ghm15:lem3.13#incr-moment` [PROPOSED] — Gaussian alpha-th moments of increments: E abs(h_r(z)-h_s(w))^alpha <= C (abs(Delta)/(r wedge s))^(alpha/2)
* `ghm15:lem3.13#incr-var` [PROPOSED] — Whole-plane increment variance bound: Var(h_r(z)-h_s(w)) <= 2(abs(r-s)+abs(z-w))/min(r,s)
* `ghm15:lem3.13#route-direct` [PROPOSED] — Lemma 3.13 for the whole-plane field directly, by modified Kolmogorov-Centsov on B_R x (0,1] with the whole-plane increment moments (no absolute continuity)
* `ghm15:lem3.13#route-paper` [PROPOSED] — Lemma 3.13 via HMP Prop 2.1 (zero-boundary) plus absolute continuity (the paper route)
* `ghm15:lem3.14` [PROPOSED] — GHM Lemma 3.14: shifted-centre tail for the circle average at nearby points
* `ghm15:lem3.14#same-centre-bm` [PROPOSED] — At a fixed centre w, t -> h_{e^-t eps^(1-r)}(w) - h_{eps^(1-r)}(w) is standard BM, so abs(h_eps(w)-h_{eps^(1-r)}(w)) >= a log(1/eps) - C has probability << eps^(a^2/(2r))
* `ghm15:lem3.14#shift-continuity` [PROPOSED] — On C~(C): abs(h_{eps^(1-r)}(z)-h_{eps^(1-r)}(w)) << 1 when abs(z-w)<=c eps
* `ghm15:lem3.15` [PROPOSED] — GHM Lemma 3.15: spread of circle averages across nearby centres and scales delta, delta^(1-r)
* `ghm15:lem3.15#interpolate` [PROPOSED] — Interpolation from the discrete scales zeta_n to all delta in (0,eps], with zeta_n = n^-q, q in (1,(1-r)/r), and union over n >= n_eps
* `ghm15:lem3.15#net` [PROPOSED] — Finite net S_delta in B_R(0) of mesh delta^(1/(1-r)) with O(delta^(-2/(1-r))) points and replacement of arbitrary points by net points on C~(C)
* `ghm15:lem3.15#pairfree-first-term` [PROPOSED] — Same-scale term: P(abs(h_delta(w)-h_delta(z)) >= (3/2) sqrt(10 r) log delta^-1 ... ) is superpolynomially small (variance <= 8)
* `ghm15:lem3.15#pairfree-second-term` [PROPOSED] — Same-centre term: P(abs(h_delta(z)-h_{delta^(1-r)}(z)) >= a log delta^-1) << delta^(a^2/(2r)) with a = 3 sqrt(10 r), exponent 45 > 2/(1-r)
* `ghm15:lem3.15#pairfree-split` [PROPOSED] — Pair-free triangle split: abs(h_delta(w)-h_{delta^(1-r)}(z)) <= abs(h_delta(w)-h_delta(z)) + abs(h_delta(z)-h_{delta^(1-r)}(z))
* `ghm15:lem3.15#pairfree-union` [PROPOSED] — Pair-free union bound over the net S_delta (size delta^(-2/(1-r))) and net pairs: failure << delta; margin 45 vs 2/(1-r) <= 4
* `ghm15:lem3.15#paper-union` [PROPOSED] — Union bound over pairs (z,w) in S_delta^2 with abs(z-w)<=6 delta, failure delta^5 each, total << delta (literal count)
* `ghm15:lem3.15#route-pairfree` [PROPOSED] — Lemma 3.15 by the pair-free triangle split (adopted re-route, AUTO-16)
* `ghm15:lem3.15#route-paper` [PROPOSED] — Lemma 3.15 by the literal union bound over net pairs (the paper route)
* `ghm15:lem4.2` [PROPOSED] — GHM Lemma 4.2: zero-one law for the dimension of T^alpha cap A
* `ghm15:lem4.2#cm-saturation` [PROPOSED] — Saturation: G* = union over rational combinations s of (G+s) is measurable, exactly invariant, P(G*)>=P(G)>0, hence P(G*)=1; and G* is contained in {dim >= b} up to a null set
* `ghm15:lem4.2#cm-shift` [PROPOSED] — Shift invariance: for f in the Cameron-Martin directions (continuous), T^alpha(h+f) = T^alpha(h) because circleAverage(f; z, eps) -> f(z)
* `ghm15:lem4.2#route-cm` [PROPOSED] — Zero-one law by the Cameron-Martin 0-1 law with shift saturation (adopted, AUTO-18)
* `ghm15:lem4.2#route-paper` [PROPOSED] — Zero-one law by Hewitt-Savage on an orthonormal-basis expansion (the paper route)
* `ghm15:lem4.5` [PROPOSED] — GHM Lemma 4.5 (= HMP one-point estimate): P(E^n(z)) >= eps_n^(alpha^2/2+o_n(1)) uniformly in z
* `ghm15:lem4.5#cone-event` [PROPOSED] — Cone event: P(F_{z,n+1}) >= c > 0, with c uniform in n and z (BM stays in abs(B_t) <= t+1 for all t>=0)
* `ghm15:lem4.5#product` [PROPOSED] — Independent-increments product: P(E^n(z)) = P(F_{n+1}) prod_{j<=n} P(E_{z,j}) >= eps_n^(alpha^2/2+o_n(1)), uniformly in z
* `ghm15:lem4.6` [PROPOSED] — GHM Lemma 4.6 (= HMP Lemma 3.3): two-point estimate for perfect events
* `ghm15:lem4.6#distance-form` [PROPOSED] — Distance form of the two-point estimate: ratio <= abs(z-w)^(-alpha^2/2+o(1)) with o(1) depending only on abs(z-w) (l determined by abs(z-w)_inf)
* `ghm15:thm4.1.lower` [PROPOSED] — GHM Theorem 4.1, lower bound (PDF (1.11)): dim_H(X cap T^alpha) >= max(dim_H X - alpha^2/2, 0), for alpha in [-2,2], whole plane (AUTO-17)
* `ghm15:thm4.1.lower#conclude` [PROPOSED] — Closure over rationals: for all rational d<dim A and b<d-alpha^2/2 the a.s. events intersect to give dim(T^alpha cap A) >= max(dim A - alpha^2/2, 0)
* `ghm15:thm4.1.lower#energy-dim` [PROPOSED] — Energy method: nu(P^alpha)>0 and I_b(nu)<infinity imply dim_H P^alpha >= b ([Peres-Moerters Thm 4.27])
* `ghm15:thm4.1.lower#frostman-energy` [PROPOSED] — Frostman measure on K' with mu(B(x,r)) <= C r^d, finite energy I_{d'}(mu) for d'<d, and the two-term splitting inequality (a+b<=d)
* `ghm15:thm4.1.lower#moments` [PROPOSED] — Moments of nu_n: E nu_n(A)=1 (half-open squares), E nu_n(A)^2 <= K, E I_b(nu_n) <= K for b<d'-alpha^2/2
* `ghm15:thm4.1.lower#positive-prob` [PROPOSED] — Positive probability of the lower bound: P(dim_H(T^alpha cap K') >= b) > 0
* `ghm15:thm4.1.lower#reduce` [PROPOSED] — Reductions of the lower bound: compact K in A with H^d(K)>0 for rational d<dim A, dyadic square piece translated to [0,1]^2, sign flip for alpha<0, alpha=0 branch
* `ghm15:version-unique` [PROPOSED] — Two jointly continuous versions of the circle-average process agree almost surely everywhere (uniqueness of the continuous modification)
* `hmp10:lem3.2` [PROPOSED] — HMP Lemma 3.2: perfect thick points are thick points, pathwise (P(a) subset of thick set)
* `hmp10:lem3.3` [PROPOSED] — HMP Lemma 3.3: two-point estimate for n-perfect events
* `hmp10:lem3.3#annulus-indep` [PROPOSED] — Independence of Brownian increments over separated annuli (Markov property / covariance zero across separated annuli), joint for countable families
* `hmp10:lem3.4` [PROPOSED] — HMP Lemma 3.4: weak-limit argument: positive probability of a finite-energy measure supported on the perfect points (the usual argument)
* `hmp10:lemA.3` [PROPOSED] — HMP Lemma A.3: BM stays in a tube around a drifted line with probability >= C exp((mu sqrt T - mu^2 T)/2)
* `hmp10:lemA.3#girsanov` [PROPOSED] — Girsanov tilt: P(E_T^mu) = E[exp(mu B(T) - mu^2 T/2) 1_{E_T^0}] >= exp((mu sqrt T - mu^2 T)/2) P(E_T^0, B(T) >= sqrt T/2)
* `hmp10:lemA.3#tube-constant` [PROPOSED] — Scaling: P(E_T^0, B(T)>=sqrt T/2) = P(max_{[0,1]} abs(B)<=1, B(1)>=1/2) =: C > 0 independent of T
* `hmp10:lemA.4` [PROPOSED] — HMP Lemma A.4: modified Kolmogorov-Centsov with logarithmic loss and scale-dependent Holder constant
* `hmp10:lemA.4#chaining` [PROPOSED] — Dyadic chaining in the modified Kolmogorov-Centsov lemma (sup over R_n^T, K_i moment bound)
* `hmp10:prop2.1` [PROPOSED] — HMP Prop 2.1: Holder modulus of the circle-average process with logarithmic loss (zero-boundary GFF)
* `hmp10:prop2.1#moment-bound` [PROPOSED] — Moment bound for increments of the zero-boundary circle average: E abs(F(z,r)-F(w,s))^alpha <= C (abs(Delta)/(r wedge s))^(alpha/2)
* `lem:2.1` [PROPOSED] — Lemma 2.1: existence of X^{alpha,zeta} with dimensions close to those of X cap T^alpha
* `lem:2.1#countable-stability` [PROPOSED] — Countable stability of both dimensions applied to the union (2.2)
* `lem:2.1#thick-cover` [PROPOSED] — Inclusion (2.2): X cap T^alpha is covered by the increasing union of X_n (eps-bar = 1/n)
* `lem:2.2` [PROPOSED] — Lemma 2.2: circle averages near X^{alpha,zeta} lie in [m,M] log(1/r)
* `lem:2.2#apply-lem2.3` [PROPOSED] — Application of Lemma 2.3 to B_1(X) with rho = zeta^2 giving (2.5)
* `lem:2.2#combine` [PROPOSED] — Choice delta < delta_1^{1/(1-zeta^2)} and delta_2 and combination of (2.4), (2.5)
* `lem:2.3` [PROPOSED] — Lemma 2.3: continuity of circle averages across nearby centres and scales ([GHM15, Lemma 3.15])
* `lem:2.3#as-from-prob` [PROPOSED] — From probability tending to 1 (fixed rho, ball radius R) to almost sure existence of delta
* `lem:2.4` [PROPOSED] — Lemma 2.4: moment estimate for the internal diameter, centred at any z
* `lem:2.4#general-centre` [PROPOSED] — Transfer from centre 0 to general z by translation invariance and Axiom IV
* `lem:2.4#instantiate` [PROPOSED] — Apply DFG+19 Prop 3.9 at z = 0 with c_r = r^{xi Q}
* `lem:2.6` [PROPOSED] — Lemma 2.6: uniform lower bound for the D_h-distance between concentric circles
* `lem:2.6#circleavg-continuity` [PROPOSED] — Circle-average continuity (2.21) from GHM15 Lemma 3.13 and HMP10 Proposition 2.1
* `lem:2.6#conclude` [PROPOSED] — Combining (2.20) at z' with (2.22) to get (2.17)
* `lem:2.6#lattice-union-bound` [PROPOSED] — Union bound over the lattice (r^2 Z^2 and n^{-2} Z^2) and over n >= 1/(2 eps): (2.19), (2.20)
* `lem:2.6#select-lattice-annulus` [PROPOSED] — Choice of n and lattice point z', annulus inclusion, comparison (2.22)
* `lem:2.7` [PROPOSED] — Lemma 2.7: superpolynomially likely lower bound for the distance between concentric annuli boundaries
* `lem:2.7#general-centre` [PROPOSED] — Transfer to every centre z by translation invariance and Axiom IV (rate uniform in z)
* `lem:2.7#instantiate` [PROPOSED] — Apply DFG+19 Prop 3.1 at z = 0 with c_r = r^{xi Q}, A = r^{-zeta}, K1, K2
* `lem:3.1` [PROPOSED] — Moment bound for the quantum diameter of a Euclidean ball
* `lem:3.1#holder` [PROPOSED] — Hölder step (3.4) removing e^{-xi h_1(z)}
* `lem:3.1#independence` [PROPOSED] — Independence of h_1(z)-h_{2r}(z) and the rescaled internal metric
* `lem:3.1#moment-scaled` [PROPOSED] — Moment bound (3.3) with the factor e^{-xi h_1(z)}
* `lem:3.1#q-to-one` [PROPOSED] — Sending q -> 1 slowly with r -> 0
* `lem:3.1#variance-bound` [PROPOSED] — Variance of h_1(z) bounded uniformly on compact K
* `lem:4.1` [PROPOSED] — Lemma 4.1: number of dyadic squares with large quantum diameter
* `lem:4.1#empty` [PROPOSED] — Empty-set case of Lemma 4.1 for s < ξ(Q-2)
* `lem:4.1#markov-count` [PROPOSED] — Counting bound (4.1) by Markov's inequality
* `lem:4.1#per-square` [PROPOSED] — Per-square probability bound (4.2) from DFG+19 Lemma 3.19
* `lem:4.2` [PROPOSED] — Lemma 4.2: sets of small D_h-diameter meeting S in R_m lie in B_{4|S|}(S)
* `lem:4.2#boundary-distance` [PROPOSED] — D_h(S', C \ B_{|S'|}(S')) = D_h(S', ∂B_{|S'|}(S'))
* `lem:4.3` [PROPOSED] — Lemma 4.3: number of large squares of R_m
* `lem:4.3#direct-combine` [PROPOSED] — Prop 3.1 at every centre combined with the Gaussian tail: P[S in R_m] <= 2^{-g(n)+o(m)}
* `lem:4.3#direct-gaussian-tail` [PROPOSED] — Gaussian tail for h_{2^{-n}}(z) - h_1(0) uniformly in z in [0,1]^2
* `lem:4.3#direct-geometry` [PROPOSED] — Geometry: D_h(S,∂B_{|S|}(S)) >= D_h(closedBall(z,3|S|/4), sphere(z,3|S|/2); ball(z,2|S|))
* `lem:4.3#empty` [PROPOSED] — Empty-set case of Lemma 4.3 for t < ξ^{-1}(Q+2)^{-1}
* `lem:4.3#markov-count` [PROPOSED] — Markov step (4.18) -> (4.16)
* `lem:4.3#paper-apply-lem3.21` [PROPOSED] — Application of DFG+19 Lemma 3.21 at scale n=floor(tm), s=1/t
* `lem:4.3#paper-axiomIV-extension` [PROPOSED] — Extension of (4.17) to all n <= tm by Axiom IV
* `lem:4.3#prob-all-scales` [PROPOSED] — Probability bound (4.17) for all scales n <= tm
* `lem:4.3#route-direct` [PROPOSED] — Direct route (AUTO-12): Prop 3.1 at every centre, geometry, Gaussian tail
* `lem:4.3#route-paper` [PROPOSED] — Paper's route: DFG+19 Lemma 3.21 plus Axiom IV extension
* `lem:4.3#sum-scales` [PROPOSED] — Summation over scales and squares: expectation bound (4.18)
* `par:gamma-facts` [PROPOSED] — Parameter facts: Q>2, 0<xi<1, xi*Q<2, xi*(Q-2)>0, Q^2-4>=0
* `par:sqrt83-values` [PROPOSED] — Parameter values at gamma=sqrt(8/3) with d=4: xi=1/sqrt6, Q=5/sqrt6, xi*Q=5/6
* `prop:2.5` [PROPOSED] — Proposition 2.5: pathwise lower bound for quantum dimension of thick points
* `prop:2.5#apply-lem2.2` [PROPOSED] — Application of Lemma 2.2 centred at z_i with Euclidean radius r_i, giving (2.28)
* `prop:2.5#apply-lem2.6` [PROPOSED] — Application of Lemma 2.6 at centres z_i, radii r_i, combined with (2.27)
* `prop:2.5#claim-2.23` [PROPOSED] — Claim (2.23): (xi(Q-m) + zeta) l >= dim^0_H X^{alpha,zeta} for every l above dim^gamma X^{alpha,zeta}
* `prop:2.5#exponent-chain` [PROPOSED] — Exponent chain giving (2.26): sum of r_i^{(xi(Q-m)+zeta)l} < eps
* `prop:2.5#holder-step` [PROPOSED] — Euclidean radii controlled by D_h radii through local Holder continuity of the identity map
* `prop:2.5#limits` [PROPOSED] — Limits l to dim^gamma, zeta to 0 and application to X cap T^alpha
* `prop:2.5#quantum-cover` [PROPOSED] — Cover of X^{alpha,zeta} by D_h balls, Euclidean radii r_i (2.25) and the bound (2.27)
* `prop:2.5#reduce-bounded` [PROPOSED] — Reduction of Prop 2.5 to whole-plane GFF and X inside a deterministic bounded open set
* `red:normalize` [PROPOSED] — Reduction to bounded deterministic X and whole-plane GFF normalized so that h_1(0) = 0
* `rem:1.9` [PROPOSED] — Remark 1.9 (1.16): a.s. dim^0 X/(xi(Q+2)) <= dim^gamma X <= dim^0 X/(xi(Q-2)) for every Borel X
* `rem:1.9#exponents-countable` [PROPOSED] — Hoelder exponents: take rational exponents so that local Hoelder continuity holds simultaneously a.s.
* `rem:1.9#lower` [PROPOSED] — Lower bound in (1.16): the inverse map is locally Hoelder with exponent <1/(xi(Q+2)); apply to image set
* `rem:1.9#upper` [PROPOSED] — Upper bound in (1.16): Hoelder image bound for the identity (C,Euclid)->(C,D_h), then exponent to xi(Q-2)
* `thm:1.3` [PROPOSED] — Theorem 1.3: existence and uniqueness of the gamma-LQG metric (whole plane, re-export)
* `thm:1.3#reexport` [PROPOSED] — Bridge from the cited GM19c statement to the frozen Thm 1.3 (R6 deviations)
* `thm:1.4#indep-reduce` [PROPOSED] — R2 reduction: random independent X handled by applying the deterministic case for every omega-prime
* `thm:1.4#lower-conclude` [PROPOSED] — Countable intersection over ell and the infimum: dim0 X >= F(dimγ X)
* `thm:1.4#lower-content-to-dim` [PROPOSED] — From small covering sums to dimγ X <= ell
* `thm:1.4#lower-cover` [PROPOSED] — Euclidean ball cover of X with small sum of r_i^x
* `thm:1.4#lower-dgamma-bound` [PROPOSED] — A-priori bound dimγ X <= d_γ for bounded X
* `thm:1.4#lower-expectation` [PROPOSED] — Expectation bound for the sum of ell-th powers of quantum diameters
* `thm:1.4#lower-markov-bc` [PROPOSED] — Markov inequality and Borel-Cantelli over eps = 2^{-n}
* `thm:1.4#lower-reduction` [PROPOSED] — Reduction of the lower bound for dim0 X to a.s. statements for each ell
* `thm:1.4#proof` [PROPOSED] — Assembly of the proof of Theorem 1.4 (Section 3)
* `thm:1.4#proof-lower` [PROPOSED] — Proof of Theorem 1.4, lower bound for dim0 X
* `thm:1.4#proof-upper` [PROPOSED] — Proof of Theorem 1.4, upper bound for dim0 X
* `thm:1.4#upper-invert` [PROPOSED] — Inversion of (3.1): upper bound dim0 X <= xi Q s - xi^2 s^2/2
* `thm:1.4#upper-optimal-alpha` [PROPOSED] — Theorem 1.5 lower bound applied at the maximizing alpha*
* `thm:1.4.det` [PROPOSED] — Theorem 1.4 (KPZ formula for the quantum dimension), deterministic Borel set
* `thm:1.4.indep` [PROPOSED] — Theorem 1.4, random Borel set independent from h (R2 product form)
* `thm:1.5#indep-reduce` [PROPOSED] — R2 reduction for Theorem 1.5: deterministic case for every omega-prime
* `thm:1.5#proof` [PROPOSED] — Assembly of the proof of Theorem 1.5 (Section 2): upper and lower bounds
* `thm:1.5#proof-lower` [PROPOSED] — Proof of Theorem 1.5, lower bound: Prop 2.5 plus the Euclidean thick-point dimension (1.11)
* `thm:1.5#proof-upper` [PROPOSED] — Proof of Theorem 1.5, upper bound for the quantum dimension of X cap T^alpha
* `thm:1.5#upper-cover-to-dim` [PROPOSED] — Claim (2.8) from (2.10) via Borel-Cantelli with eps = 2^{-k}
* `thm:1.5#upper-euclid-cover` [PROPOSED] — Deterministic Euclidean covers (2.9) and the index set I^{alpha,zeta}
* `thm:1.5#upper-exponent` [PROPOSED] — Combination of (2.13)-(2.15): the summand is below r_i^x and the sum is at most 2 eps
* `thm:1.5#upper-first-moment` [PROPOSED] — First expectation (2.13) from Lemma 2.4
* `thm:1.5#upper-independence` [PROPOSED] — Factorization (2.12): independence of h_{2r_i}(z_i) from the internal metric
* `thm:1.5#upper-limit` [PROPOSED] — Limits l decreasing to the (2.7) bound and zeta to 0
* `thm:1.5#upper-markov` [PROPOSED] — Markov inequality (2.11) on the truncated sum after discarding the bad event
* `thm:1.5#upper-params` [PROPOSED] — Parameter choice: zeta small, l and x in (2.7)
* `thm:1.5#upper-second-moment` [PROPOSED] — Second expectation (2.14) and Gaussian tail (2.15)
* `thm:1.5#upper-tail-2.10` [PROPOSED] — Claim (2.10): P(sum over I^{alpha,zeta} of (sup D_h)^l > eps) < 2 eps
* `thm:1.5.det` [PROPOSED] — Theorem 1.5 (quantum dimension of X intersect alpha-thick points), deterministic Borel set
* `thm:1.5.indep` [PROPOSED] — Theorem 1.5, random Borel set independent from h (R2 product form)
* `thm:1.8#bounds-monotone` [PROPOSED] — Monotonicity of the bounds in (1.14) and (1.15) (reduction input)
* `thm:1.8#reduce-unit-square` [PROPOSED] — Reduction of Theorem 1.8 to U=C, normalized h, X in [0,1]^2
* `thm:1.8.euclid` [PROPOSED] — Theorem 1.8 (1.15): worst-case upper bound for the Euclidean dimension
* `thm:1.8.euclid#assign-squares` [PROPOSED] — Assigning squares S_A in R_{m_A} and Euclidean cover B_{4|S|}(S)
* `thm:1.8.euclid#ball-cover` [PROPOSED] — Cover of X by D_h-balls with sum of diameters^ell <= 1 (4.23)
* `thm:1.8.euclid#bc-closure` [PROPOSED] — Event (4.21) and Borel-Cantelli over m
* `thm:1.8.euclid#class-sum` [PROPOSED] — Class-wise bound (4.26)-(4.27)
* `thm:1.8.euclid#count-bound` [PROPOSED] — Count bound #(S ∩ R_m) <= 2^{ell(m+1)} (4.25)
* `thm:1.8.euclid#cover-to-dimension` [PROPOSED] — From (4.24) to dim0 X <= x (Euclidean content)
* `thm:1.8.euclid#dominant-term` [PROPOSED] — Dominant term and exponent (4.28)
* `thm:1.8.euclid#limit-ell-x` [PROPOSED] — Limits ell -> dimγ X, x -> h(ell): (1.15) in the first branch
* `thm:1.8.euclid#monotone` [PROPOSED] — Monotonicity of t -> 2t-(1-tξQ)^2/(2ξ^2 t)-xt on (0,1/(ξQ))
* `thm:1.8.euclid#partition` [PROPOSED] — Parameter partition (4.19) and classes R_{m,k} (4.20)
* `thm:1.8.euclid#proof` [PROPOSED] — Assembly of the proof of (1.15)
* `thm:1.8.euclid#reduce-sum` [PROPOSED] — Reduction: WLOG dimγ X < 2/(ξQ), choice of ell and x (4.22)
* `thm:1.8.euclid#sum-over-m` [PROPOSED] — Summation over m >= m_0: (4.29) and the claim (4.24)
* `thm:1.8.euclid#worst-case` [PROPOSED] — Rearrangement: worst case is the largest side lengths
* `thm:1.8.quantum` [PROPOSED] — Theorem 1.8 (1.14): worst-case upper bound for the quantum dimension
* `thm:1.8.quantum#bc-closure` [PROPOSED] — Event (4.6) and Borel-Cantelli over n
* `thm:1.8.quantum#choose-x-ell` [PROPOSED] — Choice of x and ell (4.7)
* `thm:1.8.quantum#class-sum` [PROPOSED] — Class-wise bound (4.11)-(4.12) for the largest squares
* `thm:1.8.quantum#count-bound` [PROPOSED] — Count bound #(S ∩ D_n) <= 2^{xn} (4.10)
* `thm:1.8.quantum#cover-to-dimension` [PROPOSED] — From (4.9) to dimγ X <= ell (carrier change)
* `thm:1.8.quantum#dgamma-branch` [PROPOSED] — Branch dim0 X >= 2-γ^2/2: the bound d_γ
* `thm:1.8.quantum#dominant-term` [PROPOSED] — Dominant term and exponent (4.13)
* `thm:1.8.quantum#dyadic-cover` [PROPOSED] — Dyadic cover S(n_0) with sum |S|^x <= 1 (4.8)
* `thm:1.8.quantum#limit-x-ell` [PROPOSED] — Limits x -> dim0 X, ell -> bound: (1.14) in the first branch
* `thm:1.8.quantum#partition` [PROPOSED] — Parameter partition (4.3) and classes D_{n,k} (4.4), (4.5)
* `thm:1.8.quantum#proof` [PROPOSED] — Assembly of the proof of (1.14)
* `thm:1.8.quantum#sum-over-n` [PROPOSED] — Summation over n >= n_0: (4.14) and the claim (4.9)
* `thm:1.8.quantum#worst-case` [PROPOSED] — Rearrangement: worst case is the 2^{xn} squares of largest D_h-diameter

### Dependency leaves in root closure

* `asm:setting` [PROPOSED] — Standing setting: gamma-LQG metric D and field h (whole plane GFF plus a continuous function)
* `def:1.1` [PROPOSED] — Definition 1.1: D-length of a curve, length space, internal metric, continuous metric
* `def:Dn` [PROPOSED] — Dyadic squares D_n of side 2^{-n} in [0,1]^2
* `eq:1.8` [PROPOSED] — Hausdorff content (1.8) and Hausdorff dimension of a metric space
* `eq:2.3` [PROPOSED] — The constants m_{alpha,zeta} and M_{alpha,zeta}
* `ext:base-circleavg-version` [PROPOSED] — Jointly continuous circle-average version of a whole-plane GFF (base library, Kolmogorov-Centsov)
* `ext:base-gff-existence` [PROPOSED] — Existence of a whole-plane GFF on a probability space (base library)
* `ext:base-zero-one-ratshift` [PROPOSED] — Cameron-Martin zero-one law for centred Gaussian processes under rational shifts (base)
* `ext:dfg19-lem3.19` [PROPOSED] — DFG+19 Lemma 3.19: diameter of small balls and squares
* `ext:dfg19-lem3.21` [PROPOSED] — DFG+19 Lemma 3.21: distance across annuli
* `ext:dfg19-prop3.1` [PROPOSED] — [DFG+19, Proposition 3.1]: lower tail for D_h-distance between two continua (base LQGMetric)
* `ext:dfg19-prop3.18` [PROPOSED] — [DFG+19, Prop 3.18]: uniform bi-Holder estimate for D_h with polynomially high probability
* `ext:dfg19-prop3.9` [PROPOSED] — [DFG+19, Proposition 3.9]: moment bound for the sup of D_h over a ball (base LQGMetric)
* `ext:dfg19-thm1.5` [PROPOSED] — [DFG+19, Thm 1.5]: scaling of the constants c_r (c_r = r^(xi Q) for the strong metric)
* `ext:dg18-dgamma` [PROPOSED] — LQG dimension exponent d_gamma (Ding-Gwynne, convergence of ball-growth exponent)
* `ext:ds11-circleavg-bm` [PROPOSED] — [DS11, Section 3.1]: t -> h_{e^-t}(z) - h_1(z) is a standard linear Brownian motion (continuous version)
* `ext:ds11-circleavg-cov` [PROPOSED] — [DS11, Section 3.1]: covariance of circle averages Cov(h_r(z),h_s(w)) = -log max(r,s,abs(z-w)) (+ normalisation constant)
* `ext:ds11-circleavg-indep` [PROPOSED] — [DS11, Section 3.1]: circle average of the GFF is independent of the field minus its circle average inside the ball
* `ext:ds11-wpgff-affine-invariance` [PROPOSED] — Translation and scale invariance of the whole-plane GFF modulo additive constants
* `ext:dzz18-dgamma` [PROPOSED] — LQG dimension exponent d_gamma exists, d_gamma>2 (Ding-Zeitouni-Zhang)
* `ext:gm19c-thm1.2` [PROPOSED] — Gwynne-Miller: existence and uniqueness of the gamma-LQG metric (whole plane)
* `ext:ig1-prop3.2` [PROPOSED] — [IG1, Proposition 3.2]: mutual absolute continuity of whole-plane and zero-boundary GFF restricted to a smaller ball
* `ext:ms17-prop2.8` [PROPOSED] — [MS17, Proposition 2.8]: Markov property of the whole-plane GFF
* `ext:standard-bm-tube` [PROPOSED] — Positivity of Brownian motion tube and cone probabilities (support theorem)
* `ext:standard-borel-cantelli` [PROPOSED] — Borel-Cantelli lemma
* `ext:standard-frostman-borel` [PROPOSED] — Frostman lemma for Borel sets with Davies capacitability (compact subset of positive Hausdorff measure and a Frostman measure on it)
* `ext:standard-gaussian-mgf` [PROPOSED] — Gaussian moment generating function
* `ext:standard-gaussian-moments` [PROPOSED] — Absolute moments of a centred Gaussian: E abs(N(0,s^2))^alpha = c_alpha s^alpha
* `ext:standard-gaussian-tail` [PROPOSED] — Standard Gaussian tail bound
* `ext:standard-girsanov-cm` [PROPOSED] — Girsanov / Cameron-Martin theorem for Brownian motion with drift
* `ext:standard-hausdorff-measure` [PROPOSED] — Hausdorff measure and dimension basics (monotonicity, countable stability, dimension via measure)
* `ext:standard-hewitt-savage` [PROPOSED] — Hewitt-Savage zero-one law
* `ext:standard-holder-dim` [PROPOSED] — Hoelder/Lipschitz maps and Hausdorff dimension
* `ext:standard-holder-inequality` [PROPOSED] — Hölder inequality
* `ext:standard-kolmogorov-centsov` [PROPOSED] — Kolmogorov-Centsov continuity/chaining theorem
* `ext:standard-mass-distribution` [PROPOSED] — Mass distribution principle
* `ext:standard-paley-zygmund` [PROPOSED] — Paley-Zygmund inequality
* `ext:standard-prokhorov` [PROPOSED] — Prokhorov theorem and Portmanteau theorem (tightness, weak compactness, lower semicontinuity)
* `ghm15:lem3.13#exponent-matching` [PROPOSED] — From the Holder form of HMP (gamma, eps, zeta) to the GHM form C abs(Delta)^((1-r)/2)/eps^(1/2), and probability tending to 1 as C -> infinity
* `ghm15:lem3.15#pairfree-split` [PROPOSED] — Pair-free triangle split: abs(h_delta(w)-h_{delta^(1-r)}(z)) <= abs(h_delta(w)-h_delta(z)) + abs(h_delta(z)-h_{delta^(1-r)}(z))

### Assumption boundary leaves

* `asm:setting` [PROPOSED] — Standing setting: gamma-LQG metric D and field h (whole plane GFF plus a continuous function)

### External boundary leaves

* `ext:base-circleavg-version` [PROPOSED] — Jointly continuous circle-average version of a whole-plane GFF (base library, Kolmogorov-Centsov)
* `ext:base-gff-existence` [PROPOSED] — Existence of a whole-plane GFF on a probability space (base library)
* `ext:base-zero-one-ratshift` [PROPOSED] — Cameron-Martin zero-one law for centred Gaussian processes under rational shifts (base)
* `ext:dfg19-lem3.19` [PROPOSED] — DFG+19 Lemma 3.19: diameter of small balls and squares
* `ext:dfg19-lem3.21` [PROPOSED] — DFG+19 Lemma 3.21: distance across annuli
* `ext:dfg19-prop3.1` [PROPOSED] — [DFG+19, Proposition 3.1]: lower tail for D_h-distance between two continua (base LQGMetric)
* `ext:dfg19-prop3.18` [PROPOSED] — [DFG+19, Prop 3.18]: uniform bi-Holder estimate for D_h with polynomially high probability
* `ext:dfg19-prop3.9` [PROPOSED] — [DFG+19, Proposition 3.9]: moment bound for the sup of D_h over a ball (base LQGMetric)
* `ext:dfg19-thm1.5` [PROPOSED] — [DFG+19, Thm 1.5]: scaling of the constants c_r (c_r = r^(xi Q) for the strong metric)
* `ext:dg18-dgamma` [PROPOSED] — LQG dimension exponent d_gamma (Ding-Gwynne, convergence of ball-growth exponent)
* `ext:ds11-circleavg-bm` [PROPOSED] — [DS11, Section 3.1]: t -> h_{e^-t}(z) - h_1(z) is a standard linear Brownian motion (continuous version)
* `ext:ds11-circleavg-cov` [PROPOSED] — [DS11, Section 3.1]: covariance of circle averages Cov(h_r(z),h_s(w)) = -log max(r,s,abs(z-w)) (+ normalisation constant)
* `ext:ds11-circleavg-indep` [PROPOSED] — [DS11, Section 3.1]: circle average of the GFF is independent of the field minus its circle average inside the ball
* `ext:ds11-wpgff-affine-invariance` [PROPOSED] — Translation and scale invariance of the whole-plane GFF modulo additive constants
* `ext:dzz18-dgamma` [PROPOSED] — LQG dimension exponent d_gamma exists, d_gamma>2 (Ding-Zeitouni-Zhang)
* `ext:gm19c-thm1.2` [PROPOSED] — Gwynne-Miller: existence and uniqueness of the gamma-LQG metric (whole plane)
* `ext:ig1-prop3.2` [PROPOSED] — [IG1, Proposition 3.2]: mutual absolute continuity of whole-plane and zero-boundary GFF restricted to a smaller ball
* `ext:ms17-prop2.8` [PROPOSED] — [MS17, Proposition 2.8]: Markov property of the whole-plane GFF
* `ext:standard-bm-tube` [PROPOSED] — Positivity of Brownian motion tube and cone probabilities (support theorem)
* `ext:standard-borel-cantelli` [PROPOSED] — Borel-Cantelli lemma
* `ext:standard-frostman-borel` [PROPOSED] — Frostman lemma for Borel sets with Davies capacitability (compact subset of positive Hausdorff measure and a Frostman measure on it)
* `ext:standard-gaussian-mgf` [PROPOSED] — Gaussian moment generating function
* `ext:standard-gaussian-moments` [PROPOSED] — Absolute moments of a centred Gaussian: E abs(N(0,s^2))^alpha = c_alpha s^alpha
* `ext:standard-gaussian-tail` [PROPOSED] — Standard Gaussian tail bound
* `ext:standard-girsanov-cm` [PROPOSED] — Girsanov / Cameron-Martin theorem for Brownian motion with drift
* `ext:standard-hausdorff-measure` [PROPOSED] — Hausdorff measure and dimension basics (monotonicity, countable stability, dimension via measure)
* `ext:standard-hewitt-savage` [PROPOSED] — Hewitt-Savage zero-one law
* `ext:standard-holder-dim` [PROPOSED] — Hoelder/Lipschitz maps and Hausdorff dimension
* `ext:standard-holder-inequality` [PROPOSED] — Hölder inequality
* `ext:standard-kolmogorov-centsov` [PROPOSED] — Kolmogorov-Centsov continuity/chaining theorem
* `ext:standard-mass-distribution` [PROPOSED] — Mass distribution principle
* `ext:standard-paley-zygmund` [PROPOSED] — Paley-Zygmund inequality
* `ext:standard-prokhorov` [PROPOSED] — Prokhorov theorem and Portmanteau theorem (tightness, weak compactness, lower semicontinuity)

### Uncovered graph nodes

* _(none)_

### Nodes outside every root closure

* _(none)_

### Explicit source gaps

* `aux:dimQ-finite` [PROPOSED] — A.s. the quantum dimension of every subset of C is finite
* `cor:1.6#select-root` [PROPOSED] — Select the smaller root: the KPZ equation (1.9) has two roots in s and a.s. dim^gamma_H X<=d_gamma excludes the larger
* `def:Rm#covering` [PROPOSED] — Covering of [0,1]^2 by R_m (the 'tiling' claim)
* `dfg19:thm1.7.holder#reduce-normalized` [PROPOSED] — Reduction from h = GFF + continuous f (and arbitrary additive constant) to the whole-plane GFF normalised by h_1(0)=0, via D_{h+f}=e^{xi f} D_h
* `eq:1.15#h-monotone` [PROPOSED] — The bound function h(s)=xi*s*(Q-xi*s+sqrt(4-2Q*xi*s+xi^2*s^2)) of (1.15) is increasing on [0,2/(xi*Q))
* `ghm15:lem3.13#abscont-transfer` [PROPOSED] — Transfer from the zero-boundary GFF on B_rho(0) to the whole-plane GFF by mutual absolute continuity of the laws restricted to B_R(0)
* `ghm15:lem3.15#paper-union` [PROPOSED] — Union bound over pairs (z,w) in S_delta^2 with abs(z-w)<=6 delta, failure delta^5 each, total << delta (literal count)
* `ghm15:lem3.15#route-paper` [PROPOSED] — Lemma 3.15 by the literal union bound over net pairs (the paper route)
* `ghm15:lem4.2#route-paper` [PROPOSED] — Zero-one law by Hewitt-Savage on an orthonormal-basis expansion (the paper route)
* `ghm15:thm4.1.lower` [PROPOSED] — GHM Theorem 4.1, lower bound (PDF (1.11)): dim_H(X cap T^alpha) >= max(dim_H X - alpha^2/2, 0), for alpha in [-2,2], whole plane (AUTO-17)
* `ghm15:thm4.1.lower#energy-dim` [PROPOSED] — Energy method: nu(P^alpha)>0 and I_b(nu)<infinity imply dim_H P^alpha >= b ([Peres-Moerters Thm 4.27])
* `ghm15:thm4.1.lower#reduce` [PROPOSED] — Reductions of the lower bound: compact K in A with H^d(K)>0 for rational d<dim A, dyadic square piece translated to [0,1]^2, sign flip for alpha<0, alpha=0 branch
* `hmp10:lem3.3#annulus-indep` [PROPOSED] — Independence of Brownian increments over separated annuli (Markov property / covariance zero across separated annuli), joint for countable families
* `hmp10:lem3.4` [PROPOSED] — HMP Lemma 3.4: weak-limit argument: positive probability of a finite-energy measure supported on the perfect points (the usual argument)
* `lem:2.1#countable-stability` [PROPOSED] — Countable stability of both dimensions applied to the union (2.2)
* `lem:2.3#as-from-prob` [PROPOSED] — From probability tending to 1 (fixed rho, ball radius R) to almost sure existence of delta
* `lem:2.4#instantiate` [PROPOSED] — Apply DFG+19 Prop 3.9 at z = 0 with c_r = r^{xi Q}
* `lem:2.6#circleavg-continuity` [PROPOSED] — Circle-average continuity (2.21) from GHM15 Lemma 3.13 and HMP10 Proposition 2.1
* `lem:2.6#conclude` [PROPOSED] — Combining (2.20) at z' with (2.22) to get (2.17)
* `lem:2.6#select-lattice-annulus` [PROPOSED] — Choice of n and lattice point z', annulus inclusion, comparison (2.22)
* `lem:2.7#instantiate` [PROPOSED] — Apply DFG+19 Prop 3.1 at z = 0 with c_r = r^{xi Q}, A = r^{-zeta}, K1, K2
* `lem:3.1#holder` [PROPOSED] — Hölder step (3.4) removing e^{-xi h_1(z)}
* `lem:3.1#q-to-one` [PROPOSED] — Sending q -> 1 slowly with r -> 0
* `lem:3.1#variance-bound` [PROPOSED] — Variance of h_1(z) bounded uniformly on compact K
* `lem:4.1#per-square` [PROPOSED] — Per-square probability bound (4.2) from DFG+19 Lemma 3.19
* `lem:4.2#boundary-distance` [PROPOSED] — D_h(S', C \ B_{|S'|}(S')) = D_h(S', ∂B_{|S'|}(S'))
* `lem:4.3#paper-apply-lem3.21` [PROPOSED] — Application of DFG+19 Lemma 3.21 at scale n=floor(tm), s=1/t
* `lem:4.3#paper-axiomIV-extension` [PROPOSED] — Extension of (4.17) to all n <= tm by Axiom IV
* `lem:4.3#route-paper` [PROPOSED] — Paper's route: DFG+19 Lemma 3.21 plus Axiom IV extension
* `par:gamma-facts` [PROPOSED] — Parameter facts: Q>2, 0<xi<1, xi*Q<2, xi*(Q-2)>0, Q^2-4>=0
* `prop:2.5#claim-2.23` [PROPOSED] — Claim (2.23): (xi(Q-m) + zeta) l >= dim^0_H X^{alpha,zeta} for every l above dim^gamma X^{alpha,zeta}
* `prop:2.5#exponent-chain` [PROPOSED] — Exponent chain giving (2.26): sum of r_i^{(xi(Q-m)+zeta)l} < eps
* `prop:2.5#holder-step` [PROPOSED] — Euclidean radii controlled by D_h radii through local Holder continuity of the identity map
* `prop:2.5#limits` [PROPOSED] — Limits l to dim^gamma, zeta to 0 and application to X cap T^alpha
* `prop:2.5#quantum-cover` [PROPOSED] — Cover of X^{alpha,zeta} by D_h balls, Euclidean radii r_i (2.25) and the bound (2.27)
* `prop:2.5#reduce-bounded` [PROPOSED] — Reduction of Prop 2.5 to whole-plane GFF and X inside a deterministic bounded open set
* `red:normalize` [PROPOSED] — Reduction to bounded deterministic X and whole-plane GFF normalized so that h_1(0) = 0
* `rem:1.9#exponents-countable` [PROPOSED] — Hoelder exponents: take rational exponents so that local Hoelder continuity holds simultaneously a.s.
* `thm:1.4#lower-conclude` [PROPOSED] — Countable intersection over ell and the infimum: dim0 X >= F(dimγ X)
* `thm:1.4#lower-dgamma-bound` [PROPOSED] — A-priori bound dimγ X <= d_γ for bounded X
* `thm:1.4#lower-reduction` [PROPOSED] — Reduction of the lower bound for dim0 X to a.s. statements for each ell
* `thm:1.4#upper-invert` [PROPOSED] — Inversion of (3.1): upper bound dim0 X <= xi Q s - xi^2 s^2/2
* `thm:1.5#upper-cover-to-dim` [PROPOSED] — Claim (2.8) from (2.10) via Borel-Cantelli with eps = 2^{-k}
* `thm:1.5#upper-euclid-cover` [PROPOSED] — Deterministic Euclidean covers (2.9) and the index set I^{alpha,zeta}
* `thm:1.5#upper-independence` [PROPOSED] — Factorization (2.12): independence of h_{2r_i}(z_i) from the internal metric
* `thm:1.5#upper-params` [PROPOSED] — Parameter choice: zeta small, l and x in (2.7)
* `thm:1.5#upper-second-moment` [PROPOSED] — Second expectation (2.14) and Gaussian tail (2.15)
* `thm:1.8#bounds-monotone` [PROPOSED] — Monotonicity of the bounds in (1.14) and (1.15) (reduction input)
* `thm:1.8#reduce-unit-square` [PROPOSED] — Reduction of Theorem 1.8 to U=C, normalized h, X in [0,1]^2
* `thm:1.8.euclid#bc-closure` [PROPOSED] — Event (4.21) and Borel-Cantelli over m
* `thm:1.8.euclid#class-sum` [PROPOSED] — Class-wise bound (4.26)-(4.27)
* `thm:1.8.euclid#count-bound` [PROPOSED] — Count bound #(S ∩ R_m) <= 2^{ell(m+1)} (4.25)
* `thm:1.8.euclid#monotone` [PROPOSED] — Monotonicity of t -> 2t-(1-tξQ)^2/(2ξ^2 t)-xt on (0,1/(ξQ))
* `thm:1.8.quantum#bc-closure` [PROPOSED] — Event (4.6) and Borel-Cantelli over n
* `thm:1.8.quantum#class-sum` [PROPOSED] — Class-wise bound (4.11)-(4.12) for the largest squares
* `thm:1.8.quantum#dgamma-branch` [PROPOSED] — Branch dim0 X >= 2-γ^2/2: the bound d_γ
* `thm:1.8.quantum#dyadic-cover` [PROPOSED] — Dyadic cover S(n_0) with sum |S|^x <= 1 (4.8)
<!-- END PROOF DEPGRAPH GENERATED -->
