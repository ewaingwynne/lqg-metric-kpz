# Slice A packet (paper.txt L200-L569, Sections 1.2-1.4)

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
SOURCE_CONCLUSION: H^Delta is an outer measure; dimension is monotone and countably stable; dim_H X = inf{Delta : H^Delta(X)=0}; dim_H C = 2; dim_H of an interval of R is 1 (<=1 suffices)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
SOURCE_HYPOTHESES: f:(X,d)->(Y,d') locally Hoelder with exponent a>0 on a set A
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor thm.thm_1_4_det.v1. Hypothesis X Borel and conclusion a.s. (S1 section 4). Root of the Section 3 assembly owned by slice C.

NODE: thm:1.4.indep
KIND: theorem
TITLE: Theorem 1.4, random Borel set independent from h (R2 product form)
STATEMENT_SOURCE: source/paper.txt#thm1.4@L322-L326
PROOF_SOURCE: source/paper.txt#L317@L317-L321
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor thm.thm_1_5_det.v1. Quantifier scope: for each fixed alpha, a.s. (not a.s. for all alpha).

NODE: thm:1.5.indep
KIND: theorem
TITLE: Theorem 1.5, random Borel set independent from h (R2 product form)
STATEMENT_SOURCE: source/paper.txt#thm1.5@L355-L362
PROOF_SOURCE: source/paper.txt#L317@L317-L321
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-G14 (the paper calls Cor 1.6 an 'immediate corollary' and does not display this algebra: radicand Q^2-2x >= Q^2-4 >= 0, alpha* in [0,gamma], x-alpha*^2/2 = alpha*(Q-alpha*) >= 0 so the max is inactive, alpha*/xi solves the KPZ quadratic). Closed-form check in S1 section 3 (Cor 1.6).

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
DEPS: thm:1.4#lower-dgamma-bound, red:normalize, ext:standard-hausdorff-measure, asm:setting, par:gamma-facts, cor:1.6#alpha-star
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.4#lower-dgamma-bound | source/paper.txt#cor1.6@L365-L370 | a.s. dim^gamma_H X<=d_gamma for bounded deterministic X with normalized h (the a-priori bound of the proof of Thm 1.4)
EDGE: par:gamma-facts | source/paper.txt#cor1.6@L367-L370 | d_gamma=gamma/xi<Q/xi because gamma<2<Q
EDGE: cor:1.6#alpha-star | source/paper.txt#cor1.6@L367-L370 | the two roots are alpha*/xi and (2Q-alpha*)/xi
EDGE: red:normalize | source/paper.txt#cor1.6@L365-L370 | transfer of the bound from bounded X and normalized h to arbitrary Borel X and h = GFF plus continuous function
EDGE: ext:standard-hausdorff-measure | source/paper.txt#cor1.6@L365-L370 | countable stability: dim^gamma_H X = sup_n dim^gamma_H (X cap B_n(0)) <= d_gamma
EDGE: asm:setting | source/paper.txt#cor1.6@L365-L370 | setting
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-section-3 / S2-P6 (the paper calls Cor 1.6 immediate from Thms 1.4 and 1.5, but (1.9) determines s = dim^gamma_H X only up to two roots; the a.s. bound s<=d_gamma for arbitrary Borel X cannot come from Cor 1.7, which is circular, so it comes from the a-priori bound thm:1.4#lower-dgamma-bound (slice C, AUTO-11, bounded normalized case) extended by red:normalize and countable stability).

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: R2 AUTO companion.

NODE: cor:1.6.indep
KIND: theorem
TITLE: Corollary 1.6, random Borel set independent from h (R2 product form)
STATEMENT_SOURCE: source/paper.txt#cor1.6@L367-L370
PROOF_SOURCE: source/paper.txt#L317@L317-L321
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-G14 (the paper's one-line argument at L372-L374 leaves undisplayed that alpha*(2)=Q-sqrt(Q^2-4)=Q-(2/gamma-gamma/2)=gamma, using gamma<2); checked in S1 section 3.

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
DEPS: thm:1.5.det, par:gamma-facts
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.5.det | source/paper.txt#cor1.7@L372-L375 | (1.12) with X=C and alpha=gamma
EDGE: par:gamma-facts | source/paper.txt#cor1.7@L372-L375 | Q-gamma=(4-gamma^2)/(2*gamma)>0 and (2-gamma^2/2)*2*gamma/(4-gamma^2)=gamma
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-G14 (closed-form evaluation of (1.12) at X=C, alpha=gamma, not displayed in the paper; checked in S1 section 3). EXTRACTION_SPEC lists (1.11) with X=C as an input of Cor 1.7; the paper's argument (L372-L375) uses only Cor 1.6 and (1.12), so no edge to ghm15:thm4.1.lower is added (it is below thm:1.5.det).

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
EDGE: par:gamma-facts | source/paper.txt#rem1.9@L471-L477 | xi(Q-2)>0 and 1/(xi(Q+2))>0, so the exponent ranges are nonempty (no restriction to exponents <=1 is needed, see ext:standard-holder-dim)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
DEPS: def:1.1, def:dimQ, ext:standard-holder-dim, ext:standard-hausdorff-measure, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: def:1.1 | source/paper.txt#cor1.10@L497-L498 | D_h-length of a curve and D_h-rectifiable
EDGE: def:dimQ | source/paper.txt#cor1.10@L497-L498 | dimension in the metric space (X,D_h)
EDGE: ext:standard-holder-dim | source/paper.txt#cor1.10@L497-L498 | Lipschitz images do not raise dimension
EDGE: asm:setting | source/paper.txt#cor1.10@L497-L498 | D_h a length-type metric with finite values
EDGE: ext:standard-hausdorff-measure | source/paper.txt#cor1.10@L497-L498 | the Euclidean dimension of the parameter interval [0,len] is <= 1
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-G13 (the paper's one-line proof asserts that the D_h-Hausdorff dimension of a rectifiable curve 'is 1'; the arc-length reparametrization as a 1-Lipschitz surjection [0,len] -> image and the Lipschitz-image dimension bound are made explicit here; only <=1 is needed, constant paths have dimension 0).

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
DEPS: par:sqrt83-values
ROUTES: -
ROUTE_FOR: -
EDGE: par:sqrt83-values | source/paper.txt#cor1.10@L503-L506 | the parameter values xi=1/sqrt6, Q=5/sqrt6 substituted into xi*(Q-xi+sqrt(xi^2-2*Q*xi+4))
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-G14 (arithmetic (4+sqrt15)/6 stated at L504-L506 without display; checked in S1 section 3). Overlaps the pre-marked exposition range L503-L512 only for the frozen range L503-L506.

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-G14 (the value (3+2 sqrt2)/3 is stated at L528 without display; arithmetic checked in S1 section 3; the Mathematica comment at tex:L527 uses the inverse form and is consistent).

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
DEPS: asm:setting, def:dimQ, aux:ballcontent, cor:1.11#apply-1.15, cor:1.11#arith
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#cor1.11@L523-L527 | setting at gamma=sqrt(8/3)
EDGE: def:dimQ | source/paper.txt#cor1.11@L520-L527 | quantum dimension of the boundary
EDGE: cor:1.11#apply-1.15 | source/paper.txt#cor1.11@L520-L527 | Theorem 1.8 bound
EDGE: cor:1.11#arith | source/paper.txt#cor1.11@L523-L527 | value h(2)
EDGE: aux:ballcontent | source/paper.txt#cor1.11@L523-L527 | Euclidean dimension of the boundary via dimH (AUTO-2)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor thm.cor_1_11_of_dGamma.v1 (R3, R7). The quantum-dimension hypothesis stands in for [Bet15, Theorem 3] and the Brownian-disk identification [MS15, LG19].

## Coverage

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


## Report

**Source ranges read.** source/paper.txt L200-L569 in full; TeX source consulted only for the statements/locators (formulas taken from the PDF text and the frozen anchor statements); L1004-L1012 and L1094-L1150 (opening of §3, §4) to check what Thm 1.4/1.8 proofs cite; ERRATA.md; EXTRACTION_SPEC.md; INVENTORY.md (slice A rows); review/source-audit/S1.md (summary, §2-§4, G/T lists); graph/anchor-table.md; the 19 frozen declaration files (statements only); graph/packets/slice-B.md (IDs and DEPS).

**Counts.** 56 nodes (17 theorem roots incl. the non-source roots aux:circleAvgVersion, aux:nonvacuity; 5 definitions incl. the frozen def:dimQ, def:thickPts; 1 assumption asm:setting; 26 step; 7 external), 130 EDGE lines. No route nodes (no alternate routes found in slice A). Coverage: 77 ITEM records = 66 inventory items + 11 added (`inv:L303:dimension-defs`, `inv:L317:random-independent-X`, `inv:L329:kpz-matching`, `inv:L336:circleavg-notation`, `inv:L372:cor1.7-proof`, `inv:L448:optimality-claims`, `inv:L481:strictness`, `inv:L485:geodesic-motivation`, `inv:L503:sqrt83-value`, `inv:L513:ball-boundary-bound`, `inv:L546:outline`); 35 mapped to NODE, 42 EXCLUDED.

**Cross-slice edges (to IDs not owned by A).** thm:1.4#proof (C) from thm:1.4.det; thm:1.5#proof (B) from thm:1.5.det; thm:1.8.quantum#proof and thm:1.8.euclid#proof (C) from the two (1.14)/(1.15) roots; dfg19:thm1.7.holder (E) from rem:1.9#exponents-countable. Coverage-only references (no DEPS edge): ghm15:thm4.1.lower (E) for inv:cite:L345 and inv:eq:1.11. No edge into slice B IDs other than thm:1.5#proof. A-owned IDs that B expects (asm:setting, def:dimQ, def:thickPts, aux:ballcontent, ext:standard-hausdorff-measure) are all defined.

**Alternate routes.** None.

**SOURCE_GAP nodes.** par:gamma-facts (S1-G14), aux:dimQ-finite (S1-G12; finiteness conjunct of the anchors), cor:1.6#select-root (the KPZ equation has two roots; selecting the smaller needs a.s. dimQ <= d_gamma), eq:1.15#h-monotone (S1 section 3 / S2-P5), rem:1.9#exponents-countable (S1-Q5).

**New ext: IDs introduced by A.** ext:dzz18-dgamma, ext:dg18-dgamma, ext:gm19c-thm1.2, ext:standard-hausdorff-measure, ext:standard-holder-dim (Hoelder/Lipschitz images and dimension, used by Remark 1.9 and Cor 1.10), ext:base-gff-existence, ext:base-circleavg-version. No other new IDs. New non-spec A-internal step/definition IDs (not external): def:1.1, eq:1.5, eq:1.8, par:gamma-facts, par:sqrt83-values, eq:1.15#h-monotone, aux:dimQ-finite, aux:version-unique, aux:circleAvgVersion#add-continuous, thm:1.3#reexport, and the `#indep-reduce` R2 companions (thm:1.4#indep-reduce, thm:1.5#indep-reduce, cor:1.6#indep-reduce).

**Uncertainties.**
1. asm:setting has DEPS on def:1.1 and eq:1.5 (assumption nodes with dependencies may not lint); alternative is to make it dependency-free and list those in consumers.
2. cor:1.6#select-root depends on thm:1.8.quantum. This is acyclic only if slice C's thm:1.8.quantum#proof does not use Cor 1.6/1.7 (AUTO-11 routes the d_gamma bound via the upper half of Thm 1.5). Please verify against slice C.
3. Spec lists the thick-point dimension (1.11) as an input of Cor 1.7; the paper text (L372-L375) uses only Cor 1.6 and the value in (1.12), so I added no edge from cor:1.7 to ghm15:thm4.1.lower.
4. aux:version-unique is a new step node (AUTO-3 "two versions agree a.s.") consumed by thm:1.5.det only; slice B's proof uses one canonical version.
5. The statement/dimension-finiteness conjunct (dimQ != top) is routed through rem:1.9 via aux:dimQ-finite; slice C may also establish it in thm:1.4#proof.
6. ext:dzz18-dgamma and ext:dg18-dgamma both kept per spec though they describe one fact (orchestrator may merge).
7. The paper-range L503-L506 of cor:1.10.sqrt83 overlaps the pre-marked exposition range L503-L512; I kept the pre-marked citation items EXCLUDED and added `inv:L503:sqrt83-value` as NODE.
8. thm:1.3 does not depend on asm:setting (pure existence/uniqueness); the Thm 1.3 locator L284-L294 extends past the frozen range L284-L285 for the proof/bridge text.

**Confirmations.** No Lean evidence was sought (only the statements of the frozen anchor files were read, plus anchor-table identity fields copied exactly, FROZEN_* fields for the 19 A-owned anchors verbatim from graph/anchor-table.md); no anchor ABI was edited or inferred; Lean was not run; nothing was committed; no subagents; the only file written is graph/packets/slice-A.md (the generator script lived in the session scratchpad).
