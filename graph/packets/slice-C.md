# Slice C extraction packet (paper.txt L1004-L1457: Sections 3 and 4)

EXTRACTOR: extractor-C/sonnet
CORPUS: source/paper.txt (sha256 9556b4f5e01cffcc6ad52a012888585985cfc1a0afdee08cf50d7fae928002c3) L1004-L1457; formulas read in source/arxiv-src/metric-kpz-final.tex; DFG+19 source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex (cited items only)
STANDING_ASSUMPTIONS: asm:setting

## Nodes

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
DEPS: asm:setting, red:normalize, thm:1.5#proof-lower, par:gamma-facts
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#thm-1.4-upper-optimal-alpha@L1005-L1006 | setting of Section 3 (gamma, D, h, Q, xi)
EDGE: red:normalize | source/paper.txt#thm-1.4-upper-optimal-alpha@L1005-L1006 | WLOG X bounded deterministic and h normalized
EDGE: thm:1.5#proof-lower | source/paper.txt#thm-1.4-upper-optimal-alpha@L1009-L1016 | lower bound on dimγ(X ∩ T_h^alpha) from Section 2.3, evaluated at its maximizer alpha*; maximization is elementary calculus
EDGE: par:gamma-facts | source/paper.txt#thm-1.4-upper-optimal-alpha@L1009-L1016 | Q^2-2 dim0 X >= 0 for dim0 X <= 2, so alpha* = Q - sqrt(Q^2-2 dim0 X) is defined and lies in the alpha range [-2,2] required by Theorem 1.5
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
DEPS: thm:1.4#upper-optimal-alpha, thm:1.4#lower-dgamma-bound, ext:standard-hausdorff-measure, def:dimQ
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.4#upper-optimal-alpha | source/paper.txt#thm-1.4-upper-invert@L1017-L1018 | (3.1) gives dimγ X >= alpha*/xi
EDGE: thm:1.4#lower-dgamma-bound | source/paper.txt#thm-1.4-upper-invert@L1017-L1018 | a-priori dimγ X <= d_γ (finite, at most (2Q-alpha*)/xi) so that F(s) >= F(alpha*/xi) = dim0 X on the increasing branch (S2 2.1)
EDGE: ext:standard-hausdorff-measure | source/paper.txt#thm-1.4-upper-invert@L1017-L1017 | monotonicity dimγ(X ∩ T) <= dimγ X
EDGE: def:dimQ | source/paper.txt#thm-1.4-upper-invert@L1017-L1017 | dimγ is the Hausdorff dimension of (X,D_h); monotonicity dimγ(X cap T) <= dimγ X is applied to this quantity
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
DEPS: ext:ds11-circleavg-indep, ext:ds11-circleavg-bm, asm:setting, red:normalize
ROUTES: -
ROUTE_FOR: -
EDGE: ext:ds11-circleavg-indep | source/paper.txt#lem-3.1-independence@L1029-L1030 | circle-average increment independent of the field minus its circle average inside the ball [DS11, Section 3.1]
EDGE: asm:setting | source/paper.txt#lem-3.1-independence@L1030-L1033 | Axioms II (locality) and III (Weyl scaling) of the LQG metric, with a random additive constant h_{2r}(z)
EDGE: red:normalize | source/paper.txt#lem-3.1-independence@L1029-L1029 | normalization h_1(0)=0 and whole-plane GFF law
EDGE: ext:ds11-circleavg-bm | source/paper.txt#lem-3.1-independence@L1029-L1030 | t -> h_{e^-t}(z) - h_1(z) is a standard Brownian motion, so h_1(z)-h_{2r}(z) is centred Gaussian with variance log(r^-1) - log 2
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
DEPS: asm:setting, red:normalize, ext:ds11-circleavg-cov
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#lem-3.1-variance-bound@L1047-L1048 | h is a whole-plane GFF so circle averages are jointly Gaussian
EDGE: red:normalize | source/paper.txt#lem-3.1-variance-bound@L1047-L1048 | normalization h_1(0)=0 makes h_1(z) a centred Gaussian increment
EDGE: ext:ds11-circleavg-cov | source/paper.txt#lem-3.1-variance-bound@L1047-L1048 | covariance of circle averages, continuous in z, gives Var(h_1(z)) bounded uniformly on compact K
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
DEPS: thm:1.4#lower-markov-bc, aux:ballcontent, ext:standard-hausdorff-measure, def:dimQ
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.4#lower-markov-bc | source/paper.txt#thm-1.4-lower-content-to-dim@L1090-L1091 | covers with summable small sums
EDGE: aux:ballcontent | source/paper.txt#thm-1.4-lower-content-to-dim@L1090-L1091 | dimγ (D_h-Hausdorff dimension) via covers; carrier change Euclidean balls -> D_h-diameters
EDGE: ext:standard-hausdorff-measure | source/paper.txt#thm-1.4-lower-content-to-dim@L1090-L1091 | H^ell_{D_h}(X)=0 implies dimension <= ell; max D_h-diameter <= (sum)^{1/ell} -> 0
EDGE: def:dimQ | source/paper.txt#thm-1.4-lower-content-to-dim@L1090-L1091 | the conclusion dimγ X <= ell is a statement about the quantum dimension of the frozen definition
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
DEPS: asm:setting, par:gamma-facts
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#thm-1.8-bounds-monotone@L1098-L1100 | xi=γ/d_γ, Q: continuity at the threshold x=2-γ^2/2 uses (2-γ^2/2)/(ξ(Q-γ)) = d_γ
EDGE: par:gamma-facts | source/paper.txt#thm-1.8-bounds-monotone@L1098-L1100 | Q>2, xi(Q-2)>0 and positivity of the radicands 4-2x (x<2) and 4-2Q xi ell+xi^2 ell^2 (ell<2/(xi Q)) make both bounds real-valued and continuous
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
DEPS: asm:setting, red:normalize, thm:1.8#bounds-monotone, ext:standard-hausdorff-measure, def:dimQ, aux:ballcontent, ext:ds11-wpgff-affine-invariance
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#thm-1.8-reduce-unit-square@L1095-L1100 | Axioms III (Weyl) and IV (translation, dilation) for a countable family of translations
EDGE: red:normalize | source/paper.txt#thm-1.8-reduce-unit-square@L1095-L1096 | normalization of h (Weyl with random constants, S1-G1)
EDGE: thm:1.8#bounds-monotone | source/paper.txt#thm-1.8-reduce-unit-square@L1098-L1100 | dim(X) = sup_j dim(X_j) and monotone bounds give the claim for X from the claims for X_j
EDGE: ext:standard-hausdorff-measure | source/paper.txt#thm-1.8-reduce-unit-square@L1096-L1100 | countable stability of dimension for the pieces z_j+[0,1]^2
EDGE: def:dimQ | source/paper.txt#thm-1.8-reduce-unit-square@L1096-L1100 | dimγ(X) = sup_j dimγ(X cap (z_j+[0,1]^2)) for the quantum dimension of the frozen definition
EDGE: aux:ballcontent | source/paper.txt#thm-1.8-reduce-unit-square@L1096-L1100 | dim0 as the paper ball-content dimension identified with dimH (AUTO-2) for the same countable-stability step
EDGE: ext:ds11-wpgff-affine-invariance | source/paper.txt#thm-1.8-reduce-unit-square@L1096-L1100 | each translate h(.+z_j) minus its additive constant is again a normalized whole-plane GFF (translation and scale invariance of the law modulo constants)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
DEPS: def:Dn, asm:setting, par:gamma-facts
ROUTES: -
ROUTE_FOR: -
EDGE: def:Dn | source/paper.txt#thm-1.8.quantum-partition@L1156-L1157 | classes partition the squares of D_n
EDGE: asm:setting | source/paper.txt#thm-1.8.quantum-partition@L1148-L1155 | ξ,Q for the partition endpoints
EDGE: par:gamma-facts | source/paper.txt#thm-1.8.quantum-partition@L1148-L1155 | xi(Q-2)>0, so that s_0 = xi(Q-2)-zeta > 0 for zeta < xi(Q-2) and the partition lies in (0,xi Q]
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
DEPS: thm:1.4#lower-dgamma-bound, ext:standard-hausdorff-measure, def:dimQ
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.4#lower-dgamma-bound | source/paper.txt#thm-1.8.quantum-dgamma-branch@L1179-L1181 | dimγ [0,1]^2 <= d_γ a.s. (AUTO-11 edge from Theorem 1.4 lower half)
EDGE: ext:standard-hausdorff-measure | source/paper.txt#thm-1.8.quantum-dgamma-branch@L1179-L1181 | dimγ X <= dimγ [0,1]^2 for X ⊂ [0,1]^2
EDGE: def:dimQ | source/paper.txt#thm-1.8.quantum-dgamma-branch@L1179-L1181 | monotonicity dimγ X <= dimγ [0,1]^2 of the quantum dimension of the frozen definition
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
DEPS: thm:1.8.quantum#dgamma-branch, asm:setting, thm:1.8#bounds-monotone
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.8.quantum#dgamma-branch | source/paper.txt#thm-1.8.quantum-choose-x-ell@L1179-L1182 | WLOG dim0 X<2-γ^2/2
EDGE: asm:setting | source/paper.txt#thm-1.8.quantum-choose-x-ell@L1182-L1186 | ξ, Q, γ in (4.7)
EDGE: thm:1.8#bounds-monotone | source/paper.txt#thm-1.8.quantum-choose-x-ell@L1186-L1188 | continuity of x -> x/(xi(Q-sqrt(4-2x))) on [0,2-γ^2/2) lets x -> dim0 X and ell -> the bound
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: thm:1.8.quantum#cover-to-dimension
KIND: step
TITLE: From (4.9) to dimγ X <= ell (carrier change)
STATEMENT_SOURCE: source/paper.txt#thm-1.8.quantum-cover-to-dimension@L1197-L1203
PROOF_SOURCE: source/paper.txt#thm-1.8.quantum-cover-to-dimension@L1197-L1203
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
DEPS: thm:1.8.quantum#sum-over-n, thm:1.8.quantum#dyadic-cover, aux:ballcontent, ext:standard-hausdorff-measure, def:dimQ
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.8.quantum#sum-over-n | source/paper.txt#thm-1.8.quantum-cover-to-dimension@L1197-L1203 | (4.9): the sums over S(n_0) tend to 0, which is what implies dimγ X <= ell
EDGE: thm:1.8.quantum#dyadic-cover | source/paper.txt#thm-1.8.quantum-cover-to-dimension@L1189-L1196 | the squares of S(n_0) cover X
EDGE: aux:ballcontent | source/paper.txt#thm-1.8.quantum-cover-to-dimension@L1199-L1203 | dimγ via covers by sets of small D_h-diameter (dimH = content dimension)
EDGE: ext:standard-hausdorff-measure | source/paper.txt#thm-1.8.quantum-cover-to-dimension@L1199-L1203 | max D_h diameter <= (sum)^{1/ell} -> 0 so H^ell_{D_h}(X)=0
EDGE: def:dimQ | source/paper.txt#thm-1.8.quantum-cover-to-dimension@L1197-L1203 | the conclusion dimγ X <= ell concerns the quantum dimension of the frozen definition
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
DEPS: red:normalize, asm:setting, ext:standard-gaussian-tail, ext:ds11-circleavg-bm, ext:ds11-circleavg-cov
ROUTES: -
ROUTE_FOR: -
EDGE: red:normalize | source/paper.txt#lem-4.3-direct-gaussian-tail@L1304-L1312 | h_1(0)=0 a.s., so the Gaussian is h_{2^{-n}}(z)-h_1(0)
EDGE: asm:setting | source/paper.txt#lem-4.3-direct-gaussian-tail@L1304-L1312 | the whole-plane GFF h of the setting
EDGE: ext:standard-gaussian-tail | source/paper.txt#lem-4.3-direct-gaussian-tail@L1304-L1312 | Gaussian upper tail bound
EDGE: ext:ds11-circleavg-bm | source/paper.txt#lem-4.3-direct-gaussian-tail@L1304-L1312 | h_{2^{-n}}(z)-h_1(z) is a Brownian increment of variance n log 2
EDGE: ext:ds11-circleavg-cov | source/paper.txt#lem-4.3-direct-gaussian-tail@L1304-L1312 | covariance gives Var(h_1(z)) bounded uniformly in z in [0,1]^2, hence Var(h_{2^{-n}}(z)-h_1(0)) = n log 2 + O(1)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Adopted repair AUTO-12 (S2 §4.3, G6). Uniformity in z over [0,1]^2 is G2.

NODE: lem:4.3#direct-combine
KIND: step
TITLE: Prop 3.1 at every centre combined with the Gaussian tail: P[S in R_m] <= 2^{-g(n)+o(m)}
STATEMENT_SOURCE: source/paper.txt#lem-4.3-direct-combine@L1304-L1313
PROOF_SOURCE: review/source-audit/S2.md#g6@L159-L161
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Adopted repair AUTO-12. Exponent monotonicity: g decreasing and 2n-g increasing on (0,tm], so the maximum of the sum is at n=floor(tm) (S2 4.3).

NODE: lem:4.3#route-direct
KIND: route
TITLE: Direct route (AUTO-12): Prop 3.1 at every centre, geometry, Gaussian tail
STATEMENT_SOURCE: source/paper.txt#lem-4.3-route-direct@L1304-L1313
PROOF_SOURCE: review/source-audit/S2.md#g6@L159-L161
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
DEPS: asm:setting, red:normalize, def:Dn, def:Rm, lem:4.3#markov-count, lem:4.3#empty
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#lem-4.3@L1294-L1303 | setting
EDGE: red:normalize | source/paper.txt#lem-4.3@L1095-L1096 | normalized h
EDGE: def:Dn | source/paper.txt#lem-4.3@L1294-L1295 | squares of D_n
EDGE: def:Rm | source/paper.txt#lem-4.3@L1294-L1300 | the set R_m
EDGE: lem:4.3#markov-count | source/paper.txt#lem-4.3@L1321-L1321 | (4.16)
EDGE: lem:4.3#empty | source/paper.txt#lem-4.3@L1321-L1323 | empty case
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
DEPS: asm:setting, ext:standard-hausdorff-measure, par:gamma-facts, thm:1.8#bounds-monotone
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#thm-1.8.euclid-reduce-sum@L1356-L1360 | ξ, Q, γ in (4.22)
EDGE: ext:standard-hausdorff-measure | source/paper.txt#thm-1.8.euclid-reduce-sum@L1357-L1358 | dim0 X <= 2 for X ⊂ [0,1]^2
EDGE: par:gamma-facts | source/paper.txt#thm-1.8.euclid-reduce-sum@L1356-L1360 | xi Q < 2 and positivity of the radicand 4-2Q xi ell+xi^2 ell^2 for ell < 2/(xi Q), so (4.22) is a real condition with h(ell) < 2
EDGE: thm:1.8#bounds-monotone | source/paper.txt#thm-1.8.euclid-reduce-sum@L1360-L1363 | continuity of ell -> h(ell) lets ell -> dimγ X and x -> h(ell)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
DEPS: aux:ballcontent, thm:1.8.euclid#reduce-sum, def:dimQ
ROUTES: -
ROUTE_FOR: -
EDGE: aux:ballcontent | source/paper.txt#thm-1.8.euclid-ball-cover@L1364-L1368 | dimγ X<ell gives D_h-ball covers with small sum of diameters^ell
EDGE: thm:1.8.euclid#reduce-sum | source/paper.txt#thm-1.8.euclid-ball-cover@L1358-L1358 | ell > dimγ X
EDGE: def:dimQ | source/paper.txt#thm-1.8.euclid-ball-cover@L1364-L1368 | ell > dimγ X gives the D_h-ball covers (4.23) by definition of the quantum dimension
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
DEPS: thm:1.8.euclid#worst-case, thm:1.8.euclid#bc-closure, thm:1.8.euclid#partition, par:gamma-facts
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.8.euclid#worst-case | source/paper.txt#thm-1.8.euclid-class-sum@L1411-L1413 | the top squares are the ones summed
EDGE: thm:1.8.euclid#bc-closure | source/paper.txt#thm-1.8.euclid-class-sum@L1411-L1413 | class counts #R_{m,k} from (4.21) for k<k(ell)
EDGE: thm:1.8.euclid#partition | source/paper.txt#thm-1.8.euclid-class-sum@L1402-L1413 | classes and side length bounds 2^{-x t_{k-1} m}
EDGE: par:gamma-facts | source/paper.txt#thm-1.8.euclid-class-sum@L1405-L1407 | real radicand and t_{k(ell)} < 1/(xi Q) for ell < 2/(xi Q) in the formula (4.26) for t_{k(ell)}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: thm:1.8.euclid#cover-to-dimension
KIND: step
TITLE: From (4.24) to dim0 X <= x (Euclidean content)
STATEMENT_SOURCE: source/paper.txt#thm-1.8.euclid-cover-to-dimension@L1378-L1387
PROOF_SOURCE: source/paper.txt#thm-1.8.euclid-cover-to-dimension@L1378-L1387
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
DEPS: thm:1.8.euclid#sum-over-m, thm:1.8.euclid#assign-squares, thm:1.8.euclid#bc-closure, ext:standard-hausdorff-measure, aux:ballcontent
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.8.euclid#sum-over-m | source/paper.txt#thm-1.8.euclid-cover-to-dimension@L1382-L1387 | (4.24): sum abs(S)^x -> 0, which is what implies dim0 X <= x
EDGE: thm:1.8.euclid#assign-squares | source/paper.txt#thm-1.8.euclid-cover-to-dimension@L1378-L1380 | cover of X by B_{4abs(S)}(S) with diameter <= cabs(S)
EDGE: thm:1.8.euclid#bc-closure | source/paper.txt#thm-1.8.euclid-cover-to-dimension@L1372-L1372 | abs(S) <= 2^{-t_0 m} for S in R_m, m>=m_0, so max diameter -> 0
EDGE: ext:standard-hausdorff-measure | source/paper.txt#thm-1.8.euclid-cover-to-dimension@L1383-L1387 | H^x(X)=0 implies dimension <= x
EDGE: aux:ballcontent | source/paper.txt#thm-1.8.euclid-cover-to-dimension@L1383-L1387 | carrier change: covers with sum diam^x -> 0 give dim0 X <= x for the paper ball-content dimension identified with dimH (AUTO-2)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: In the base library (Lem3_21U). Used only by the paper's route lem:4.3#route-paper.

NODE: ext:ds11-circleavg-indep
KIND: external
TITLE: [DS11, Section 3.1]: circle average increment independent of the field inside the ball
STATEMENT_SOURCE: external:DS11#sec3.1
PROOF_SOURCE: external:DS11#sec3.1-proof
CONTRACT_ID: C.ext_ds11_sec3_1_circleavg_independence
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: h whole-plane GFF; z in C; 0<r<R
SOURCE_QUANTIFIERS: as stated in the cited source
SOURCE_CONCLUSION: h_R(z)-h_r(z) is centered Gaussian with variance log(R/r), independent of (h-h_r(z))|_{B_r(z)}
CONSTANT_SCOPE: as in the cited source
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Cited at L1029-L1030. Slice B also cites [DS11, Section 3.1] (L787); orchestrator should merge into one ID.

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Used explicitly at L1034.

## Coverage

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

## Report

**Source ranges read.** `source/paper.txt` L1004-L1457 in full (also L320-L440 and L851-L858, L663-L668 for the statements of Thms 1.4, 1.8, Prop 2.5, Lemma 2.4); TeX `source/arxiv-src/metric-kpz-final.tex` L935-L1010 (Section 3 proof and Lemma 3.1); DFG+19 TeX L2260-L2276 (Lemma 3.19), L2334-L2346 (Lemma 3.21), L1410-L1422 (Prop 3.1) to identify cited items; `ERRATA.md`; `graph/EXTRACTION_SPEC.md`, `EXTRACTOR_BRIEF.md`, `INVENTORY.md`, `anchor-table.md`; `review/source-audit/S2.md` (§2-§6, §9; binding for SOURCE_GAP and repairs). The frozen anchor files were not opened: slice C owns no frozen anchor (all 18 theorem and 2 definition anchors belong to A or B), so no `FROZEN_*` field is non-`-`.

**Counts.** 73 owned nodes: 68 source nodes (2 definitions `def:Dn`, `def:Rm`; 5 lemmas `lem:3.1`, `lem:4.1`, `lem:4.2`, `lem:4.3`; 2 routes; the rest steps or applications, including the four assemblies `thm:1.4#proof`, `thm:1.8.quantum#proof`, `thm:1.8.euclid#proof` and the sub-assemblies `thm:1.4#proof-upper` / `thm:1.4#proof-lower`) and 5 external leaves. 178 EDGE lines (176 DEPS plus 2 ROUTES). The dependency graph of the slice was checked acyclic by script.
**Coverage.** 69 `ITEM:` records: 48 mechanical inventory items plus 21 added (17 unlabeled claims/proof paragraphs/missing displays, 4 citation items); 63 mapped to NODE, 6 EXCLUDED (headings L1004, L1094, L1104, L1261; the two strategy-overview paragraphs L1106-L1115 and L1262-L1278).

**Cross-slice edges (canonical IDs not owned by C).** `asm:setting`, `red:normalize` (B), `lem:2.4` (B; from `lem:3.1#moment-scaled` and `lem:3.1#q-to-one`), `thm:1.5#proof-lower` (B; from `thm:1.4#upper-optimal-alpha`), `aux:ballcontent` (A), `ext:standard-hausdorff-measure` (A), `ext:standard-borel-cantelli`, `ext:standard-gaussian-tail`, `ext:dfg19-prop3.1`, `ext:dzz18-dgamma` (all referenced, not defined here). Edges that other slices must record on C-owned IDs: A's `thm:1.4.det/indep` DEPS on `thm:1.4#proof`, `thm:1.8.quantum` on `thm:1.8.quantum#proof`, `thm:1.8.euclid` on `thm:1.8.euclid#proof`; A's Cor 1.7 / Cor 1.6 may consume `thm:1.4#lower-dgamma-bound` (upper half of Cor 1.7 for X = C by countable stability). Internal cross-section edge required by AUTO-11: `thm:1.8.quantum#dgamma-branch` -> `thm:1.4#lower-dgamma-bound`.

**Alternate routes.** Lemma 4.3 (AUTO-12): `lem:4.3#route-paper` (-> `lem:4.3#paper-axiomIV-extension` -> `lem:4.3#paper-apply-lem3.21` -> `ext:dfg19-lem3.21`) and `lem:4.3#route-direct` (-> `lem:4.3#direct-combine` -> `ext:dfg19-prop3.1`, `direct-geometry`, `direct-gaussian-tail`). Structural choice: both routes have `ROUTE_FOR: lem:4.3#prob-all-scales` (the per-scale estimate (4.17)), not `lem:4.3` itself, because the summation (4.18), the Markov step and the empty case are shared by both routes; `lem:4.3` consumes `prob-all-scales` through `lem:4.3#sum-scales`. The orchestrator may re-point `ROUTE_FOR` if it wants the routes on `lem:4.3`.

**SOURCE_GAP nodes (24).** `thm:1.4#upper-invert`, `thm:1.4#proof-upper` (S2-2.1); `lem:3.1#variance-bound` (S2-G2); `lem:3.1#holder` (S2-P4/T3); `lem:3.1#q-to-one` (S2-G1/P4); `thm:1.4#lower-reduction`, `thm:1.4#lower-dgamma-bound`, `thm:1.4#lower-conclude` (S2-P2/Q1/P6, AUTO-11); `thm:1.8#bounds-monotone` (S2-P5); `thm:1.8#reduce-unit-square` (S2-G4); `lem:4.1#per-square` (S2-P7/G5); `thm:1.8.quantum#bc-closure` (S2-P8/P9/P11); `thm:1.8.quantum#dgamma-branch` (S2-P6/Q2); `thm:1.8.quantum#dyadic-cover` (S2-G7); `thm:1.8.quantum#class-sum` (S2-F1, AUTO-8); `def:Rm#covering` (S2-F2/P12, AUTO-9); `lem:4.2#boundary-distance` (S2-G8); `lem:4.3#route-paper`, `lem:4.3#paper-apply-lem3.21`, `lem:4.3#paper-axiomIV-extension` (S2-G6); `thm:1.8.euclid#bc-closure` (S2-T8/P9/P13); `thm:1.8.euclid#count-bound` (S2-F3, AUTO-10); `thm:1.8.euclid#class-sum` (S2-F1', AUTO-8); `thm:1.8.euclid#monotone` (S2-G12). Direct-route steps carry the S2 §4.3 repair (AUTO-12) in their NOTE, not a SOURCE_GAP.

**New `ext:` IDs (all defined in this packet).** `ext:dfg19-lem3.19`, `ext:dfg19-lem3.21`, `ext:ds11-circleavg-indep` (B also cites [DS11, Section 3.1] at L787; please dedupe/rename), `ext:standard-holder-inequality`, `ext:standard-gaussian-mgf`. Referenced but not defined (assumed to be owned by A or B): `ext:dfg19-prop3.1`, `ext:dzz18-dgamma`, `ext:standard-borel-cantelli`, `ext:standard-gaussian-tail`, `ext:standard-hausdorff-measure`. If no earlier slice defines them, the orchestrator must add them.

**Uncertainty list.**
1. Node IDs invented for steps (`<parent>#<slug>`): `thm:1.4#...`, `thm:1.8#reduce-unit-square`, `thm:1.8#bounds-monotone`, `thm:1.8.quantum#...`, `thm:1.8.euclid#...`, `lem:N#...`; `def:Dn`, `def:Rm` (spec mentions ℛ_m as (4.12), the PDF number is (4.15)). Please confirm or rename.
2. `thm:1.5#proof-lower` is used as the B-side prerequisite of the upper bound of Thm 1.4 (the source says "lower bound in Theorem 1.5 proved in Section 2.3"); `thm:1.5.det` itself was not used to avoid root-on-root edges.
3. `thm:1.4#lower-dgamma-bound` and `thm:1.8#bounds-monotone` are not source statements (STATEMENT_SOURCE points to the sentence where the source silently uses them; PROOF_SOURCE is `-`).
4. Every step node except the routes uses the node ID as the locator anchor in `source/paper.txt#...@Lx-Ly`; line numbers are `paper.txt` lines. Several `PROOF_SOURCE: -` nodes (SOURCE_GAP or direct-route steps) have no source proof text; the direct route's text is S2 §4.3/G6 (L155-L164 of `review/source-audit/S2.md`), recorded only in NOTE.
5. `thm:1.4#proof` / `thm:1.8.*#proof` are `KIND: step`; the spec calls them assembly nodes and no template kind exists for them.
6. The inventory lacks displays (4.26), (4.28); added as `inv:L1407:eq4.26`, `inv:L1435:eq4.28`. `inv:L1004:assembly-thm1.4` maps the whole of Section 3 to `thm:1.4#proof`.
7. `lem:3.1#independence` records `2r <= 1` as a hypothesis implicit in the source (S2-T1); `lem:4.1` is not stated for s = ξQ or class endpoints, handled in the consumers' SOURCE_GAP notes rather than as separate nodes.

**Confirmations.** No Lean evidence, status, axioms, proofs bodies, `Internal/`, `Infrastructure/`, `.lake/`, `review/plans`, `review/approvals`, `tools/ref` or `STATUS.md` were read or sought; no anchor ABI was edited or inferred (slice C owns no anchor); no file other than `graph/packets/slice-C.md` was written (temporary generator scripts lived only in the session scratchpad); no commit, no Lean run, no subagent.
