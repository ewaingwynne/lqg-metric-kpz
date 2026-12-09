# Slice E packet (secondary inputs: GHM15 sections 3.4 and 4 lower bound, HMP10, DFG+19 Thm 1.7 Holder halves)

## Nodes

NODE: hmp10:lemA.4#chaining
KIND: step
TITLE: Dyadic chaining in the modified Kolmogorov-Centsov lemma (sup over R_n^T, K_i moment bound)
STATEMENT_SOURCE: source/secondary/0902.3842/tex/aop498.tex#lem-kolm_centsov@L2143-L2169
PROOF_SOURCE: source/secondary/0902.3842/tex/aop498.tex#lem-kolm_centsov-proof@L2176-L2259
CONTRACT_ID: E.hmp10_lemA_4_chaining
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X random field on U x (0,1] with moment bound E abs(X(a)-X(b))^alpha <= C (abs(a-b)/(r wedge s))^(d+1+beta)
SOURCE_QUANTIFIERS: alpha,beta fixed; zeta > 1/alpha; gamma in (0,beta/alpha); T, n, i natural numbers; pairs a,b in dyadic grid R_n^T
SOURCE_CONCLUSION: E K_i^alpha = O(2^(-i beta)) for K_i = sup_T 2^(-gamma~ T) T^(-zeta) sup over neighbouring pairs of abs(X(a)-X(b)); hence E A^alpha < infinity for A = sup of the normalised increment ratio
CONSTANT_SCOPE: constants C, M depend on alpha, beta, zeta, gamma
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Source asserts "almost exactly the same as the usual proof" and then writes it out; the quantitative scale-dependent count (2^((i+1)(d+1)-T) pairs, 2^((T-i)(d+1+beta)) normalisation) is the substantive step. zeta > 1/alpha makes the sum over T converge; gamma < beta/alpha makes sum 2^(gamma i) K_i converge in L^alpha. No external is invoked.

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
DEPS: ext:ds11-circleavg-cov-zero-boundary, ext:standard-gaussian-moments
ROUTES: -
ROUTE_FOR: -
EDGE: ext:standard-gaussian-moments | source/secondary/0902.3842/tex/aop498.tex#prop-holder-proof@L718-L725 | second moment bound upgrades to alpha-th moment by Gaussianity
EDGE: ext:ds11-circleavg-cov-zero-boundary | source/secondary/0902.3842/tex/aop498.tex#prop-holder-proof@L652-L665 | covariance of zero-boundary circle averages is xi_r^z = tau_r^z - psi_r^z (DS08 discussion after Prop 3.1); harmonic extension derivatives O(1/r) by the maximum principle
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
SOURCE_CONCLUSION: z is an a-thick point in the HMP normalisation: lim_{t->infinity} B(z,t)/t = sqrt(2a); in the GHM normalisation alpha = sqrt(2a) this is z in thickPts(H, alpha), i.e. lim_{eps->0} H(eps,z)/log eps^-1 = alpha
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:base-circleavg-version, ghm15:def-perfect, def:thickPts
ROUTES: -
ROUTE_FOR: -
EDGE: ext:base-circleavg-version | source/secondary/0902.3842/tex/aop498.tex#lem-perfect-subset-thick-proof@L1031-L1053 | spatial continuity of the circle-average version in z at fixed t is used to pass z_{n_k} -> z
EDGE: ghm15:def-perfect | source/secondary/0902.3842/tex/aop498.tex#lem-perfect-subset-thick-proof@L1031-L1040 | definitions of E_m, F_m, E^n(z), P(a)
EDGE: def:thickPts | source/secondary/0902.3842/tex/aop498.tex#lem-perfect-subset-thick-proof@L1049-L1053 | the final line concludes membership in the thick-point set; this is the carrier the consumers (thm:1.5 lower bound) use
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
SOURCE_HYPOTHESES: z,w in H=[0,1]^2; l with w in S(z,s_l)\S(z,s_{l+1}); n>=l; a in [0,2] (alpha in [-2,2]; a=0 uses the tube bound hmp10:lemA.3#alpha-zero); E^n the perfect-point events
SOURCE_QUANTIFIERS: exists C>0 depending on D and a; for all l, z, w, n
SOURCE_CONCLUSION: P(E^n(z) cap E^n(w)) <= C^l gamma_l^(-a) s_l^(-a) P(E^n(z)) P(E^n(w)), gamma_l=prod_{k<=l} exp((1/2) sqrt(log k))
CONSTANT_SCOPE: C depends only on the domain (here fixed square) and a
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: hmp10:lem3.3#annulus-indep, hmp10:lemA.3, hmp10:lemA.3#alpha-zero, ghm15:def-perfect
ROUTES: -
ROUTE_FOR: -
EDGE: hmp10:lem3.3#annulus-indep | source/secondary/0902.3842/tex/aop498.tex#lem-two-point-proof@L1076-L1085 | independence of the retained families after dropping E_j(w), j in {l-1,l,l+1}, and E_i(z), i<=l+1
EDGE: hmp10:lemA.3 | source/secondary/0902.3842/tex/aop498.tex#lem-two-point-proof@L1086-L1100 | lower bounds P(E_m) >= C exp((a/2) sqrt(log m))/m^a for the dropped events when a>0
EDGE: ghm15:def-perfect | source/secondary/0902.3842/tex/aop498.tex#lem-two-point@L1059-L1070 | definitions of E^n(z), S_l(z) (same events as GHM, up to the normalisation alpha = sqrt(2a))
EDGE: hmp10:lemA.3#alpha-zero | source/secondary/0902.3842/tex/aop498.tex#lem-two-point-proof@L1086-L1100 | for a=0 the dropped events have probability >= c, giving the factor C^l
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S3-T4: claimed coefficient (a/2) vs derived sqrt(a/2) in the exponent: claimed <= derived iff a<=2, true on our range alpha in [-2,2]. F_{n+1} independent of E_m (m<=n) with P(F)>=c uniform. Source Markov property is for the zero-boundary field; whole-plane reading via hmp10:lem3.3#annulus-indep.

NODE: hmp10:lem3.4
KIND: step
TITLE: Weak-limit argument inside the proof of HMP Lemma 3.4: positive probability of a finite-energy measure supported on the perfect points (the usual argument cited by GHM L1445)
STATEMENT_SOURCE: source/secondary/0902.3842/tex/aop498.tex#lem-lower-bound-proof@L1146-L1211
PROOF_SOURCE: source/secondary/0902.3842/tex/aop498.tex#lem-lower-bound-proof@L1146-L1211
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-G-A7 (GHM L1445 and HMP cite "the usual argument"; Paley-Zygmund + reverse Fatou + Prokhorov + Portmanteau, 400-600 lines). This record is NOT the HMP Lemma 3.4 statement (which is P[nu_{2-a}(T)=infinity]=1 and is not used); it is the weak-limit sub-argument of its proof; the hypotheses are the moment bounds of nu_n, which are discharged by ghm15:thm4.1.lower#moments at the consumer. The a=0 Fubini case and the infinite Hausdorff measure part are EXCLUDED. Conclusion exports a measurable event G = limsup G_n with P(G)>0 on which nu exists (needed by ghm15:lem4.2#cm-saturation). The ID is kept for the existing edges.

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
DEPS: asm:setting, ext:base-circleavg-version, aux:version-unique
ROUTES: ghm15:lem3.13#route-paper, ghm15:lem3.13#route-direct
ROUTE_FOR: -
EDGE: asm:setting | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-circle-cont@L1104-L1110 | whole-plane GFF h of the setting (field part only; continuous part f does not enter)
EDGE: ext:base-circleavg-version | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-circle-cont@L1104-L1106 | the modification is the jointly continuous circle-average version (AUTO-3)
EDGE: ghm15:lem3.13#route-paper | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-circle-cont-proof@L1111-L1113 | source route
EDGE: ghm15:lem3.13#route-direct | source/secondary/0902.3842/tex/aop498.tex#prop-holder-proof@L715-L725 | whole-plane route avoiding absolute continuity
EDGE: aux:version-unique | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-circle-cont@L1104-L1106 | the bound for one continuous version transfers to any other (a.s. equal)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-F1. The source asserts the total failure probability << delta; the pair count is delta^(2-4/(1-r)) for a separated net (arbitrary nets: up to delta^(-4/(1-r))), giving exponent 7-4/(1-r) which is < 1 for r > 1/3, and delta^(5-4/(1-r)) < 1 for every r>0 without separation; the sequence zeta_n exists only for r < 3/8. FALSE as stated for r > 1/3. The lemma itself is true (repaired net: exponent 5+2r-2/(1-r) >= 2.006 for r<1/2, or ghm15:lem3.15#route-pairfree).

NODE: ghm15:lem3.15#pairfree-split
KIND: step
TITLE: Pair-free triangle split: abs(h_delta(w)-h_{delta^(1-r)}(z)) <= abs(h_delta(w)-h_delta(z)) + abs(h_delta(z)-h_{delta^(1-r)}(z))
STATEMENT_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-gff-cont-spread@L1139-L1145
PROOF_SOURCE: review/source-audit/S3.md#sec4.4@L233-L235
CONTRACT_ID: E.ghm15_lem3_15_pairfree_split
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z,w with abs(z-w)<=2 delta in B_R(0); applied at net points z', w' with abs(z'-w')<=4 delta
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Adopted route AUTO-16 / S3 section 4.4 (ii); not in the source text (the GHM L1157-L1164 is the literal union bound).

NODE: ghm15:lem3.15#pairfree-first-term
KIND: step
TITLE: Same-scale term at net pairs: P(abs(h_delta(w')-h_delta(z')) >= (1/2) sqrt(10 r) log delta^-1) is superpolynomially small (variance <= 8)
STATEMENT_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-gff-cont-spread@L1139-L1145
PROOF_SOURCE: review/source-audit/S3.md#sec4.4@L233-L235
CONTRACT_ID: E.ghm15_lem3_15_pairfree_first_term
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: net points z', w' in S_delta with abs(z'-w') <= 4 delta; z',w' in B_R(0)
SOURCE_QUANTIFIERS: pointwise, then union over the net
SOURCE_CONCLUSION: Var(h_delta(w')-h_delta(z')) <= 2(4 delta)/delta = 8, so P(abs(...) >= (1/2) sqrt(10r) log delta^-1) <= 2 exp(-(10 r/4)(log delta^-1)^2/16); union over the polynomially many net pairs is << delta
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ghm15:lem3.13#incr-var, ext:standard-gaussian-tail
ROUTES: -
ROUTE_FOR: -
EDGE: ghm15:lem3.13#incr-var | review/source-audit/S3.md#sec4.4@L235-L235 | increment variance bound with abs(r-s)=0 and abs(z'-w')<=4 delta
EDGE: ext:standard-gaussian-tail | review/source-audit/S3.md#sec4.4@L235-L235 | Gaussian tail with variance 8
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Adopted route (S3 section 4.4 (ii)).

NODE: ghm15:lem3.15#pairfree-second-term
KIND: step
TITLE: Same-centre term at net points: P(abs(h_delta(z')-h_{delta^(1-r)}(z')) >= a log delta^-1) <= 2 delta^(a^2/(2r)) with a = sqrt(10 r), exponent 5 > 2/(1-r)
STATEMENT_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-gff-cont-spread@L1139-L1145
PROOF_SOURCE: review/source-audit/S3.md#sec4.4@L233-L235
CONTRACT_ID: E.ghm15_lem3_15_pairfree_second_term
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z' in net; a = sqrt(10 r)
SOURCE_QUANTIFIERS: pointwise at net point
SOURCE_CONCLUSION: P(abs(B_{r log delta^-1}) >= sqrt(10r) log delta^-1) <= 2 delta^5; sum over the net (size delta^(-2/(1-r))) is <= delta^(5-2/(1-r)) << delta because 2/(1-r) < 4 for r < 1/2
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ghm15:lem3.14#same-centre-bm
ROUTES: -
ROUTE_FOR: -
EDGE: ghm15:lem3.14#same-centre-bm | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-circle-shift-proof@L1128-L1135 | the same-centre Brownian tail with C=0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Adopted route AUTO-16 / S3 section 4.4 (ii). S3 uses a = 3 sqrt(10r) (exponent 45); that constant leaves no slack: the discrete threshold must be strictly below the lemma's 3 sqrt(10r) (the paper's discrete event uses 2 sqrt(10r)), because ghm15:lem3.15#interpolate adds C o_eps(1) (an additive constant, not a multiple of log delta^-1). Same-centre term uses ghm15:lem3.14#same-centre-bm with C=0.

NODE: ghm15:lem3.15#pairfree-union
KIND: step
TITLE: Pair-free union bound over the net S_delta (size delta^(-2/(1-r))) and net pairs: failure << delta; threshold (1/2 + 1) sqrt(10r) + 2C <= 2 sqrt(10r) for delta small
STATEMENT_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-gff-cont-spread@L1139-L1145
PROOF_SOURCE: review/source-audit/S3.md#sec4.4@L233-L235
CONTRACT_ID: E.ghm15_lem3_15_pairfree_union
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: S_delta net; the two terms above
SOURCE_QUANTIFIERS: delta small depending on r, C
SOURCE_CONCLUSION: P((C_delta')^c and C~(C)) << delta where C_delta' = { abs(h_delta(w)-h_{delta^(1-r)}(z)) <= 2 sqrt(10 r) log delta^-1 for all abs(z-w)<=2 delta in B_R(0) } (the paper's discrete event); threshold = (1/2) sqrt(10r) + sqrt(10r) from the two terms plus 2C from the net replacement, which is <= 2 sqrt(10r) log delta^-1 for delta small (depending on r, C)
CONSTANT_SCOPE: implicit constant depends on C, R, r
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ghm15:lem3.15#pairfree-split, ghm15:lem3.15#pairfree-first-term, ghm15:lem3.15#pairfree-second-term, ghm15:lem3.15#net
ROUTES: -
ROUTE_FOR: -
EDGE: ghm15:lem3.15#pairfree-split | review/source-audit/S3.md#sec4.4@L235-L235 | decomposition at net points
EDGE: ghm15:lem3.15#pairfree-first-term | review/source-audit/S3.md#sec4.4@L235-L235 | same-scale term
EDGE: ghm15:lem3.15#pairfree-second-term | review/source-audit/S3.md#sec4.4@L235-L235 | same-centre term
EDGE: ghm15:lem3.15#net | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-gff-cont-spread-proof@L1151-L1154 | passage from the net to all points of B_R(0) on C~(C)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
SOURCE_CONCLUSION: discrete-good event: P((C_delta')^c and C~(C)) << delta for C_delta' = { abs(h_delta(w)-h_{delta^(1-r)}(z)) <= 2 sqrt(10 r) log delta^-1 for all abs(z-w)<=2 delta in B_R(0) } (the hypothesis of ghm15:lem3.15#interpolate; the lemma follows by combining it with the interpolation and ghm15:lem3.13)
CONSTANT_SCOPE: as ghm15:lem3.15
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ghm15:lem3.15#paper-union
ROUTES: -
ROUTE_FOR: ghm15:lem3.15
EDGE: ghm15:lem3.15#paper-union | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-gff-cont-spread-proof@L1155-L1167 | discrete-good event (C_delta') with failure probability << delta
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-F1: the union bound over net pairs is false as stated for r > 1/3 (see ghm15:lem3.15#paper-union). The route is retained as the source route; the repaired-net variant (S3 section 4.4 (i), exponent 5+2r-2/(1-r) >= 2.006 on (0,1/2)) is a local repair of this route.

NODE: ghm15:lem3.15#route-pairfree
KIND: route
TITLE: Lemma 3.15 by the pair-free triangle split (adopted re-route, AUTO-16)
STATEMENT_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-gff-cont-spread@L1139-L1145
PROOF_SOURCE: review/source-audit/S3.md#sec4.4@L233-L235
CONTRACT_ID: E.ghm15_lem3_15_route_pairfree
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: as ghm15:lem3.15
SOURCE_QUANTIFIERS: as ghm15:lem3.15
SOURCE_CONCLUSION: discrete-good event: P((C_delta')^c and C~(C)) << delta for C_delta' as in ghm15:lem3.15#route-paper (the hypothesis of ghm15:lem3.15#interpolate)
CONSTANT_SCOPE: as ghm15:lem3.15
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ghm15:lem3.15#pairfree-union
ROUTES: -
ROUTE_FOR: ghm15:lem3.15
EDGE: ghm15:lem3.15#pairfree-union | review/source-audit/S3.md#sec4.4@L235-L235 | discrete-good event (C_delta') with failure probability << delta
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
SOURCE_HYPOTHESES: discrete-good events C_delta' (threshold 2 sqrt(10 r) log delta^-1, as in the paper's eqn-discrete-good) with P((C_delta')^c and C~(C)) << delta; C~(C) with P -> 1 as C -> infinity. The slack 3 sqrt(10 r) - 2 sqrt(10 r) is what absorbs the additive C o_eps(1) of the interpolation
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
DEPS: ext:ds11-circleavg-bm, ext:standard-bm-tube, ext:standard-bm-slln
ROUTES: -
ROUTE_FOR: -
EDGE: ext:ds11-circleavg-bm | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-1pt-proof@L1371-L1372 | log-scale circle average is a standard BM; the event only concerns increments after time t_{n+1}
EDGE: ext:standard-bm-tube | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-1pt-proof@L1376-L1377 | positivity of a cone/tube event on [0,T0] by the support theorem, combined with the Markov property
EDGE: ext:standard-bm-slln | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-1pt-proof@L1376-L1377 | almost sure B_t/t -> 0 controls the tail beyond T0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
DEPS: hmp10:lemA.3, hmp10:lemA.3#alpha-zero, ghm15:lem4.5#cone-event, ext:ds11-circleavg-bm
ROUTES: -
ROUTE_FOR: -
EDGE: hmp10:lemA.3 | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-1pt-proof@L1372-L1375 | each factor for alpha>0: P(E_{z,j}) >= (eps_{j+1}/eps_j)^(alpha^2/2+o_j(1)) with T=log eps_{j+1}^-1 - log eps_j^-1 = log(j+1), mu=alpha
EDGE: ghm15:lem4.5#cone-event | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-1pt-proof@L1375-L1377 | factor P(F_{n+1})
EDGE: ext:ds11-circleavg-bm | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-1pt-proof@L1371-L1377 | Markov property / independent increments of the BM over disjoint time intervals
EDGE: hmp10:lemA.3#alpha-zero | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-1pt-proof@L1372-L1375 | each factor for alpha=0 (S3-P8): P(E_{z,j}) >= c; alpha<0 follows by B -> -B
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
DEPS: ext:standard-frostman-borel, ext:standard-hausdorff-measure, ext:ds11-wpgff-affine-invariance, aux:version-unique
ROUTES: -
ROUTE_FOR: -
EDGE: ext:standard-frostman-borel | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#thm-thick-intersect@L1256-L1258 | replaces [Peres, Thm B.2.5] (closed subset of Hausdorff dimension >= d) by Davies: compact subset of positive H^d measure
EDGE: ext:standard-hausdorff-measure | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#sec-thick-lower@L1343-L1344 | countable stability: one of countably many dyadic unit-square pieces has positive H^d measure
EDGE: ext:ds11-wpgff-affine-invariance | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#sec-thick-lower@L1343-L1344 | translation (and scaling) invariance of the normalised whole-plane GFF modulo constants; thick points unchanged by constants
EDGE: aux:version-unique | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#sec-thick-lower@L1343-L1344 | invariance of T^alpha under the transformations needs the version to be canonical
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S3-P13: a Frostman measure with mu(B(x,r))<=C r^d has finite energy only for exponents d'<d; the final exponent d-alpha^2/2 is a supremum over d anyway. S3 energy_split: abs(x-y)^-d >= (1+sqrt 2)^-d abs(z-w)^-a abs(x-y)^-b (G-A6a).

NODE: ghm15:thm4.1.lower#moments
KIND: step
TITLE: Moments of nu_n: E nu_n(A)=1 (half-open squares), E nu_n(A)^2 <= K, E I_b(nu_n) <= K for b<d'-alpha^2/2
STATEMENT_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#lower-proof@L1421-L1445
PROOF_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#lower-proof@L1421-L1445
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S3-P4 (closed squares make E nu_n(A)=2 when mu charges grid lines), S3-T2 (display typo dnu_n should be dmu in the diagonal term of E I_b(nu_n)); S3 section 3.4 step 6 (S3.md L146-L149; G-A6b, 500-800 lines with the splitting). The source computation is GHM L1421-L1445; the audit supplies the repairs.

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-G-A9: cited without proof; not in Mathlib (150-250 lines from the mass distribution principle).

NODE: ghm15:thm4.1.lower#positive-prob
KIND: step
TITLE: Positive probability of the lower bound: P(dim_H(T^alpha cap K') >= b) > 0
STATEMENT_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#lower-proof@L1445-L1449
PROOF_SOURCE: source/secondary/1512.01223/tex/brownian_motion_kpz.tex#lower-proof@L1445-L1449
CONTRACT_ID: E.ghm15_thm4_1_lower_positive_prob
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: moments of nu_n as above; K' compact subset of A
SOURCE_QUANTIFIERS: b<d'-alpha^2/2
SOURCE_CONCLUSION: there is a measurable event G (= limsup G_n of hmp10:lem3.4) with P(G)>0 on which, pathwise and deterministically in omega (steps 3-8 use only continuity of H), dim_H(T^alpha cap K') >= b; in particular P(dim_H(T^alpha cap K') >= b) > 0 (outer measure)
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
EDGE: hmp10:lem3.2 | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#lower-proof@L1449-L1449 | P^alpha subset T^alpha pathwise, and K' closed gives P^alpha subset K' (eqn-perfect-contain), used for the energy-dimension step
EDGE: ghm15:thm4.1.lower#energy-dim | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#lower-proof@L1449-L1449 | finite energy => dimension >= b
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
DEPS: aux:version-unique, ext:base-circleavg-version
ROUTES: -
ROUTE_FOR: -
EDGE: ext:base-circleavg-version | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-zero-one@L1264-L1266 | continuous version for the field and for continuous functions (circleAverage of a continuous function is continuous)
EDGE: aux:version-unique | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-zero-one@L1264-L1266 | identifies the continuous version of h+f with H_h + continuous part
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
SOURCE_CONCLUSION: there are deterministic constants a,a^ >= 0 with dim_H(T^alpha cap A) = a and dim_H(T^^alpha cap A) = a^ almost surely (source shape); consumed form (AUTO-18): for each b, if G is a measurable event with P(G)>0 on which dim_H(T^alpha cap A) >= b holds for every omega in G, then dim_H(T^alpha cap A) >= b almost surely (outer-measure a.e.)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, aux:version-unique
ROUTES: ghm15:lem4.2#route-paper, ghm15:lem4.2#route-cm
ROUTE_FOR: -
EDGE: asm:setting | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-zero-one@L1261-L1263 | whole-plane GFF h of the setting (field part)
EDGE: ghm15:lem4.2#route-paper | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-zero-one@L1264-L1266 | source route (Hewitt-Savage on ONB)
EDGE: ghm15:lem4.2#route-cm | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-zero-one@L1264-L1266 | Cameron-Martin 0-1 route (AUTO-18)
EDGE: aux:version-unique | source/secondary/1512.01223/tex/brownian_motion_kpz.tex#prop-thick-zero-one@L1264-L1266 | T^alpha defined through the canonical continuous version
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-G1 (same Weyl-scaling reduction as red:normalize of slice B: the DFG+19 statement is for the whole-plane GFF h and U bounded open; our setting has a continuous part and possibly an additive constant). S2 section 5.5 step (4), about 30 lines.

NODE: dfg19:thm1.7.holder#apply-prop3.18
KIND: application
TITLE: Apply [DFG+19, Prop 3.18] with bold-r = 1, c_1 = 1, h_1(0) = 0: failure probability <= C eps^p for eps < eps_0
STATEMENT_SOURCE: source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#prop-holder-uniform@L2247-L2253
PROOF_SOURCE: source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#prop-holder-uniform@L2384-L2391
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
EDGE: ext:dfg19-prop3.18 | source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#prop-holder-uniform@L2391-L2391 | Prop 3.18 (uniform bi-Holder estimate with polynomially high probability) is the quantitative form that gives the existence halves; instantiated with bold-r = 1
EDGE: ext:dfg19-thm1.5 | review/source-audit/S2.md#sec5.5@L205-L205 | step (1): c_r = r^(xi Q) for the strong metric (so c_1 = 1)
EDGE: dfg19:thm1.7.holder#reduce-normalized | source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#thm-optimal-holder@L453-L458 | Prop 3.18 is stated for the normalised whole-plane GFF
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
SOURCE_HYPOTHESES: D_h a length metric inducing the Euclidean topology on C; K_j = closed ball of radius j; bi-Holder lower bound abs(u-v)^chi' <= D_h(u,v) for u,v in K_{j+1}, abs(u-v) <= eps_{j+1}
SOURCE_QUANTIFIERS: j in N; z in K_j; r~ < delta_j
SOURCE_CONCLUSION: exists delta_j>0 such that for z in K_j and D_h-radius r~ < delta_j the D_h-ball B~_r~(z) lies in K_{j+1} (compactness of K_j and of the sphere of radius j+1, and D_h a length metric inducing the Euclidean topology) and sup over u in B~_r~(z) of abs(u-z) <= r~^(1/chi'), so the Euclidean radius is at most r~^(1/chi') with exponent 1/chi' < 1/(xi(Q+2))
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2 section 5.5 (b). SOURCE_GAP: S1-G8 (D_h-balls are Euclid-bounded: a D_h-ball of small radius around K_j stays in K_{j+1}); this localisation is what the consumer prop:2.5#holder-step needs and is not in the DFGPS statement. This is the form used in the proof of Prop 2.5 (paper.txt L971-L977).

NODE: dfg19:thm1.7.holder
KIND: theorem
TITLE: DFG+19 Theorem 1.7 (positive Holder halves): D_h is locally bi-Holder with respect to the Euclidean metric with exponents chi<xi(Q-2) and 1/chi' with chi'>xi(Q+2)
STATEMENT_SOURCE: source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#thm-optimal-holder@L453-L458
PROOF_SOURCE: source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#prop-holder-uniform@L2384-L2391
CONTRACT_ID: E.dfg19_thm1_7_holder
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: gamma in (0,2); D a weak gamma-LQG metric (here: the strong metric of asm:setting, a special case); h a whole-plane GFF (here: GFF plus continuous function, R1: U = C); U open bounded (here U = C, exhausted by the compact balls K_j)
SOURCE_QUANTIFIERS: almost surely; for every exponent chi < xi(Q-2), resp. every exponent chi' with 1/chi' < ... i.e. every chi'' < 1/(xi(Q+2)); the exponents are fixed before omega (rational exponents suffice)
SOURCE_CONCLUSION: a.s. the identity map (U, Euclid) -> (U, D_h) is locally Holder continuous with every exponent smaller than xi(Q-2), and the inverse map (U, D_h) -> (U, Euclid) is locally Holder continuous with every exponent smaller than 1/(xi(Q+2)); the global-constant and radius forms are derived in the child steps global-const and metric-to-euclid
CONSTANT_SCOPE: Holder constants and neighbourhoods are random; exponents fixed before omega; sharpness (no Holder exponent above) EXCLUDED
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Used in the derivation of the energy method (Peres-Moerters Thm 4.27) for ghm15:thm4.1.lower#energy-dim.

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
SOURCE_CONCLUSION: Cov(h_r(z),h_s(w)) = -(1/(2 pi)) integral over the circle of radius s around w of log max(r, abs(y-z)) d(arc)(y) + (normalisation constant) for all r,s>0, z,w (equals -log max(r,s,abs(z-w)) + const when the two circles do not cross, i.e. abs(z-w) <= abs(r-s) or abs(z-w) >= r+s); increments over separated annuli are uncorrelated; the increment variance bound E abs(h_r(z)-h_s(w))^2 <= C (abs(z-w)+abs(r-s))/min(r,s) follows (base incCov_self_le, S3 N3)
CONSTANT_SCOPE: as in the cited source
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Used for increment variance bounds and independence over annuli. The "-log max" closed form is only for non-crossing circles; the exact statement is the integral form. Zero-boundary analogue: ext:ds11-circleavg-cov-zero-boundary.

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Used to translate a dyadic unit square piece to [0,1]^2 and rescale in GHM L1343 (modelled via base affine invariance by S3, audit).

NODE: ext:ds11-circleavg-cov-zero-boundary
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: reviewer-E/sonnet
REVIEWER: reviewer-global/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Only needed on the paper route of ghm15:lem3.13 (via hmp10:prop2.1). Not in the base (no zero-boundary GFF there). The route-direct avoids it.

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: reviewer-E/sonnet
REVIEWER: reviewer-global/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-P8. GHM says "Fix alpha > 0" and HMP A.3 needs mu > 0, but Thm 1.5 is needed at alpha = 0 (Cor 1.6 at dim^0 X = 0 only trivially). HMP treats a = 0 only via Fubini for Lebesgue measure, which does not cover Borel A. Not in the source.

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: reviewer-E/sonnet
REVIEWER: reviewer-global/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Used for P(F_{z,n+1}) >= c in ghm15:lem4.5#cone-event (the extractor mislabelled this as Borel-Cantelli). Time inversion t B_{1/t} is a BM, so the statement follows from continuity at 0; may also be proved in the project via the base BM.


## Coverage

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


## Report

**Source ranges read.** Spec, brief, template, anchor table, ERRATA AUTO-15..19, S3 audit (complete), S2 section 5.5 and the S1/S2 notes it points to. TeX: GHM15 `brownian_motion_kpz.tex` L1095-L1457 (section 3.4 Lemmas 3.13-3.15, Prop 3.16 skimmed; section 4 Thm 4.1, Lemmas 4.2-4.6, lower-bound proof); HMP10 `aop498.tex` L620-L850 (Prop 2.1, Markov), L976-L1262 (Lemmas 3.2-3.4), L2030-L2075 (Lemma A.3), L2141-L2262 (Lemma A.4); DFG+19 `lqg-metric-estimates-final.tex` L429-L470 (Thm 1.5, Thm 1.7), L2240-L2442 (Prop 3.18, Lemmas 3.20, 3.22, sharpness); our paper `paper.txt` L336-L348, L468-L482, L612-L622, L900-L908, L962-L980 (use sites). Slice B packet read only for the IDs it consumes.

**Counts.** 73 nodes (16 external, 6 route, 35 step, 1 application, 11 lemma, 1 proposition, 2 theorem, 1 definition); 123 EDGE lines (DEPS plus ROUTES). Coverage: 66 ITEM records, 45 mapped to nodes, 21 EXCLUDED. No frozen anchors are owned by slice E (FROZEN_* are `-` everywhere).

**Canonical IDs defined as required.** `ghm15:thm4.1.lower`, `ghm15:lem3.13`, `ghm15:lem3.14`, `ghm15:lem3.15` (+ `ghm15:lem3.15#route-paper` with SOURCE_GAP S3-F1, `ghm15:lem3.15#route-pairfree`, both with ROUTE_FOR `ghm15:lem3.15`), `hmp10:prop2.1`, `dfg19:thm1.7.holder`. Additional public IDs: `ghm15:lem4.2` (zero-one, with `#route-paper`/`#route-cm`), `ghm15:lem4.5`, `ghm15:lem4.6`, `ghm15:def-perfect`, `ghm15:version-unique`, `hmp10:lemA.3`, `hmp10:lemA.4`, `hmp10:lem3.2`, `hmp10:lem3.3`, `hmp10:lem3.4`.

**Cross-slice edges (canonical IDs not owned by E).** `asm:setting` (A), `def:thickPts` (A), `ext:standard-hausdorff-measure` (A), `ext:base-circleavg-version` (A), `ext:ds11-circleavg-indep` (B/C), `ext:standard-borel-cantelli` (B), `ext:standard-gaussian-tail` (B). Consumers of E (from B's packet): `lem:2.3` -> `ghm15:lem3.15`; eq (2.21) -> `ghm15:lem3.13`, `hmp10:prop2.1`; `thm:1.5#proof-lower` -> `ghm15:thm4.1.lower`; `prop:2.5` Holder step -> `dfg19:thm1.7.holder`; A (Cor 1.7, Rem 1.9) -> `ghm15:thm4.1.lower`, `dfg19:thm1.7.holder`. `dfg19:thm1.7.holder` and `ghm15:thm4.1.lower` also list `asm:setting`; the other field-only steps do not (note below).

**Alternate routes.** `ghm15:lem3.15#route-paper` (literal net-pair union bound, S3-F1) vs `#route-pairfree` (AUTO-16). `ghm15:lem3.13#route-paper` (HMP Prop 2.1 plus absolute continuity [ig1]) vs `#route-direct` (modified KC applied to the whole-plane increment moments; not stated in the source, adopted because the base lacks absolute continuity, S3-Q1). `ghm15:lem4.2#route-paper` (Hewitt-Savage on an ONB) vs `#route-cm` (Cameron-Martin 0-1, AUTO-18).

**SOURCE_GAP nodes.** `ghm15:lem3.15#paper-union` and `ghm15:lem3.15#route-paper` (S3-F1); `ghm15:lem3.13#abscont-transfer` (S3-Q1/P1); `hmp10:lem3.3#annulus-indep` (S3-G-A3); `hmp10:lem3.4` (S3-G-A7, "the usual argument"); `ghm15:thm4.1.lower#reduce` (S3-Q1/Q2/Q3, G-A1); `ghm15:thm4.1.lower#energy-dim` (S3-G-A9); `ghm15:lem4.2#route-paper` (S3-Q6, no ONB and measurability); `ghm15:thm4.1.lower` (S3-G-A1..A10 umbrella); `dfg19:thm1.7.holder#reduce-normalized` (S1-G1, same Weyl-scaling reduction as `red:normalize`).

**New `ext:` IDs introduced (owned by E).** `ext:dfg19-prop3.18`, `ext:dfg19-thm1.5`, `ext:standard-frostman-borel` (Davies plus Frostman, compact form per AUTO-17), `ext:standard-mass-distribution`, `ext:standard-kolmogorov-centsov`, `ext:standard-paley-zygmund`, `ext:standard-prokhorov` (with Portmanteau), `ext:standard-hewitt-savage`, `ext:base-zero-one-ratshift`, `ext:standard-bm-tube`, `ext:standard-girsanov-cm`, `ext:ds11-circleavg-bm`, `ext:ds11-circleavg-cov`, `ext:standard-gaussian-moments`, `ext:ig1-prop3.2`, `ext:ds11-wpgff-affine-invariance`. Referenced but not defined here (other slices): `ext:ds11-circleavg-indep`, `ext:standard-borel-cantelli`, `ext:standard-gaussian-tail`, `ext:standard-hausdorff-measure`, `ext:base-circleavg-version`. Not used: `ext:dfg19-prop3.1/3.9/lem3.19/lem3.21`, `ext:ms17-prop2.8`, `ext:standard-gaussian-mgf`, `ext:standard-holder-inequality`.

**Uncertainties.**
1. `ghm15:version-unique` may duplicate the AUTO-3 uniqueness step owned by slice A (name collision risk; orchestrator to merge).
2. `asm:setting` is listed only on the public GHM results (`lem3.13`, `lem3.14`, `lem3.15`, `lem4.2`, `lem4.5`, `lem4.6`, `thm4.1.lower`, `def-perfect`) and on DFG nodes that use the metric, not on field-only steps and not on `hmp10:*` (HMP statements are for the zero-boundary field). The setting also contains D and f, which these results do not use.
3. `hmp10:lem3.3`, `hmp10:lem3.2`, `hmp10:lemA.*` are modelled for the whole-plane field (AUTO-17), though HMP states them for zero-boundary on U; this is recorded in NOTE, not in a separate route.
4. In `ghm15:lem3.15` the routes supply the discrete-good estimate that `#interpolate` consumes, but the DEPS list `#interpolate` directly (shared closure); no DEPS edge `#interpolate -> route` exists (it would be circular with the route-for edge).
5. `hmp10:lem3.4` is a conditional lemma (moment bounds are premises); their discharge is at the consumer `ghm15:thm4.1.lower#moments` and `#positive-prob`.
6. `ext:dfg19-thm1.5` is described per the spec ("c_r = r^(xi Q)"); the DFG+19 source statement (Thm 1.5) only gives c_{delta r}/c_r = delta^(xi Q + o(1)); the exact normalisation is the base/GM19c strong-metric convention.
7. Statement of `dfg19:thm1.7.holder` includes the two derived forms (constant form, metric-to-Euclid form) because slices A and B consume these forms; the source theorem is only the Holder-continuity statement.
8. DFG+19 Prop 3.18 is the TeX label `prop-holder-uniform` (L2247); numbering taken from the spec and S2, not independently checked against the compiled PDF.
9. The numbering HMP Lemma A.3 / A.4 follows S3 section 1; I did not recheck against the compiled PDF.
10. The `ext:dfg19-prop3.18` and `ext:base-zero-one-ratshift` notes mention base lemma names that were quoted from S2/S3 audits only.

**Confirmations.** No Lean evidence was sought (no Lean file, `.lake`, `Internal`, `Infrastructure`, `STATUS.md`, or proof body was read; base facts are quoted only as recorded in the S1-S3 audits). No anchor ABI was edited or inferred (slice E owns no anchors). The only project file written is `graph/packets/slice-E.md`; a generator script lived in the session scratchpad. No commit, no Lean run, no subagents.
