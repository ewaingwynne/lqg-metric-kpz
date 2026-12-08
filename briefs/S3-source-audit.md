# Source audit S3 — the cited GFF inputs: [GHM15] §3.4 and §4, [HMP10]

Read `briefs/_source_audit_common.md` first; it applies in full. Also read `review/source-audit/S1.md`
and `S2.md` (do not repeat their findings), `review/M0-survey-base-api.md` (base circle-average API,
item E) and `review/plans/frostman-borel-design.md` (Frostman for Borel sets is being built in
`LQGMetricKPZ/Infrastructure/Frostman/`: `frostman_compact` done; Borel version in progress).

Sources: GHM15 `source/secondary/1512.01223/tex/brownian_motion_kpz.tex` §3.4 (tex ~L1099–L1230:
Lemma "prop-circle-cont" = GHM Lemma 3.13?, "prop-circle-shift", "prop-gff-cont-spread" = Lemma 3.15?,
"prop-thick-local") and §4 (tex ~L1231–L1451: Thm "thm-thick-intersect" = GHM Thm 4.1, Lemmas
"prop-thick-zero-one", "prop-thick-uniform", "prop-thick-upper", "prop-thick-1pt", "prop-thick-2pt", the
lower-bound argument with Frostman and perfect thick points), and HMP10
`source/secondary/0902.3842/tex/aop498.tex` (Prop 2.1 continuity of the circle-average process, Lemma 3.4
"the usual argument", and whatever §4 of GHM15 invokes). Pin the exact GHM numbers (our paper cites GHM
Lemma 3.13, Lemma 3.15, Lemma 4.3, Thm 4.1).

Tasks:
1. For each cited result: hypotheses (zero-boundary vs whole-plane GFF, normalisation, domain), the
   version of the circle-average process used, quantifier scopes, and whether its use in our paper meets
   the hypotheses (our paper: whole-plane GFF with h_1(0) = 0, R1; footnote tex:L386 "follows from local
   absolute continuity" — under R1 is a whole-plane proof needed directly? say exactly what must be
   proved for the whole-plane normalised field).
2. Full refute-first audit of GHM Thm 4.1 for the whole-plane normalised GFF: upper bound (first moment
   with Gaussian tails, covering) and lower bound (Frostman measure on a compact subset of A, the
   perfect-thick-point measures ν_n, one- and two-point estimates, the weak limit ν supported on
   perfect thick points with positive probability, the energy bound ⇒ dimension, then the zero-one law
   upgrading positive probability to probability 1 — is that 0–1 law provable from Mathlib's
   Kolmogorov 0–1 law for the whole-plane GFF? what independent sequence?). List every G with a size
   estimate and say which pieces the base already proves (Gaussian law of circle averages, covariance
   formula, independence across scales/annuli, Kolmogorov continuity `exists_continuous_version_circleAvg`).
3. GHM Lemma 3.13 (our (2.11), modulus with exponent 99/200) and Lemma 3.15 (our Lemma 2.3):
   the exact statements for the whole-plane normalised field, a proof route from the base's
   Kolmogorov / Gaussian tools, size estimates.
4. The relation between "perfect thick points" (or whatever GHM uses) and our thick points T^α for the
   continuous version H (ERRATA AUTO-3).
5. Proposed graph structure for this cited material (nodes, edges, which are SOURCE_GAP).
