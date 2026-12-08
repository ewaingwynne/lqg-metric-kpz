# Source audit S2 — §3 and §4 (tex:L937–L1345) and the DFGPS inputs

Read `briefs/_source_audit_common.md` first; it applies in full. Also read `review/source-audit/S1.md`
(the §1–§2 audit; do not repeat its findings, but note where §3–§4 reuse them, e.g. S1-F1: the
independence of h_{2r}(z) from (h − h_{2r}(z))|_{B_{2r}(z)} fails under h_1(0)=0 unless the field is
re-centred at z).

Range:
1. §3: proof of Thm 1.4 upper bound (tex:L944–951, the optimisation over α), Lemma 3.1 and its proof
   (tex:L957–989: the Hölder step with q → 1 "at a sufficiently slow rate", the variance of
   h_1(z) − h_{2r}(z), uniformity over z ∈ K), proof of Thm 1.4 lower bound (tex:L995–1010).
2. §4: the reduction to [0,1]² (tex:L1016–1019: is it valid for random X dependent on h? translation by a
   deterministic vector + Weyl scaling by the a.s.-continuous random function), dyadic squares, Lemma 4.1
   and proof (via DFGPS Lemma 3.19), proof of (1.14)/(4.x) upper bound for quantum dimension
   (tex:L1049–1162: partition s_k, the k(x) choice, the claim "s ↦ 2 − (ξQ−s)²/(2ξ²) − ℓs increasing below
   its max", the condition ξ(Q − √(4−2x)) < ξ(Q − ℓξ) for ℓ near x/(ξ(Q−√(4−2x))) and x < 2 − γ²/2),
   the random tiling ℛ_m (is it a tiling? does a maximal square exist for every point? note
   D_h(S, ∂B_{|S|}(S)) → 0 as |S| → 0 needs continuity of D_h; what if no ancestor fails?), Lemma 4.2,
   Lemma 4.3 ("the same proof as DFGPS Lemma 3.21", and "easily seen … still holds if n ∈ [0, tm]" via
   Axiom IV — check carefully), proof of (1.15) (tex:L1225–1345: monotonicity of
   t ↦ 2t − (1−tξQ)²/(2ξ²t) − xt on (0, 1/(ξQ)), the claim that 𝒮's neighbourhoods B_{4|S|}(S) cover X,
   the counting #(𝒮 ∩ ℛ_m) ≤ 2^{ℓm+1}). Verify all closed forms numerically in `tools/ref/`.
3. DFGPS inputs: for each of DFGPS Prop 3.1, Prop 3.9, Lemma 3.19, Lemma 3.21 and Theorem 1.7 (find them
   in `source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex`; check the numbering matches what
   our paper cites — our paper cites the 2019 arXiv version, the pinned TeX is v2), compare (i) the
   DFGPS statement, (ii) how our paper applies it (parameter substitutions such as 𝔠_r = r^{ξQ},
   U = B_2(0), K = B̄_1(0), A = r^{−ζ}), and (iii) the base's Lean statement (names in
   `review/M0-survey-base-api.md`; read the Lean source in `.lake/packages/lean-formalizations/LQGMetric/
   Papers/DFGPS/`). Report every mismatch (e.g. connectedness hypotheses, internal vs. full metric,
   uniformity in 𝕣, square vs. ball, normalisation of h). For Theorem 1.7 (not in the base at theorem
   level) give the exact statement we need for Remark 1.9 and Prop 2.5 and a proof route from the base's
   DFGPS Prop 3.18 / Lemmas 3.20, 3.22 (names in the survey), with a size estimate.
