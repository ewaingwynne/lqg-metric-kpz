# M0 survey: base library API versus the KPZ formalization (Gwynne-Pfeffer, arXiv:1905.11790)

Base: `/home/ewain/lqg-metric-kpz/.lake/packages/lean-formalizations` (leobon12/lean-formalizations @ d9e0f7d).
Paths below are relative to its `LQGMetric/` directory unless stated. Namespace `LQGMetric`; ours is `LQGMetricKPZ`.
Read-only survey. No Lean probes were run (the base was compiling in the background).

Conventions.
- Status: FOUND (usable as is), PARTIAL (a usable fragment, or hypotheses we must discharge), MISSING.
- "Signature" is verbatim where a full signature is quoted. Entries marked [abridged] condense binders that I read in source but did not copy character for character. Section `variable`s hide binders in several files (e.g. `{γ} {D} {c}`), so re-read the file before importing.
- "Unconditional" means: a base theorem with no open Prop-node hypothesis, or one whose hypotheses are discharged by exhibited base terms (chain given).
- Certificate: VERIFICATION.md reports no sorry and no extra axioms in the 6,322 public files. `theorem11_proved`, `theorem12_proved` and `main_result` depend only on propext, Classical.choice and Quot.sound.

---------------------------------------------------------------------
## 0. Headline findings

1. W1 (joint continuity of `circleAvg`): NOT proved for the pointwise `circleAvg`. See section E.
2. All DFGPS inputs we need (Prop 3.1, 3.9, 3.10, Lemma 3.19, 3.21, `DFGPSScaling`) are unconditional via named chains rooted at `l53HbadBAll_proved` and `LM.lmLem3_1a`. See section D. A ready-made wrapper file exists (`SmallGammaGeodesics/Core/GMInputs.lean`) but its import closure is heavy, so we should rebuild the chain in `LQGMetricKPZ`.
3. Strong => weak is unconditional (`GM.gm_eq1_15`), with c_r = r^(ξQ).
4. DFGPS Thm 1.7 (a.s. optimal Hölder) is not stated in the base. Only the probabilistic ingredients are (Prop 3.18, Lemma 3.20, 3.22).
5. Nothing in the base on Hausdorff dimension of random sets, thick points, Frostman for Borel sets or KPZ.
6. `2 < dGamma γ` is not stated, though it follows in a few lines from `GMXiQBound` and `1 ≤ dGamma`.

---------------------------------------------------------------------
## A. Statement layer (`Statement/`)

### A1. Fields and distributions (`Statement/Field.lean`) - FOUND
- `DistOn U` is 𝓓'(U,ℝ) with the cylinder σ-algebra. `abbrev DistC := DistOn ⊤`; `TestC` is the test-function type.
- `restrictTo`, `ofCont`, `addFun h f := h + ofCont f`, `addConst h c`, `testAffinePull`.
- `affineComp r z h := (r^2)⁻¹ • h.comp (testAffinePull r z)`.
- `bumpTest n x`: normalized ContDiffBump with outer radius 2^-n.
- `circleAvg h r z := limUnder atTop fun n => Real.circleAverage (fun x => h (bumpTest n x)) z r`.
  Caveat: this is a pointwise `limUnder`, so it is junk-valued (arbitrary `Classical.choice` value) wherever the limit fails to exist. Every usage must go through an a.s. existence lemma (section E).
- `heatMollify`, `heatKernel`, `heatTrunc`.
Use: the ambient field type for the whole paper.

### A2. GFF (`Statement/GFF.lean`) - FOUND
- `structure IsWholePlaneGFF (h : Ω → DistC) (P : Measure Ω) : Prop` with fields `measurable`, `gaussian` (`IsGaussianProcess` of the pairings on `TestC0`), `centered`, `covariance_eq` (`logCov`, kernel -log|x-y|).
- `IsNormalizedWPGFF h P := IsWholePlaneGFF h P ∧ ∀ᵐ ω ∂P, circleAvg (h ω) 1 0 = 0`.
- `IsGFFPlusCont h P`: h measurable and ∃ f : Ω → C(ℂ,ℝ) measurable with `IsWholePlaneGFF (h - ofCont f)`. `IsGFFPlusBddCont` likewise with bounded f.
- `GFFExist.exists_normalizedWPGFF`, `GFFExist.exists_wholePlaneGFF` (`Field/ExistGFF.lean`) give existence of a normalized whole-plane GFF on some probability space.
Use: the field of the paper; whole-plane normalization is the paper's convention (ruling R1).

### A3. Metric (`Statement/Metric.lean`) - FOUND
- `ContMetric := {d : C(ℂ×ℂ,ℝ) // IsContinuousMetric d}`; `ContMetric.Space`, `pt`, `len`.
- `ContMetric.internal D U z w := internalEDist (D.pt '' U) ..` valued in ℝ≥0∞ (internal metric on U). `IsLength`.
- `weylScale ξ f D z w`; `TendstoInProbLU`, `AEDeterminedBy`.
Use: D_h and internal metrics D_h(·,·;U). Internal distances are ENNReal-valued; plan for `ENNReal.ofReal`/`toReal` coercions.

### A4. LQG metric predicates (`Statement/LQGMetric.lean`) - FOUND
- `IsStrongLQGMetric γ D`: fields measurable, length, locality (F : DistOn U → ℂ → ℂ → ℝ≥0∞ measurable with `internal U = F (restrictTo U h)`), weyl, coord (D_h(r u+z, r v+z) = D_{addConst (affineComp r z h) (Q γ * log r)}(u,v)).
- `IsWeakLQGMetric γ D c`: measurable, length, locality, weyl, translation, tightness (`TightAcrossScales ξ D c`).
- `TightAcrossScales ξ D c`: c>0, ∃ Λ>1, Λ⁻¹ δ^Λ ≤ c(δr)/c(r) ≤ Λ δ^-Λ, plus tightness of the normalized rescalings X_r := ((c r)⁻¹ exp(-ξ circleAvg (h ω) r 0)) • D.comp (scaleArgs r) for `IsWholePlaneGFF h P`.
- Both quantify over `{Ω : Type}`. Our paper fixes a single probability space only after instantiating.
Use: the hypotheses of every theorem in our paper (strong metric D_h for γ ∈ (0,2)).

### A5. Existence / uniqueness (`Statement/Thm12.lean`, `Assembly/MainFinal.lean`) - FOUND, unconditional
- `Thm12.lean`: `theorem12Shape γ`, `Theorem12 := ∀ γ, theorem12Shape γ`. Existence: a strong metric whose LFPP limit holds for `IsGFFPlusBddCont h`. Uniqueness: ∃ C>0 with D_h = C·D'_h a.s.
- `Assembly/MainFinal.lean`: `theorem l53HbadBAll_proved : DZZ.L53HbadBAll` (:31); `theorem theorem11_proved : Theorem11`; `theorem theorem12_proved : Theorem12 := CONF.theorem12_openR_hbadB l53HbadBAll_proved` (:40); `theorem main_result : Theorem11 ∧ Theorem12 ∧ ∃ (Ω : Type) _ P _ (h : Ω → DistC), IsNormalizedWPGFF h P`.
Use: for each γ ∈ (0,2) a strong metric exists, so our theorem's hypothesis is non-vacuous.

### A6. Dimension parameters (`Statement/Dimension.lean`, `Statement/Basic.lean`) - FOUND (with junk branch)
- `Q γ := 2/γ + γ/2`; `Q_pos`.
- `chiDZZ γ := if hχ : ∃ χ, 0<χ ∧ IsLGDExponent γ χ then hχ.choose else 1/2` (junk branch 1/2).
- `dGamma γ := 2 / chiDZZ γ`; `xiGamma γ := γ / dGamma γ`.
Use: d_γ and ξ = γ/d_γ. No lemma says the genuine branch is taken; positivity holds on both branches, and all downstream results are proved for the definition as stated.

---------------------------------------------------------------------
## B. Parameter facts

| Fact | Status | Name / location | Note |
|---|---|---|---|
| 0 < chiDZZ, dGamma, xiGamma | FOUND | `DG.chiDZZ_pos`, `DG.dGamma_pos`, `DG.xiGamma_pos` (`Papers/DG/`) | unconditional |
| ξQ = 1 - dgLambda γ | FOUND | `DG.xiGamma_mul_Q` (`Papers/DG/XiQBound.lean`) | |
| 1 ≤ dGamma γ | FOUND | `DG.one_le_dGamma (hchi : ChiLeTwo)`, with `DG.chiLeTwo` proved (`Papers/DG/BallMass.lean`, via `ballMassTail`) | unconditional |
| `GMXiQBound` (ξQ - 1 - ξ²/2 < 0) | PARTIAL | def in `Blueprint/DFGPSEstimates.lean`; discharged by `DG.gmXiQBound_of_dgThm1_5' hDG`, exposed as `gmXiQBound_holds` in `SmallGammaGeodesics/Core/GMInputs.lean` | chain in section D |
| ξ < 1 | FOUND | `DFGPS.P41.xiGamma_lt_one (hXQ : GMXiQBound)` | needs GMXiQBound |
| ξ < 2 | FOUND | `DDDF.S6D.xiGamma_lt_two` | |
| 2 < Q γ for γ ∈ (0,2) | FOUND | `Q_gt_two {γ} (hγ0) (hγ2) : 2 < Q γ` in `Papers/DFGPS/P3_10TailProb.lean:132` (namespace to be confirmed), also `DDDF.S6D.two_lt_Q'` | |
| 2 < dGamma γ | MISSING | not stated | Short derivation: from GMXiQBound and 1 ≤ d one gets d(d-2) > γ²(d-1)/2 ≥ 0, so d > 2. Gap item 7. |
| chiDZZ takes the non-junk branch | MISSING | not stated | Only indirect (the Thm 1.2 chain exists). Not needed if every statement is phrased for the definition. |
| small γ: |dGamma γ - 2| ≤ C₀ γ | FOUND | `GaussianLQG.dimensionInput_holds` | not needed for fixed γ |

Use: the paper's constants ξ = γ/d_γ, Q, and d_γ > 2 (used to make exponents positive in the KPZ formula).

---------------------------------------------------------------------
## C. Strong => weak

### C1. `GM.gm_eq1_15` - FOUND, unconditional
File `Papers/GM/S1/Eq115.lean:28`.
`theorem GM.gm_eq1_15 {γ} (hγ : 0 < γ) {D} (hD : IsStrongLQGMetric γ D) : IsWeakLQGMetric γ D (fun r => r ^ (xiGamma γ * Q γ))` [abridged]
- c_r = r^(ξQ); the tightness constant is Λ = |ξQ| + 2. Uses `ae_circleAvg_affineComp` (section E).
- Related: `GM.gm_eq1_15_of_circleAvg` (takes the circle-average hypothesis `hcirc` explicitly), `GM.tightAcrossScales_of_strong`, `GM.gm_s1_7` (C·D is weak), `IsStrongLQGMetric.translation`, `GM.gm_s1_12`, `GM.gm_s1_13`.
Use: lets every DFGPS weak-metric statement be applied to D_h with c_r = r^(ξQ). Then `scaleFac ξ c h r z = r^(ξQ) * exp(ξ circleAvg h r z)`.

---------------------------------------------------------------------
## D. DFGPS inputs

All the nodes are Prop-valued defs in `Papers/DFGPS/Nodes.lean`, `Blueprint/`, `Papers/DG/Blueprint.lean`. Each is discharged below. The ready-made `SmallGammaGeodesics/Core/GMInputs.lean` has these as named theorems (`*_holds`); recreate them in our own file to avoid its import closure.

### D0. Discharge chain (unconditional)
Roots (all unconditional):
- `LM.lmLem3_1a : LMLem3_1a` (`Papers/LM/L3_4M6.lean:102`, via `lmNestCanonLeaf`).
- `LM.lmThm1_6 : LMThm1_6`; `MarkovFinal.lmLem2_1 : Blueprint.LMLem2_1` (`Field/MarkovFinal.lean`).
- `DG.L37Q.dgLem3_7 : DGLem3_7`; `DG.dgProp3_16_of_lem37 DG.L37Q.dgLem3_7 : DGProp3_16`.
- `l53HbadBAll_proved : DZZ.L53HbadBAll` (`Assembly/MainFinal.lean:31`).
Steps (names as in GMInputs.lean):
1. `dzzInputsDGForm_holds := DG.dzzInputsDGForm_of (DZZ.dzzInputsDG_of_exp (DZZ.dzzLem53ExpAll_of_hbadB l53HbadBAll_proved))`
2. `dgThm1_5KU_holds := DG.wire_dgThm1_5KU_of DG.L37Q.dgLem3_7 (DG.dgProp3_16_of_lem37 DG.L37Q.dgLem3_7) dzzInputsDGForm_holds`
3. `dgProp3_21_holds := DG.wire_dgProp3_21_of DG.L37Q.dgLem3_7 dzzInputsDGForm_holds`
4. `dfgpsScaling_holds : DFGPSScaling := DFGPS.dfgpsScaling_of_lem3_6 LM.lmLem3_1a (DFGPS.L36.lem3_6_of_DG dgThm1_5KU_holds dgProp3_21_holds)`
5. `DGThm1_5` is `DG.wire_dgThm1_5_of ...` or `GaussianLQG.dgThm1_5_holds` (`GaussianLQG/LQG/Dimension.lean`).
Wiring cross-check: `Assembly/MainReducedS.lean` (`gm_weak_uniqueness_reducedS`) shows `hS := DFGPS.dfgpsScaling_of_lem3_6 h31a (DFGPS.L36.lem3_6_of_DG hKU hP321)` and `h38 := DFGPS.dfgpsLem3_8_of hS h31a`. That theorem itself keeps hypotheses open (hDG, hKU, hP321, hC27, hC14, hP412), which we do not need.

### D1. Prop 3.1 (two-set distance, paper label `prop-two-set-dist`, TeX line 1414) - FOUND, unconditional
- `DFGPS.Prop3_1` (`Papers/DFGPS/Nodes.lean`): U open connected, K₁ K₂ compact connected disjoint non-singleton; `SuperPolyHighProbA` for `A⁻¹ scaleFac ≤ setDistIn ≤ A scaleFac`.
- Discharge: `DFGPS.prop3_1 (h31a : LMLem3_1a) : Prop3_1` (`Papers/DFGPS/T1_5Asm.lean`), applied to `LM.lmLem3_1a`.
- Variants: `prop3_1_centre` (`T1_5Centre.lean`), `prop3_1_centre_plane` (`L4_5Det.lean`).
Use: our Lemma 4.3-type comparison of D_h-distance between sets to scaleFac; applies to connected compacts, not directly to squares (gap 6).

### D2. Prop 3.9 (diameter moment, `prop-diam-moment`, :1747) - FOUND, unconditional
- `DFGPS.Prop3_9` (Nodes.lean): ∀ γ D c, `IsWeakLQGMetric γ D c`, U K, p < 4 dGamma γ/γ² → ∃ Cp, ∀ (Ω,P,h) with `IsNormalizedWPGFF`, ∀ 𝕣>0, `∫⁻ (ofReal (scaleFac ξ c (h ω) 𝕣 0)⁻¹ * internalDiam (D (h ω)) (scaleSet 𝕣 0 K) (scaleSet 𝕣 0 U))^p ≤ ofReal Cp` [abridged].
- Discharge: `DFGPS.prop3_9_of (h31 : Prop3_1) (hS : DFGPSScaling) : Prop3_9` (`P3_10TailMain.lean`) with `h31 := DFGPS.prop3_1 LM.lmLem3_1a`, `hS := dfgpsScaling_holds`.
- Negative exponents: `prop3_9_nonpos`, `diam_K_lower_tail` (`P3_9Neg.lean`).

### D3. Prop 3.10 (internal-metric moment, `prop-internal-moment`, :1757) - FOUND, unconditional
- `DFGPS.Prop3_10` (Nodes.lean); `prop3_10_of ... : Prop3_10` (`P3_10TailMain.lean`), same arguments as D2. Tail lemmas `diam_rS_upper_tail`, `diamTailRS_of`.

### D4. Lemma 3.19 (small-ball diameter, `lem-ep-diam`, :2264) - FOUND, unconditional
- `Lem3_19U` (`Papers/DFGPS/L3_19.lean`): for s ∈ (0, ξQ), internalDiam (D g) (ball z (ε𝕣)) (ball z (2ε𝕣)) ≤ ofReal (ε^s scaleFac ..) except with probability ≤ ε^((ξQ-s)²/(2ξ²) - ζ). Also `Lem3_19SqU`, `ProbExpRateU`.
- `U`-forms choose their constants before (Ω, P, h): good for us (uniform in the space).
- Discharge: `L319.lem3_19U_of (h39 : Prop3_9) (hS : DFGPSScaling) : Lem3_19U` (`L3_19Fin3.lean`), or the full-assembled `DFGPS.lem3_19U LM.lmLem3_1a hKU hP` / `lem3_19SqU` (`DFGPSM2Asm.lean`).
- Moment form: `L319.moment_eps` (`L3_19Fin.lean:37`), for ρ ≤ r: ∫⁻ (ofReal (scaleFac ξ c (h ω) r z)⁻¹ * internalDiam (D (h ω)) (ball z (ρ/2)) (ball z ρ))^p ≤ ofReal ((c ρ/c r)^p * exp((log r - log ρ)(pξ)²/2) * C). General centre z. Close to our Lemma 2.4-type moment bound.

### D5. Lemma 3.21 (cross-annulus lower bound, `lem-ep-cross`, :2337) - FOUND, unconditional
- `Lem3_21U` (L3_19.lean): for s > ξQ, ofReal(ε^s scaleFac) ≤ setDist (D g) (ball z (ε𝕣)) (sphere z (2ε𝕣)) except with probability ≤ ε^((s-ξQ)²/(2ξ²) - ζ).
- Discharge: `L321.lem3_21U_of (h31 : Prop3_1) (hS : DFGPSScaling) : Lem3_21U` (`L3_21Proof3.lean`); full `DFGPS.lem3_21U LM.lmLem3_1a hKU hP` (`DFGPSM2Asm2.lean`).
- Support: `L321.cross_neg_moment` (`L3_21Proof2.lean`), `setDistIn_le_setDist`, `setDist_eq_setDistIn`, `indepFun_setDistIn` (`L3_21Proof.lean`).

### D6. Other DFGPS nodes (for completeness)
- `DFGPSLem3_8` (geodesic existence input): `CONF.dfgpsLem3_8_of_exp (DZZ.dzzLem53ExpAll_of_hbadB l53HbadBAll_proved)` (`Papers/CONF/S3T39KC3.lean`); also `DFGPS.dfgpsLem3_8_of hS h31a`. Exposed as `dfgpsLem3_8_holds` (`SmallGammaGeodesics/Geodesic/Basic.lean`).
- `DFGPSProp3_18` (uniform Hölder, `prop-holder-uniform`, :2247): `DFGPS.dfgpsProp3_18_cited`, `dfgpsProp3_18_of` (`P3_18.lean`). Uses `PolyHighProbU`; bi-Hölder bounds for χ < ξ(Q-2), χ' > ξ(Q+2).
- `DFGPSLem3_20` (Hölder upper, :2317): `DFGPS.dfgpsLem3_20_cited` (`DFGPSM2Asm.lean`). `DFGPSLem3_22` (Hölder inverse, :2367): `dfgpsLem3_22_of` (`L3_22Main.lean`).
- `DFGPSProp4_1` (line path, :2444): `dfgpsProp4_1_holds`.
- `MQThm1_2Weak := MQ.mqThm1_2Weak dfgpsLem3_8_holds` (`Papers/MQ/SphereMain.lean:173`).

### D7. `DFGPSScaling` (`Blueprint/DFGPSScaling.lean`) - FOUND, unconditional (step 4 of D0)
`def DFGPSScaling : Prop := ∀ γ, 0<γ → γ<2 → ∀ D c, IsWeakLQGMetric γ D c → ∀ ζ>0, ∃ δ₀>0, ∀ δ∈(0,δ₀), ∀ r>0, δ^(ξQ+ζ) ≤ c(δr)/c r ∧ c(δr)/c r ≤ δ^(ξQ-ζ)` [abridged].
Use: lets us treat c_r as r^(ξQ) up to polynomial slack for any weak metric, which is how Prop 3.9, Lemma 3.19 and Lemma 3.21 are proved.

### D8. Thm 1.7 (optimal Hölder exponents, `thm-optimal-holder`, :453) - MISSING at theorem level; PARTIAL via D6
- No a.s. local-Hölder statement for the identity map (Euclidean to D_h and back) exists. Search for `HolderOnWith` in `LQGMetric/` found nothing.
- Ingredients present: `DFGPSProp3_18`, `DFGPSLem3_20`, `DFGPSLem3_22`. Remaining: Borel-Cantelli over dyadic scales and a covering argument to get the a.s. statement, plus the sharpness (non-Hölder) direction, which is not stated at all.
- Use: our paper needs the Hölder exponents χ, χ' to compare Euclidean and D_h-dimension (KPZ dimension relation). Gap 5.

### D9. Thm 1.5 (metric scaling, `thm-metric-scaling`, :429) and Thm 1.8 (`thm-moment`, :485)
- Thm 1.5 corresponds to `DFGPSScaling` (D7) and `DGThm1_5` (`Papers/DG/Blueprint.lean:76`; `dgLambda`), unconditional via D0.
- Thm 1.8 moments: covered by Prop 3.9 / 3.10 (D2, D3).

---------------------------------------------------------------------
## E. GFF and circle averages (`Field/`) - W1 is critical

### E1. W1 verdict: PARTIAL, the pointwise statement is MISSING
Question: is a.s. the map (r,z) ↦ `circleAvg (h ω) r z` jointly continuous on (0,∞)×ℂ, and is its limit defining equation ever exceptional?
Answer from source:
- Existence of the limit is proved only for each fixed (r,z), almost surely: `CircleAvg.ae_tendsto_mollAvg (hh : IsWholePlaneGFF h P) (z) {r} (hr : 0<r) : ∀ᵐ ω ∂P, ∃ a, Tendsto (fun n => mollAvg (h ω) n z r) atTop (𝓝 a)` [abridged] (`Field/CircleAvgRate.lean`).
- Joint continuity is proved only for a version: `exists_continuous_version_circleAvg` (`Field/CircleAvgKolm.lean:173`): ∃ H : ℝ → ℂ → Ω → ℝ, (∀ ω, ContinuousOn on (Ioi 0 ×ˢ univ)) ∧ ∀ r>0, ∀ z, H r z =ᵐ[P] circleAvg (h ω) r z - circleAvg (h ω) 1 0 [abridged]. Proof by Kolmogorov-Čentsov with p = 8, a = 4 in d = 3 (`QuantumZipper.KolmN.exists_continuous_modification_N`); the dyadic-convergence conjunct is discarded.
- Normalized case: `exists_isGFFCircleAverage_normalized` (`Field/CircleAvgBridge.lean`): H r z =ᵐ circleAvg (h ω) r z. Also `exists_isGFFCircleAverage`, `isPreBrownianReal_circleAvg` (t ↦ h_{e^-t}(z) - h_1(z) is Brownian).
- Version in the DFGPS layer: `structure IsCircleAvgVersion (h) (P) (H) : Prop` with `cont` and `ae_eq` (H r z =ᵐ circleAvg (h ω) r z), and `exists_isCircleAvgVersion (hh : IsWholePlaneGFF h P)` (`Papers/DFGPS/L2_3Tail.lean`).
- NOT proved: a.s., ∀ (r,z) simultaneously, circleAvg (h ω) r z = H r z (or even that the limit exists for all (r,z) simultaneously). That needs locally uniform convergence of the mollified averages. The template to copy is `Papers/DFGPS/L2_1PolarJoint*.lean` (`ae_eventually_gaussDiff3_le`, Weierstrass M-test), which does it for the heat kernel.
- No uniqueness lemma for continuous versions was found. It is easy (continuous functions agreeing on a countable dense set), a few lines.
Consequence for the paper: the KPZ proofs only use circleAvg at countably many grid points (a.s. equal to H there), so they are compatible with working through `IsCircleAvgVersion`. Recommended design: define thick points T^α via the version H (obtained from `exists_isCircleAvgVersion`), and add a uniqueness lemma; if the paper needs the statement for the pointwise `circleAvg` itself, prove the simultaneous-agreement lemma (gap 4).

### E2. Supporting field API - FOUND
- `Field/CircleAvgLaw.lean`: `map_cInc` (increment is Gaussian with variance via `incCov`), `variance_cInc_one : Var[cInc h r z 1 z; P] = |log r|`, `covariance_cInc`.
- `Field/CircleAvgIndep2.lean`: `CircleAvgIndep.indepFun_circleAvg_restrict (hh : IsWholePlaneGFF h P) z {ρ r} (hρ : 0<ρ) (hρr : ρ ≤ r) (U : Opens ℂ) (hU : U ⊆ closedBall z ρ) : IndepFun (fun ω => circleAvg (h ω) ρ z - circleAvg (h ω) r z) (fun ω => restrictTo U (addConst (h ω) (-circleAvg (h ω) ρ z))) P`. Use: independence of the local field from the circle-average increment (our Lemma 2.1 type decomposition, Markov-type).
- `Field/CircleAvgAffine.lean`: `ae_circleAvg_affineComp` (:194), `map_affine_sub_circleAvg` (:214): the law of h(r·+z) - h_r(z) equals the law of h for normalized h. Use: scale invariance.
- `Field/GFFInvariance.lean`: `IsWholePlaneGFF.affineComp`, `IsWholePlaneGFF.addConst`.
- `Field/MeasurableAvg.lean`: `measurable_circleAvg_left`.
- `Field/CircleAvgRate.lean`: `ae_circleAvg_addConst`, `ae_circleAvg_addConst_one_zero`.
- `Field/MarkovFinal.lean`: `MarkovFinal.lmLem2_1 : Blueprint.LMLem2_1`, unconditional. `LMLem2_1 := ∀ Ω P h, IsNormalizedWPGFF h P → ∀ V : Opens ℂ, Disjoint V (sphere 0 1) → ∃ hh hz, ...`: harmonic part measurable w.r.t. `fieldSigmaClosed h Vᶜ`, zero-boundary part independent. Also `lmLem2_1_bdd`. Use: Markov property for the GFF on domains avoiding the unit circle; other centres need `map_affine_*`.
- DFGPS Lemma 2.1 variants (`Papers/DFGPS/L2_1*.lean`): `lem2_1_uncond`, `lem2_1HeatJoint`.

### E3. Growth, tails, Hölder modulus
- Growth at large radii: `lem2_3` (`Papers/DFGPS/L2_3.lean`). Growth bound |h_r(z)| ≤ C·max(A log(1/r), (log r)^(1/2+ζ), 1): `lem2_2`, `small_bound` (`Papers/DFGPS/L2_2.lean`), built on `QuantumZipper.R18.RTHmp.hmp_ae_eventually_le`.
- Gaussian tails of suprema: `blk_tail`, `pt_tail` (`Papers/DFGPS/L2_3Tail.lean`), via Borell-TIS: `Gaussian/SupTailField.lean`: `tail_iSup_le`, `tail_iSup_abs_le`, `tail_iSup_abs_le_gaussian`, all requiring a continuous-path hypothesis `hc : ∀ ω, Continuous fun t => X t ω` (so they are usable for H, not for pointwise circleAvg).
- Hölder modulus with explicit exponent: MISSING. Kolmogorov-Čentsov gives only continuity here (p = 8, a = 4 would give an exponent below 1/8). Our paper's (2.21) is [GHM15 Lemma 3.13] with exponent 99/200 and probability tending to 1. Gap 3.
- [GHM15 Lemma 3.15] (our Lemma 2.3: |h_r(w) - h_{r^(1-ρ)}(z)| ≤ 3√(10ρ) log(1/r) for all grid points): MISSING.
- Brownian-motion hitting / thick-point (Bessel-like) estimates for circle averages: only `isPreBrownianReal_circleAvg`; no maximal inequality for Brownian motion with drift was found.

### E4. Alternate model `LQGDimension.IsGFFCircleAverage` - PARTIAL
Separate field model (continuous in z for fixed radius only). Related by `exists_isGFFCircleAverage`. Not needed if we use `IsCircleAvgVersion`.

---------------------------------------------------------------------
## F. Metric API

- Weyl scaling a.s.: `IsStrongLQGMetric.ae_dist_addConst` and the weak analogue (`Metric/WeylLQG.lean`): a.s. ∀ c z w, `(Dm (addConst (h ω) c)).1 (z,w) = exp(ξ c) * (Dm (h ω)).1 (z,w)`. FOUND.
- Locality with function: `ae_internal_addFun_of_eq_const` (D_{h+f}(·,·;U) = e^c D_h(·,·;U) when ξf ≡ c on open U) and `ae_dist_addFun`-style bounds. FOUND.
- `ContMetric.internal_univ_of_isLength (hD : D.IsLength) z w : D.internal univ z w = ENNReal.ofReal (D.1 (z,w))` [abridged]. FOUND.
- `ContMetric.internal_le_of_unitSpeed`. FOUND.
- `MetricGeometry.internalEDist_eq_edist_of_le_infEDist`: D(u,v;V) = D(u,v) when edist u v ≤ infEDist u (frontier V); needs `ProperSpace`, `IsLengthSpace`. FOUND (used to compare internal and global distances).
- `Metric/InternalOps.lean`: internal metric scaling, `infEDist_compl_eq_infEDist_frontier`, first-hit lemmas. FOUND.
- `Metric/WeylScaling.lean`: `ContMetric.smul`, `affine`, `weylScale_affine`. FOUND.
- Set distances: `setDistIn D A B V := ⨅ u∈A, ⨅ v∈B, D.internal V u v` (`Papers/DFGPS/Defs.lean`); `internalDiam D A V := ⨆ u∈A, ⨆ v∈A, D.internal V u v`, `setDist`, `scaleFac ξ c h r z := c r * Real.exp (ξ * circleAvg h r z)`, `ballM`, `filledBall`, `fieldSigma`, `IsXiAdditive2` (`Blueprint/M2Defs.lean`); `scaleSet r z K` (`Blueprint/DFGPSEstimates.lean`).
- Geodesics: `IsGeod01`, `IsGeodesicL`, `UniqueGeod` (M2Defs). `GM.gm_S1_1` (needs `DFGPSLem3_8`) and `GM.gm_S1_2` (needs `MQThm1_2Weak`) in `Papers/GM/S2/Geodesics.lean`; `MQ.mqThm1_2Weak` (`Papers/MQ/SphereMain.lean:173`). Unconditional via D6. In `SmallGammaGeodesics/Geodesic/Basic.lean`: `ae_existsUnique_geod01`, `ae_exists_geod01_all`, `exists_measurable_geod01`, `map_geod_eq`. Use: geodesics are only needed if our paper uses them; the KPZ proofs mostly use ball/annulus estimates.
- Balls of D_h: `ballM`, `filledBall`. Not found: a stated lemma that D_h-balls are comparable to Euclidean ones at the needed scales (that comes from Lemma 3.19 / 3.21 and Prop 3.1 via our own Lemma 4.3).
- Translation invariance: `IsWeakLQGMetric.translation` field; strong version `IsStrongLQGMetric.translation`. FOUND.

---------------------------------------------------------------------
## G. Hausdorff dimension, thick points, KPZ in the base - MISSING

- Hausdorff dimension of random sets: no theory. `Papers/DZZ` uses only `μH[1]` (1-dim Hausdorff measure). `InteractingSLE/Spec/Dimension` is about SLE and uses `dimH` only for SLE traces. Mathlib supplies `dimH`, `hausdorffMeasure`.
- Frostman lemma for Borel sets: MISSING. `QuantumZipper` `IsFrostman` is a measure condition, not the lemma. `InteractingSLE/Foundations/Measure/AnalyticUniversal.lean` shows analytic sets universally measurable (a possible helper for measurability of thick-point sets, not a proof of Frostman).
- Thick points T^α of the GFF, [GHM15] Thm 4.1 (dimension 2 - α²/2): MISSING.
- KPZ formula, or any dimension comparison Euclidean vs D_h (with d_γ): MISSING. No file mentions KPZ.
- Packing/box-counting, ball-content dimension: MISSING.
Use: all of the KPZ theorems of the paper (Euclidean and metric-dimension formulas) are ours to build.

---------------------------------------------------------------------
## Ranked gap list (largest first)

1. Hausdorff dimension and Frostman: ball-content dimension and the Frostman lemma for Borel sets, needed for [GHM15] Thm 4.1 and the KPZ proof.
2. [GHM15] section 4 thick-point machinery (T^α definition, upper and lower dimension bounds, measurability).
3. Hölder modulus of circle averages: (2.21) = [GHM15 Lemma 3.13] (exponent 99/200, probability to 1, HMP Prop 2.1), and [GHM15 Lemma 3.15] (our Lemma 2.3).
4. W1: a.s. simultaneous agreement of `circleAvg` with the continuous version for all (r,z), plus a uniqueness lemma for continuous versions. Alternative: define everything through `IsCircleAvgVersion`.
5. DFGPS Thm 1.7: a.s. local Hölder from `DFGPSProp3_18`, `DFGPSLem3_20`, `DFGPSLem3_22` by Borel-Cantelli; plus sharpness direction.
6. Lemma 4.3 for squares: Prop 3.1 is for general connected compacts, and Lemma 3.19 / 3.21 are for balls and spheres, so we need the square-to-ball comparisons.
7. `2 < dGamma γ` (short proof from `GMXiQBound` and `1 ≤ dGamma`).
8. Translation and scaling reductions (grid points, whole-plane normalization at centre z via `map_affine_*`).
9. Random-X product-space plumbing (independent random sets with an independent GFF; the base quantifies `∀ {Ω : Type}`, so product spaces must be set up in Type).
