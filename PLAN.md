# Launch plan: Lean formalization of *KPZ formulas for the Liouville quantum gravity metric*

Status: **ACCEPTED 2026-12-08.** The author took the recommended default on Q1–Q4 (§11): whole plane
(R1), deterministic + product-space random X (R2), conditional √(8/3) versions (R3), unmodified Lake
dependency (R4); recorded in `ERRATA.md`. Everything else is an orchestrator default under the
approval policy of §10.
Repository: private `https://github.com/ewaingwynne/lqg-metric-kpz`, local `~/lqg-metric-kpz`,
default branch `master`.

## 1. Goal and pinned sources

Formalize every numbered result of Gwynne–Pfeffer, *KPZ formulas for the Liouville quantum gravity
metric* (arXiv:1905.11790v2, Trans. AMS; 28 pp.), together with the displayed claims and cited
inputs its proofs use. The release must compile with **no `sorry`, no `admit`, no custom axioms**.
`#print axioms` may show only `propext`, `Classical.choice` and `Quot.sound`. The only hypotheses
allowed are the definitions of the objects (the γ-LQG metric axioms, the GFF), the stated premises
and author rulings.

| File (`source/`, hashes in `source/SHA256SUMS`) | Role |
|---|---|
| `kpz.pdf` | compiled paper (arXiv v2). **Result numbers follow the PDF** (Thm 1.3 … Lemma 4.3). |
| `arxiv-src/metric-kpz-final.tex` | arXiv TeX source. Authoritative for formulas. |
| `paper.txt` (`pdftotext -layout`, 1646 lines) | line locators `paper.txt:Lx-Ly`. |
| `secondary/1905.00380/` | [DFG+19] = DFGPS, *Weak LQG metrics and LFPP* (v2 PDF + TeX). Source of Lemmas 2.4, 2.7, 4.1, 4.3 and Remark 1.9. |
| `secondary/1512.01223/` | [GHM15] Gwynne–Holden–Miller (v5 PDF + TeX). §3.4 circle-average continuity (Lemma 2.3, (2.11)), §4 thick points ∩ Borel set = (1.7). |
| `secondary/0902.3842/` | [HMP10] Hu–Miller–Peres, *Thick points of the GFF* (v3). Used by [GHM15 §4] and (2.11). |

## 2. Inventory (PDF numbering; `paper.txt` lines)

| § | Items | Disposition |
|---|---|---|
| 1.2 | Def 1.1 (curve length, length space, internal metric, continuous metric) L210; **Def 1.2** (γ-LQG metric, Axioms I–IV) L248; Q, ξ = γ/d_γ (1.3); **Thm 1.3** (existence/uniqueness) L284 | Defs **reused** from the base formalization (§3). Thm 1.3 is the base's proved `Theorem12`: a re-export anchor. |
| 1.3 | Hausdorff content and dimension (1.5)–(1.6); dim⁰, dim^γ; **Thm 1.4** (KPZ, X independent of h) L322; thick points T^α (1.7) and the cited (1.8) [GHM15 Thm 4.1]; **Thm 1.5** (quantum dim of X ∩ T^α) L355; **Cor 1.6** L367; **Cor 1.7** (dim^γ ℂ = dim^γ T^γ = d_γ) L375; **Thm 1.8** (worst-case bounds (1.11)–(1.12)) L405; **Remark 1.9** (Hölder bounds (1.13), [DFG+19 Thm 1.7]) L471; **Cor 1.10** (geodesics, rectifiable paths) L490; **Cor 1.11** (√(8/3) ball boundary) L523 | All are anchors except Remark 1.12 (excluded: it cites [Gwy19]). (1.8) is a **graph node proved in-project** (front T). Cor 1.11 and the numerical values for γ = √(8/3) depend on Q3. |
| 2.1 | **Lemma 2.1** (X^{α,ζ}) L582, **Lemma 2.2** L606, **Lemma 2.3** [GHM15 Lemma 3.15] L620 | Graph nodes. |
| 2.2 | **Lemma 2.4** (moment bound, from [DFG+19 Prop 3.9]) L663; proof of Thm 1.5 upper bound L679 | Graph nodes. |
| 2.3 | **Prop 2.5** (pathwise lower bound, every Borel X) L851; **Lemma 2.6** L865; **Lemma 2.7** (from [DFG+19 Prop 3.1]) L876; circle-average continuity (2.11) [GHM15 Lemma 3.13, HMP10 Prop 2.1]; proof of Thm 1.5 lower bound L928 | Prop 2.5 is an anchor (it is a stated result and stronger than what Thm 1.5 needs). The rest are graph nodes. |
| 3 | proof of Thm 1.4 upper bound L1009; **Lemma 3.1** (diameter moments) L1020; proof of Thm 1.4 lower bound L1067 | Graph nodes. |
| 4 | dyadic squares 𝒟_n; **Lemma 4.1** (from [DFG+19 Lemma 3.19]) L1116; proof of (1.11) L1148; random tiling ℛ_m (4.12); **Lemma 4.2** L1287; **Lemma 4.3** ("same proof as [DFG+19 Lemma 3.21]") L1294; proof of (1.12) L1326 | Graph nodes. ℛ_m is a project definition (it is not source-facing). |

Counts: 2 reused definitions, 1 new source-facing definition family (Hausdorff dimensions, thick
points), 9 theorem-level anchors (§5), about 15 graph-level lemmas. The paper is short. Most of the
work is in the cited inputs: [GHM15 Thm 4.1] (needs Frostman's lemma for Borel sets), [GHM15 §3.4]
continuity of circle averages, and the [DFG+19] estimates. The base formalization proves most of
the latter (§3).

## 3. Base library and toolchain

- **Base formalization:** `leobon12/lean-formalizations` (public) @ `d9e0f7d` (main, 2026-11-16).
  Its `LQGMetric` library formalizes Gwynne–Miller 1905.00383 (Thm 1.1 LFPP convergence, Thm 1.2
  existence/uniqueness), with supporting proofs of DFGPS, DDDF, DG, DZZ, LM, CONF, MQ. It also
  brings `QuantumZipper` (zero-boundary GFF, LQG area) and others, all in the same repository.
  No LICENSE file was found: see Q4.
- **Pins:** we adopt the base's pins: `leanprover/lean4:v4.34.0-rc2`, Mathlib `a4c8ef0a`. Elan
  will reinstall that toolchain (it was removed from this server on 2026-12-02). Mathlib oleans come
  from `lake exe cache get`. The LQGMetric closure we import is compiled once from source. That takes
  a few hours on 32 cores and roughly 10–15 GB (45 GB free now).
- **Not a module project.** The base is not written in the Lean module system, and a module cannot
  import a non-module file. Porting about 3,400 base modules is out of proportion, so this project
  uses plain `import` files. The frozen-anchor checker runs with `--allow-non-module`. (AUTO-1)
- **Reuse, confirmed by reading the code (M0 survey S-A gives the full map):**
  - Fields: `DistC` (distributions with the cylinder σ-algebra), `circleAvg h r z` = h_r(z),
    `IsWholePlaneGFF`, `IsNormalizedWPGFF` (h_1(0) = 0), `IsGFFPlusCont`, `affineComp`, `addFun`.
  - Metrics: `ContMetric` (continuous metrics on ℂ), `ContMetric.Space` (ℂ carrying D, a
    `MetricSpace`), `internal`, `len`, `IsLength`, `weylScale`.
  - **`IsStrongLQGMetric γ D`** = Def 1.2 for U = ℂ (Axioms I–IV, with IV for complex affine
    maps, as in [GM19a]). `xiGamma γ = γ / dGamma γ`, with d_γ = 2/χ and χ the DZZ exponent. This
    matches the paper's ξ = γ/d_γ. `Q γ = 2/γ + γ/2`. `Theorem12` (existence and uniqueness, proved
    as `theorem12_proved`) = our Thm 1.3.
  - DFGPS inputs (weak metrics, scaling constants c_r): `DFGPS.prop3_1` (Prop 3.1, unconditional
    given `LM.lmLem3_1a`, which is proved), `prop3_9_of` / `prop3_10_of` (Props 3.9, 3.10, given
    `DFGPSScaling`, which the main assembly discharges), `lem3_19U_of` (Lemma 3.19), L3_21Proof*
    (Lemma 3.21), GM's strong ⇒ weak step (`Papers/GM/S1/StrongWeak.lean`). The survey must pin
    the exact unconditional terms, and find (or plan) DFGPS Thm 1.7 (bi-Hölder).
  - Circle averages: `Field/CircleAvg*` (Gaussian law, covariance, independence, Kolmogorov
    continuity). **Watch item W1:** thick points (1.7) are defined from the *continuous
    modification* of (z, r) ↦ h_r(z) ([GHM15 Lemma 3.13]). The survey must decide whether the
    base's pointwise `circleAvg` is a.s. jointly continuous. If it is not, Def T^α uses a
    continuous modification with a uniqueness theorem.
- **Mathlib:** `dimH` (Hausdorff dimension via `μH`, with countable stability `dimH_iUnion` and
  Lipschitz/Hölder bounds `dimH_image_le_of_holderOnWith`). The paper defines dimension through
  covers by balls. That gives the same number as `dimH` (balls vs. arbitrary sets of the same
  diameter, a factor 2). We use Mathlib's `dimH` on `ContMetric.Space (D (h ω))` and on ℂ, plus a
  proved lemma that the paper's ball-content definition agrees (AUTO-2, two reviews).
- **To build here:** Frostman's lemma for **Borel** subsets of ℂ ([GHM15] cites [MP10, Thm 4.30],
  which is stated for closed sets). This needs Frostman for compact sets plus "a Borel set of
  dimension > s contains a compact set of dimension > s" (Davies / increasing-sets lemma for
  dyadic net content and capacitability). The M0 survey checks Mathlib and the other leobon12
  formalizations first. [GHM15 §4] perfect thick points: the mass distribution ν_n, first and
  second moments, weak limit. [GHM15 §3.4] continuity lemmas. Lemma 4.3 (adapting DFGPS 3.21).

## 4. Repository layout

```
LQGMetricKPZ/
  Frozen/          author-approved anchors and definitions, one public declaration per file
    Anchors/       theorem anchors (DRAFT_SORRY until sealed)
    Defs/          source-facing definitions (dim⁰, dim^γ, thick points T^α, …)
  Internal/        providers, one folder per front
  Infrastructure/  source-independent mathematics (Frostman, Hausdorff content, Borel–Cantelli
                   packaging, real-analysis optimisation lemmas, …)
tools/             adapted from ~/bipolar-universality (check.sh, check_frozen_anchors.py with
                   --allow-non-module, seal.py, leanprobe.py, freeze_from_probe.py, manifest_*.py,
                   proof_depgraph.py, graph_*.py, name_clash.py, closure/clos.py, check_results.py)
briefs/  review/{approvals,audits,plans,source-audit}/  graph/
frozen-anchor-manifest.json  DEPGRAPH.md  DEPGRAPH_COVERAGE.md  STATUS.md  ERRATA.md  PROVENANCE.md
RESULTS.md (at closure)  README.md
```

The base is a Lake git dependency (`require lean-formalizations from git … @ "d9e0f7d"`). We import
only the narrow modules we need, and the closure tool measures each new one. No root aggregator
module (it would import DRAFT anchors).

## 5. Statement-surface strategy

- **Setting (Q1).** Default: the whole-plane case U = ℂ. "The γ-LQG metric" = any `D` with
  `IsStrongLQGMetric γ D`, γ ∈ (0,2). "h a GFF plus a continuous function" = `IsGFFPlusCont h P`
  (whole-plane). X ⊂ ℂ. Nothing is lost for whole-plane fields: the paper's proofs reduce to this
  case first (L654–657), and the base formalizes the whole-plane axioms only.
- **Independent random sets (Q2).** Each of Thm 1.4, Thm 1.5 and Cor 1.6 gets two anchors:
  (a) a deterministic Borel X: ∀ᵐ ω, identity; (b) a random Borel X independent of h. Default for
  (b): the product space (Ω × Ω', P ⊗ P'), h = h(ω), X = X(ω'), each X(ω') Borel. The conclusion
  is "for P'-a.e. ω', P-a.s. the identity holds". That is exactly the paper's "condition on X"
  (L654), and it needs no measurability theory for random sets. Proving joint P⊗P'-a.s. would
  need the bad event to be measurable, which the paper does not address.
- **"Almost surely, for every Borel set X"** (Thm 1.8, Prop 2.5, Remark 1.9) is
  `∀ᵐ ω ∂P, ∀ X, MeasurableSet X → …`, with no measurability claims about dimensions.
- **Thick points:** T^α_h = {z : h_ε(z)/log ε⁻¹ → α as ε → 0⁺}, using the circle-average process
  fixed by W1. Thm 1.5 covers all α ∈ [−2, 2] (Q > 2, so ξ(Q − α) > 0).
- **Dimensions:** `dim0 X := dimH X` (ℂ, Euclidean) and `dimQ D X := dimH (D.pt '' X)` in
  `D.Space`, both ℝ≥0∞-valued as in Mathlib. Formulas are stated in ℝ via `toReal` where the source
  does so. A lemma shows they are finite (≤ 2, ≤ d_γ).
- **Corollaries 1.10 and 1.11 (Q3).** Cor 1.10's general formula is proved for every γ. "D_h-
  rectifiable path" = continuous `P : [a,b] → ℂ` with finite `len`. The γ = √(8/3) facts
  (d_{√8/3} = 4, so the bound is (4+√15)/6; and Cor 1.11 via [Bet15] Brownian-disk boundaries)
  rest on the Miller–Sheffield programme, which is far outside reach. Default: formalize their
  deterministic content as explicitly conditional statements under distinct names (hypothesis
  `dGamma √(8/3) = 4`, and for Cor 1.11 also "the component boundary has quantum dimension ≤ 2"),
  recorded as deviations in RESULTS.md.
- **Re-export anchor:** Thm 1.3 = the base's `Theorem12`, restricted to the whole-plane reading.
  It is sealed at once and audited.
- **Non-vacuity:** one sealed example: for each γ ∈ (0,2) there is a strong γ-LQG metric and a
  normalized whole-plane GFF (from the base's `main_result`).
- **Expected anchors (about 13 after the deterministic/random split):** thm_1_3, thm_1_4_det,
  thm_1_4_indep, thm_1_5_det, thm_1_5_indep, cor_1_6_det, cor_1_6_indep, cor_1_7, thm_1_8 (both
  bounds; split into (1.11)/(1.12) if the author prefers), remark_1_9, cor_1_10, cor_1_11 (per Q3),
  prop_2_5. Lemmas of §§2–4 are graph nodes, not anchors.

## 6. Proof fronts and main risks

| Front | Content | Sources | Risk |
|---|---|---|---|
| F | Foundations: dimension definitions, ball-content agreement, thick points (W1), reductions (translation by Axiom IV, Weyl scaling with h_1(0), compact X ⊂ [0,1]² via countable stability) | L360–368, L654–657, L1097–1101 | low–medium |
| G | GFF/circle averages: independence of h_r(z) and (h − h_r(z))\|_{B_r(z)}; h_1(z) − h_{2r}(z) Gaussian; Gaussian tails; (2.11) and Lemma 2.3 ([GHM15 Lemmas 3.13, 3.15], [HMP10 Prop 2.1]) | L620–626, L894–900; GHM L1099–1230 | medium (reuse `Field/CircleAvg*`) |
| T | **(1.8) = [GHM15 Thm 4.1]**: upper bound (first moment), lower bound (Frostman on Borel X, perfect thick points, ν_n moments, weak limit, 0–1 law [GHM Lemma 4.2]) | GHM L1231–1451; HMP | **high**: Borel Frostman. Design spike in M1, Fable candidate. |
| M | Metric inputs: Lemma 2.4 ⇐ DFGPS Prop 3.9; Lemma 2.7 ⇐ Prop 3.1; Lemma 4.1 ⇐ Lemma 3.19; Lemma 4.3 ⇐ Lemma 3.21 adapted to ℛ_m; DFGPS Thm 1.7 (bi-Hölder) for Remark 1.9 and Prop 2.5 | L663–676, L876–888, L1116–1146, L1294–1325; DFGPS | medium: depends on what the base proves unconditionally (M0 survey) |
| K | KPZ assemblies: Lemmas 2.1, 2.2, 2.6, Thm 1.5 upper bound (covers, Markov, Borel–Cantelli), Prop 2.5, Lemma 3.1 (Hölder in q → 1), Thm 1.4 | L582–1093 | medium |
| W | Worst-case bounds: Lemma 4.2, tiling ℛ_m, proofs of (1.11)/(1.12) (deterministic counting and real-analysis optimisation) | L1094–1400 | medium |
| C | Corollaries 1.6, 1.7, 1.10, 1.11, Remark 1.9; real-analysis identities (the optimal α = Q − √(Q² − 2x), inverting the KPZ quadratic, (4+√15)/6, (3+2√2)/3) | L367–530 | low |

Critical path: T (Borel Frostman) → (1.8) → Thm 1.5 lower bound → Thm 1.4 upper bound → Cor 1.6/1.7.
F, G and M start first. W depends only on M (Lemmas 4.1, 4.3) and F. Natural pairs for the
two-agent cap: (S-A survey ∥ S-B survey), (T-design ∥ F), (T ∥ M), (T ∥ W), (K ∥ C).

## 7. Milestones

Milestones roll over automatically (no "start M<k>?" questions).

- **M0 — setup.** Install the toolchain. Wire the Lake dependency. Fetch the Mathlib cache and build
  the base closure (background). Adapt the tools. Write `CLAUDE.md`, `briefs/_hard_rules.md` and
  `PROVENANCE.md`. Two read-only Sonnet surveys: **S-A** maps the base API for every object and
  cited input (exact names, the unconditional proof terms for DFGPS 3.1/3.9/3.19/3.21/Thm 1.7, GM
  strong ⇒ weak, circle-average continuity/version (W1), independence, Gaussian tails, `main_result`
  / GFF existence). **S-B** checks Mathlib at `a4c8ef0a` and the other leobon12 libraries for
  Frostman, Hausdorff content, capacitability/analytic sets, the mass distribution principle and
  dyadic nets. Output: `review/M0-survey-*.md`.
- **M1 — source audit and design (Sonnet).** Source audits S1 (§1 statements and Def 1.2 against
  the base), S2 (§2–3), S3 (§4), S4 ([GHM15] §3.4 and §4 and the DFGPS inputs, in the versions the
  paper cites). Each lists false or ambiguous statements, missing premises and errata candidates.
  (Already noted, TeX line numbers: tex:L1248 "By Lemma 4.1" in the proof of (1.12) should be
  Lemma 4.3; tex:L1267 "ℓ arbitrarily close to dim⁰ X" should be dim^γ X; tex:L1319 and tex:L1338
  cite the display of the proof of (1.11) where the (1.12) display is meant; tex:L965 writes
  log ε⁻¹ for log r⁻¹ in Var(h_1(z) − h_{2r}(z)); tex:L975–985 write B_{2r}(0) for B_{2r}(z);
  tex:L1235 says "quantum diameters" where Euclidean side lengths are meant.) Design spikes, each reviewed by a
  fresh agent: (a) Borel Frostman route with a probed interface; (b) W1 and the thick-point
  definition; (c) the random-set formulation (Q2).
- **M2 — statement surface.** Exact definitions and anchors (transient probes, then two fresh Sonnet
  reviews against the TeX). **One author packet** (`review/approvals/M1-M2.md`): the complete Lean
  declarations plus any errata needing a ruling. Freeze (DRAFT_SORRY anchors, the sealed re-export
  anchor), tag `surface-v1`, push.
- **M3 — dependency graph** (build-proof-dependency-graph skill). Slice extraction by Sonnet (§2,
  §3, §4, [GHM15] inputs, [DFG+19] inputs), one writer (me), slice reviews by fresh agents, a global
  adversarial review by an agent who was neither extractor nor slice reviewer. Linter gates as in the
  skill, then tag `depgraph-v1`, push.
- **M4–M8 — proofs** by fronts, from the dependency-ready frontier. Seal flow for each anchor:
  provider proof → `tools/seal.py` → `check.sh` → commit → fresh Sonnet audit (lean-statement-audit)
  **right after each seal** → STATUS `PROVED`. Push after each milestone commit.
- **M9 — closure.** All anchors sealed and audited. RESULTS.md (paper → Lean, with deviations),
  README, clean rebuild, full gate, whole-project axiom probe, tag `verified-full-build`, push.

## 8. Agents and budget

- At most **two subagents at once** (Fable counts toward the cap). Writers, extractors, reviewers and
  auditors are **Sonnet**. **Fable** only for a particularly hard packet, normally after a Sonnet
  attempt stalled, and never two at once. Likely candidate: the Borel Frostman / Davies step.
- Narrow single-theorem briefs. "Use the full budget; land pieces as you go; don't stop after one
  helper." Stalled workers are resumed with SendMessage before relaunching. Fresh agents are
  preferred over very long-context resumes. Routes in briefs are suggestions; workers may correct
  them.
- Before hard packets: a probed interface spec, with conditional helpers stating exact hypothesis
  types (`_of_X` pattern), closed by one-line providers once the input is sealed.

## 9. Gates and hard rules

As in the earlier campaigns (copied into `CLAUDE.md`): no sorry/admit/axiom/native_decide/heartbeat
overrides in tracked files; one public declaration per frozen file; draft quarantine; ≤1500 lines per
file; never add hypotheses to source-facing statements; conditional helpers under distinct names;
`Prop` packages need a non-vacuity lemma; audits check elaboration, not text; commits with explicit
paths (`git commit -- <paths>`); `tools/name_clash.py` before landing worker files (the base has
about 20k declarations in the `LQGMetric` namespace, so we use our own `LQGMetricKPZ` namespace).

## 10. Approval policy (from earlier campaigns)

- **AUTO** (logged `AUTO-n` in `ERRATA.md`, retroactive veto): literal transcriptions or convention
  choices with two fresh ACCEPT reviews; reuse of base definitions; the re-export anchor; mechanical
  companions (deterministic/random twins, split parts, characterizations); local errata with one
  unambiguous fix (such as the typos listed under M1); re-routes that keep the statement;
  infrastructure choices.
- **One packet per phase** for the rest: the statement surface (M1 + M2 together), then at most one
  packet per later milestone, only if something needs a ruling. While a packet is pending, work
  continues on the independent frontier.
- Never AUTO: externals, anything weaker than the literal source, scope changes.
- Push to the private repo after each milestone commit. Never make it public without asking.

## 11. Questions for the author (answered 2026-12-08: all defaults, R1–R4)

- **Q1 — Domain U.** Default: whole-plane only (U = ℂ, h a whole-plane GFF plus a continuous
  function). The base formalizes only the whole-plane metric. General U needs a domain-indexed
  metric family, Axiom IV for general conformal maps, and the GFF Markov property (zero-boundary
  GFF = whole-plane GFF minus a harmonic function), none of which the base has. Alternatives:
  (B) also open U ⊂ ℂ for restrictions of whole-plane fields, using D_h(·,·;U) (cheap, by
  locality); (C) fully general U, including the zero-boundary GFF (large extra front).
- **Q2 — Random independent X.** Default: deterministic X, plus the product-space form with iterated
  a.s. (§5). Alternative: deterministic X only.
- **Q3 — γ = √(8/3) facts.** Default: conditional versions under distinct names (hypothesis
  d_{√8/3} = 4; for Cor 1.11 also that each component boundary has quantum dimension ≤ 2), recorded
  as deviations. Alternative: exclude Cor 1.11 and the numerical value 1.312.
- **Q4 — Base reuse and licence.** `leobon12/lean-formalizations` is public but has no LICENSE file.
  Default: use it as an unmodified Lake git dependency (nothing copied, so no redistribution in our
  private repo), with attribution in README/PROVENANCE. Any small generic file copied later is
  logged in PROVENANCE. Alternative: ask Leonardo Bonanno for a licence first.

Decisions taken by default (veto any): adopt the base pins and non-module layout (AUTO-1);
Mathlib `dimH` with a proved ball-content agreement (AUTO-2); no externals: every cited input
([GHM15] Thm 4.1 and §3.4, [HMP10], [DFG+19], Frostman for Borel sets) is proved in-project or
reused from the base; the paper's minor typos are fixed as AUTO errata; Remark 1.12 is excluded;
the approval policy of §10.
