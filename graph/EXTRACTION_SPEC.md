# Dependency-graph extraction specification (frozen before extraction)

- Writer (the single merger and adjudicator): `orchestrator/opus-5.5/session-ffa92d9a`.
- Workflow: `~/.claude/skills/build-proof-dependency-graph/SKILL.md` and `references/agent-packets.md`.
- Node schema: `~/.claude/skills/build-proof-dependency-graph/assets/DEPGRAPH.template.md`.
- Coverage schema: `…/assets/DEPGRAPH_COVERAGE.template.md`.

STATUS: FROZEN 2026-12-09. This follows the M2 freeze (commit 095e129, tag `surface-v1`, manifest `frozen-anchor-manifest.json`).

## 1. Roots

The roots are the 18 theorem anchors of `graph/anchor-table.md` (kind `theorem`). The table also lists the definition
anchors `def:dimQ` and `def:thickPts`, which are `KIND: definition` nodes.

Every other node must feed at least one root. A source result that feeds no root is `EXCLUDED` in coverage with the reason
"feeds no current root".

Non-source roots:
- `aux:circleAvgVersion` is the existence of a circle-average version for a GFF plus a continuous function (AUTO-3). Model
  it from the GFF case `ext:base-circleavg-version` and a step for adding the continuous part.
- `aux:nonvacuity` depends on `thm:1.3` (existence), `ext:base-gff-existence` and `aux:circleAvgVersion`.

## 2. Corpus

**Primary.** `source/paper.txt` (sha256 `9556b4f5e01cffcc6ad52a012888585985cfc1a0afdee08cf50d7fae928002c3`), lines L200–L1457.
- §1.1 (L52–L199) is overview, and the references start at L1458.
- It is the `pdftotext -layout` transcript of `source/kpz.pdf`, and it garbles formulas. **Read formulas in the TeX**
  `source/arxiv-src/metric-kpz-final.tex` (sha256 `7003b6cc…`); the TeX line numbers are cited as `tex:Lx` in the audits.
- Locators use the form `source/paper.txt#<stable-anchor>@Lx-Ly`.
- PDF equation numbers are used: (1.8) content, (1.9) KPZ, (1.10) thick points, (1.11) GHM thick-point dimension, (1.12) Thm 1.5,
  (1.13) Cor 1.6, (1.14)/(1.15) Thm 1.8, (1.16) Remark 1.9, (1.17) Cor 1.10. They differ from the TeX labels.

**Secondary.** These are line-addressable TeX files: cite them as `source/secondary/<id>/tex/<file>.tex#<anchor>@Lx-Ly`.
- [GHM15] `source/secondary/1512.01223/tex/brownian_motion_kpz.tex`.
  - §3.4: Lemmas 3.13–3.15, circle-average continuity.
  - §4: Thm 4.1, the Euclidean dimension of X ∩ T^α. **Only its lower bound for α ∈ [−2,2] is in scope** (AUTO-17).
  - These results are not in the base. They are modeled as nodes with IDs `ghm15:<item>` / `ghm15:<item>#<slug>`, owned by
    slice E.
- [HMP10] `source/secondary/0902.3842/tex/aop498.tex`. This covers Prop 2.1 (circle-average modulus) and the perfect-point
  lemmas that GHM §4 uses. IDs are `hmp10:<item>`.
- [DFG+19] `source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex`.
  - Results formalized in the base `LQGMetric` library are `KIND: external` leaves `ext:dfg19-<item>`, e.g. `ext:dfg19-prop3.1`,
    `ext:dfg19-prop3.9`, `ext:dfg19-prop3.18`, `ext:dfg19-lem3.19`, `ext:dfg19-lem3.21`, `ext:dfg19-thm1.5` (c_r = r^{ξQ}).
  - The positive (Hölder) halves of **DFG+19 Thm 1.7** are not in the base. They are the node `dfg19:thm1.7.holder`, owned by
    slice E, depending on `ext:dfg19-prop3.18` (route of `review/source-audit/S2.md` §5.5).
- Source audits are not sources, but they are binding for SOURCE_GAP notes and repairs: `review/source-audit/S1.md` (§1 and the
  setting), `S2.md` (§2–4 and DFG inputs), `S3.md` (GHM15 and HMP10; its N1–N22 graph proposal is a starting point for slice E).

## 3. Conventions and rulings to track (`ERRATA.md`)

**Rulings.**
- R1: whole plane U = ℂ.
- R2: deterministic X plus the product-space random X.
- R3: conditional √(8/3) statements.
- R4: base dependency unmodified.
- R5: the surface approved.
- R6: Thm 1.3 is a re-export.
- R7: Cor 1.11 uses the closed ball.

**AUTO-1…AUTO-19.** Read them all. In particular:
- AUTO-2: `dimH` = the paper's ball-content dimension. This is the node `aux:ballcontent`, owned by slice A, an
  `ext:standard-*`-free in-project lemma: model it as a `step` with no deps beyond `ext:standard-hausdorff-measure`.
- AUTO-3: thick points via continuous versions. The modification-uniqueness lemma "two versions agree a.s. everywhere" is a
  step node.
- AUTO-4/AUTO-6.
- AUTO-8…AUTO-13: the S2 repairs.
- AUTO-16…AUTO-18: the S3 repairs.

**Adopted re-routes** are additional `KIND: route` nodes beside the source's own route, never replacements:
- AUTO-12: Lemma 4.3 proved directly (`lem:4.3#route-direct`) beside the paper's "same proof as [DFG+19, Lemma 3.21]"
  (`lem:4.3#route-paper`).
- AUTO-16: GHM Lemma 3.15 pair-free route (`ghm15:lem3.15#route-pairfree`) beside the literal union-bound route
  (`ghm15:lem3.15#route-paper`). The literal route carries `SOURCE_GAP: S3-F1` (false for r > 1/3).

**Shared reduction.** "WLOG X bounded and deterministic, and h a whole-plane GFF normalized so that h_1(0) = 0" appears in
§2.2 (L654–L657), §2.3, §3 and §4. Its canonical node is `red:normalize`, a `step` owned by slice B with
`NOTE: SOURCE_GAP: S1-G1` (Weyl scaling for the random continuous part; countable stability for bounded X; R2
conditioning).

**Source findings** from `review/source-audit/S1–S3.md`. Where the source asserts a bridge without proof, model it as a
`step`/`application` node with `NOTE: SOURCE_GAP: <S-ID> …`.

**Lean files.** The only Lean files you may read are the frozen anchor files listed in `graph/anchor-table.md`, and only
their statements.

## 4. Standing assumptions

`STANDING_ASSUMPTIONS: asm:setting`.

`asm:setting` is: γ ∈ (0,2); D is a γ-LQG metric (base `IsStrongLQGMetric`, R6); h is a whole-plane GFF plus a continuous
function (R1); Q, ξ, d_γ as in (1.3) (paper.txt L234–L246).
- It has `KIND: assumption` and `LEAN_STATUS: ASSUMED`.
- Every root and every source result consuming it lists it in DEPS. Exception: the γ-only parameter facts may use their own
  hypotheses.

## 5. External-input policy

Cited results and named standard theorems that a proof explicitly invokes are `KIND: external` leaves with
`LEAN_STATUS: EXTERNAL`.

Canonical IDs:
- `ext:dfg19-<item>` (in the base library).
- `ext:gm19c-thm1.2`: existence and uniqueness, for `thm:1.3`.
- `ext:dzz18-dgamma` / `ext:dg18-dgamma`: d_γ is well-defined and d_γ > 2 (paper.txt L240–L245).
- `ext:base-gff-existence`.
- `ext:base-circleavg-version`.
- `ext:standard-<name>`: Borel–Cantelli, Frostman's lemma for Borel sets, the mass distribution principle, Hölder maps and
  dimension, Hausdorff-measure basics, Gaussian tail, Markov/Chebyshev only if substantive, Kolmogorov–Čentsov,
  Paley–Zygmund, Prokhorov/Portmanteau, the 0–1 law.

Report every external ID you introduce; the orchestrator deduplicates. Routine algebra, union bounds and elementary calculus
below the step threshold are not nodes. Bet15 (Brownian disks) is NOT a node: R3 makes its consequence a hypothesis of
`cor:1.11`.

## 6. Step threshold

Create a `step` / `application` node when omitting it would hide a plausible independent Lean lemma or an independently
failing obligation. This includes:
- every numbered lemma's key estimate;
- a covering or counting construction (the sets X^{α,ζ}, dyadic covers 𝒮, the random tiling ℛ_m);
- a Borel–Cantelli or union-bound closure over scales;
- a parameter choice (ζ, ℓ, q → 1);
- an application of a cited result whose premises must be discharged (every "by [DFG+19, …]" with c_r = r^{ξQ} and U, K, 𝕣
  choices);
- a moment / Hölder-inequality step;
- a limit ζ → 0 or ℓ → threshold;
- the passage from a covering bound to a dimension bound;
- the energy / Frostman method;
- a carrier change (Euclidean ↔ D_h metric; dimH ↔ content);
- a reused intermediate claim;
- a monotonicity claim used in a reduction (S2-P5).

Alternatives are separate `KIND: route` nodes.

## 7. Exclusions

These are pre-marked in `graph/INVENTORY.md`. Extractors may propose more, with reasons.
- §1.1 overview (outside the corpus range).
- Exposition passages L329–L335, L387–L404, L448–L470, L485–L489, L503–L512.
- Remark 1.12 and the QLE discussion (L529–L544).
- §1.4 outline and notation (L545–L569). Its notation is tracked here.
- Figures, citations used only for attribution, and results feeding no root.
- The upper bound of GHM Thm 4.1 (AUTO-17).
- The sharpness halves of DFG Thm 1.7.

## 8. Frozen anchors (copy these fields exactly; never infer or edit)

See `graph/anchor-table.md`: 18 theorem roots and 2 definition anchors, each with an owning slice. Other source
definitions (X^{α,ζ}, 𝒟_n, ℛ_m, perfect points, the Hausdorff content (1.8)) are ordinary `definition` nodes with `-` in
every `FROZEN_*` field.

## 9. Slices

Node ownership is exclusive; read-only context may overlap.

| Slice | Lines | Owns |
|---|---|---|
| A | L200–L569 | `asm:setting`; `def:dimQ`, `def:thickPts`; the statements of all roots whose anchor-table slice is A (the proofs of Thm 1.4/1.5/1.8 are assembly nodes owned where the proof text is); `aux:ballcontent`; `aux:circleAvgVersion`, `aux:nonvacuity`; the derivations of Cor 1.6 (from Thms 1.4, 1.5), Cor 1.7 (Cor 1.6 with X = ℂ, plus the thick-point dimension (1.11) with X = ℂ), Remark 1.9 (from `dfg19:thm1.7.holder`), Cor 1.10 (rectifiable ⇒ quantum dim ≤ 1; (1.15); the geodesic companion; the √(8/3) arithmetic), Cor 1.11 (from (1.15) with dim^γ ≤ 2 under R3/R7, plus a monotonicity step); the R2 `*_indep` companions (a step "det for every ω′"); `thm:1.3` from `ext:gm19c-thm1.2`. |
| B | L570–L1003 | §2: Lemmas 2.1–2.4, Prop 2.5 (root) with its proof, Lemmas 2.6, 2.7, (2.1)–(2.30), `red:normalize`, `thm:1.5#proof-upper` (L679–L846), `thm:1.5#proof-lower` (L928–L1003), and the assembly `thm:1.5#proof`. |
| C | L1004–L1457 | §3: `thm:1.4#proof-upper` (L1009–L1019), Lemma 3.1 and its proof, `thm:1.4#proof-lower` (L1067–L1093), assembly `thm:1.4#proof`; §4: 𝒟_n, Lemma 4.1, `thm:1.8.quantum#proof` (L1148–L1260), ℛ_m (4.12), Lemmas 4.2, 4.3 (both routes, AUTO-12), `thm:1.8.euclid#proof` (L1326–L1457). |
| E | secondary | `ghm15:thm4.1.lower` (the PDF (1.11) lower bound for α ∈ [−2,2], whole plane, AUTO-17) with its proof steps; `ghm15:lem3.13`, `ghm15:lem3.14`, `ghm15:lem3.15` (both routes, AUTO-16); `hmp10:prop2.1` and the HMP perfect-point lemmas used; `dfg19:thm1.7.holder` (S2 §5.5); the GHM/HMP-level externals. |

**Assembly IDs.**
- `thm:1.5#proof` (B; depends on `thm:1.5#proof-upper`, `thm:1.5#proof-lower`).
- `thm:1.4#proof` (C).
- `thm:1.8.quantum#proof`, `thm:1.8.euclid#proof` (C).
- The root's owner records DEPS on the assembly ID. The slice owning the proof text owns the assembly node and the step
  nodes inside it.

**Canonical cross-slice IDs.**
- Numbered results: `thm:N.M`, `lem:N.M`, `prop:N.M`, `cor:N.M`, `rem:N.M`; for split roots, the anchor-table IDs.
- Displays: `eq:N.M` (PDF numbering).
- Secondary items: `ghm15:<item>`, `hmp10:<item>`, `dfg19:thm1.7.holder`.
- Unlabeled steps: `<parent>#<slug>`.
- The thick-point dimension (1.11) is `ghm15:thm4.1.lower` (owner E). It is consumed by B (`thm:1.5#proof-lower`, via
  `prop:2.5`) and A (Cor 1.7).
- Lemma 2.3 = GHM Lemma 3.15 (B owns `lem:2.3`, which depends on `ghm15:lem3.15`).
- The circle-average continuity (2.11) = `ghm15:lem3.13` + `hmp10:prop2.1` (owner E).

## 10. Field rules (from the template)

Every node block uses exactly the schema fields, in template order.

Initial Lean fields:
- `LEAN_STATUS: NOT_STARTED` (`EXTERNAL` for external nodes, `ASSUMED` for `asm:setting`).
- `LEAN_REF: -`, `LEAN_NOTE: -`.
- `TOPOLOGY_STATUS: PROPOSED`, `REVIEWER: -`.

Edges:
- One `EDGE:` line per DEPS/ROUTES entry, citing where the **consumer's** proof uses it.
- The EDGE text must not contain `|` except as the field separator (write `abs()` / `norm()`).
- `DEPS` direction is `NODE -> prerequisite`.

External nodes are owned by the first slice (alphabetically) that cites them. Others refer to the canonical ID and do not
redefine it; the orchestrator deduplicates.
