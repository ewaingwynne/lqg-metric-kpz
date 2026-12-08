# M2 statement-surface review A (fresh, refute-first, pre-freeze)

Reviewer A. Target: `review/plans/M2-surface-draft.lean.txt` (cited as D:Lx), 2 defs + 17 theorems, all bodies `by sorry`.
Source: `source/arxiv-src/metric-kpz-final.tex` (cited tex:Lx), rulings R1-R3, AUTO-3..6.
Transient check: the draft compiled with `lake env lean` (only `sorry` warnings); `dimQ : ContMetric → Set ℂ → ℝ≥0∞`.
Probe file deleted. Numerics (python): Q(√(8/3)) = 5/√6, ξ = 1/√6 under hd;
ξ(Q−ξ+√(ξ²−2Qξ+4)) = 1.3121639 = (4+√15)/6; ξs(Q−ξs+√(4−2Qξs+ξ²s²)) at s=2 = 1.9428090 = (3+2√2)/3; 2/(ξQ) = 2.4 > 2.
All three agree to 1e-15.

## Source reconstruction and shared facts used

* Q = 2/γ + γ/2 > 2 for γ ∈ (0,2) (Q−2 = (2−γ)²/(2γ) > 0). So ξ(Q−α) > 0 for α ∈ [−2,2] once ξ > 0
  (ξ = γ/d_γ, d_γ > 2; `chiDZZ` is the genuine exponent because the base proves `dzzChiIdent_holds`, so no junk branch for γ ∈ (0,2)).
* dim⁰ X ≤ 2 for X ⊂ ℂ, so every `(dimH X).toReal` is the true value; Q² − 2 dim⁰ ≥ Q² − 4 ≥ 0 and 4 − 2 dim⁰ ≥ 0.
* `Real.sqrt` arguments: all nonnegative on the stated ranges. For (1.15) with x = ξ·dimQ < 2/Q we have
  x < 2/Q ≤ Q − √(Q²−4), so x² − 2Qx + 4 > 0. For (1.17), ξ < γ/2 < 4γ/(4+γ²) ≤ Q − √(Q²−4) (uses d_γ > 2, a true fact,
  not a premise of any anchor). No junk `sqrt` or `ofReal` of a negative number occurs on any branch.
* ENNReal division (Remark 1.9, Prop 2.5): all denominators `ofReal (ξ(Q∓2))`, `ofReal (ξ(Q−α))` are positive and finite, so it is real division.

## Binder bins (applies uniformly; one row per distinct binder shape)

| Binder | Bin | Citation |
|---|---|---|
| `γ`, `hγ0 : 0<γ`, `hγ2 : γ<2` | SOURCE (standing: γ ∈ (0,2)) | tex:L346, L282 |
| `D`, `hD : IsStrongLQGMetric γ D` | STANDING (Def 1.2, U = ℂ; weaker than literal, see D1) | R1, Def 1.2 tex:L300-L318 |
| `Ω`, `[MeasurableSpace Ω]`, `P`, `[IsProbabilityMeasure P]` | TYPING | "almost surely" |
| `h`, `hh : IsGFFPlusCont h P` | STANDING (GFF plus continuous function) | tex:L302, R1 |
| `X`, `hX : MeasurableSet X` (det) / `Ω'`, `P'`, `X : Ω' → Set ℂ`, `∀ ω', MeasurableSet (X ω')` (indep) | SOURCE / RULED | tex:L369, R2 |
| `H`, `hH : IsCircleAvgVersion h P H` | RULED | AUTO-3, tex:L383 |
| `α`, `hα : α ∈ Icc (-2) 2` | SOURCE | tex:L393 |
| `hd : dGamma √(8/3) = 4` | RULED (R3), a true external fact | tex:L512 |
| `z`, `s`, `hs : 0 < s` | SOURCE | tex:L524 |
| Cor 1.11 `dimQ(frontier C) ≤ 2 →` | RULED (R3) | tex:L520-L523 |

No EXCESS binder in any theorem. `IsStrongLQGMetric`, `IsGFFPlusCont`, `IsCircleAvgVersion` were expanded
(base `Statement/LQGMetric.lean`, `Statement/GFF.lean`, `L2_3Tail.lean:41`); each field is an axiom of the source definition or a property
of "version of the circle-average process". Counts per anchor: SOURCE/STANDING/TYPING/RULED as listed, EXCESS = 0.

## Per-declaration verdicts

### `dimQ` (D:L15) — ACCEPT
BODY_MATCH OK: `dimH (D.pt '' X)` is the Hausdorff dimension of the metric space `(X, D)` (tex:L360-L366); a subset's Hausdorff dimension is intrinsic
to the induced metric, so computing in `(ℂ,D)` is the same. PUBLIC_CARRIER OK (every `Set ℂ`; `D.Space` carries a genuine `MetricSpace` instance, not a synonym of `ℂ`'s).
WELL_DEFINEDNESS / CHARACTERIZATION / CHOICE_INDEPENDENCE N/A (literal). DEFINITION_VERDICT PASS.
Note (not a defect): the paper defines dim via the content `C^Δ` by covers with `D`-balls; Mathlib's `dimH` is via diameter covers.
They agree (ball ⊂ diameter-2r set; any set of diameter d lies in a ball of radius d about one of its points; both give a zero/non-zero Hausdorff
content/measure dichotomy). The bridge lemma of AUTO-2 must be proved and audited before the dimension anchors are sealed; it is not a freeze blocker.

### `thickPts` (D:L19-L20) — ACCEPT-WITH-NOTE
BODY_MATCH OK against (1.7)/(1.10): limit as ε → 0⁺ along `𝓝[>] 0` of `H ε z / log ε⁻¹`, equals α. PUBLIC_CARRIER OK: a literal predicate on an arbitrary process
`H`; it has no meaning beyond "the α-thick set of this process", so there is no invented semantics. The link to the field is carried only by `hH` in every anchor
(AUTO-3). Note: for a non-version `H` it is not the source object; a reader must not use it without `hH`. Justification that the version is harmless: two `IsCircleAvgVersion`
processes are continuous on `(0,∞)×ℂ` and a.s. agree at each rational (ε,z), hence agree a.s. everywhere; the lemma is already planned as a graph node. DEFINITION_VERDICT PASS.

### D1 `thm_1_3` (D:L24-L29) — ACCEPT-WITH-NOTE (BLOCKING on author item S1-Q1)
Matches base `theorem12Shape γ` minus the LFPP-convergence clause (not in the paper's Thm 1.3, tex:L346-L349), quantifier order `∃ C, 0<C ∧ ∀ Ω P h, a.s. ∀ u v` correct
(C deterministic, chosen before the probability space). The existence half is weaker than the literal Def 1.2 for U = ℂ: base Axiom IV has only z ↦ rz + c with r > 0 (no
rotations; tex:L335-L338 requires complex-affine maps), and locality is "measurable function of h|_V", not `D_h(·,·;V) = D_{h|V}` (tex:L327). The uniqueness half
is correspondingly stronger than the literal one (fewer axioms). This is an honest, flagged deviation (pending item 1), but under the skill's rule that only
the author may accept a statement weaker than the source it must not be auto-approved. It is correct to record as a deviation in RESULTS.md and the packet.
Because the KPZ anchors take the weak predicate as hypothesis, they are stronger, which is fine provided their proofs use only the base axioms (S1/S2 audits believe so; I did not recheck).

### D2 `thm_1_4_det` (D:L32-L38) — ACCEPT
Quantifiers: `∀ᵐ ω` outside, X deterministic: matches tex:L369-L378. `dimQ ≠ ⊤` is a conclusion (true: ≤ dimH/(ξ(Q−2)) < ∞), which justifies `toReal`; both `toReal` uses are on finite values
(dimH X ≤ 2). Equation `ξQ s − ξ²/2 s²` correct. Empty set and dimension 0 consistent (0 = 0).

### D3 `thm_1_4_indep` (D:L42-L49) — ACCEPT-WITH-NOTE
Matches R2 literally (`∀ᵐ ω' ∂P', ∀ᵐ ω ∂P`). Note: this is logically a one-line consequence of `thm_1_4_det` applied for every ω' (it holds for every ω', so P' and
any joint measurability are irrelevant); it is strictly stronger than the product-measure a.s. statement and does not formalize "independence" beyond the product structure.
This is exactly the content R2 asked for (L654 "condition on X"); recommend that RESULTS.md says so, so no reader takes it as a measurability-sensitive theorem about random sets.
Not a defect (it cannot be a hidden hypothesis: `hX` is only pointwise measurability).

### D4 `thm_1_5_det` (D:L52-L59) — ACCEPT
α is fixed outside `∀ᵐ ω` ("for each α ∈ [−2,2] a.s.", tex:L393-L400) ✓. `max(dim⁰X − α²/2, 0)` matches; denominator ξ(Q−α) > 0 on [−2,2] ✓; `dimQ ≠ ⊤` conjunct justified (≤ d_γ).
The version `H` is universally quantified; by the a.s.-uniqueness of versions every H gives the same set a.s., so the anchor is equivalent to the source statement for the field's actual circle averages.
Empty intersection gives 0 = 0 branch consistent. The thick-point limit uses `𝓝[>] 0` (ε → 0⁺) ✓.

### D5 `thm_1_5_indep` (D:L63-L71) — ACCEPT-WITH-NOTE (same note as D3; α outside both a.s. quantifiers ✓).

### D6 `cor_1_6_det` (D:L74-L80) — ACCEPT
α* = Q − √(Q² − 2 dim⁰X) with radicand ≥ (2/γ−γ/2)² ≥ 0 and α* ∈ [0,γ] ⊂ [−2,2], so the Thm 1.5 range is respected (it is not a hypothesis here, correctly: it is a consequence). Equality in ℝ≥0∞ (no `toReal`) ✓,
which is stronger than source. Note dimQ X ≠ ⊤ follows. matches tex:L404-L410.

### D7 `cor_1_6_indep` (D:L84-L91) — ACCEPT-WITH-NOTE (note of D3; α* depends on ω', fine since ω' is fixed first).

### D8 `cor_1_7` (D:L94-L99) — ACCEPT
`dimQ univ = ofReal (dGamma γ)` and same for `thickPts γ` ✓ (tex:L416-L418, d_γ > 0 so `ofReal` is exact). γ ∈ [−2,2] automatically.

### D9 `thm_1_8_quantum` (D:L102-L110) — ACCEPT
`∀ᵐ ω, ∀ X Borel` ✓ (tex:L427-L436). Threshold in ℝ≥0∞ (AUTO-5): `dimH X < ofReal(2 − γ²/2)` (2−γ²/2 > 0) so `toReal` is applied only to finite values; denominators ξ(Q−√(4−2dim⁰)) > 0 as Q > 2 ≥ √·; radicand ≥ 0 ✓. Second branch `≥ ⇒ ≤ d_γ` ✓.
Both implications are conjoined under one `∀ X` as in the source.

### D10 `thm_1_8_euclid` (D:L113-L122) — ACCEPT
Radicand 4 − 2Qξs + ξ²s² > 0 on s < 2/(ξQ) (shown above). First conclusion `ofReal` argument ≥ 0. `ofReal (2/(ξQ)) ≤ dimQ ⇒ dimH ≤ 2` is correctly the trivial branch. Matches tex:L437-L446. The (1.14)/(1.15) split is a conjunct split with no shared witness (AUTO-able).

### D11 `remark_1_9` (D:L125-L130) — ACCEPT
Bounds `dim⁰/(ξ(Q+2)) ≤ dimQ ≤ dim⁰/(ξ(Q−2))` ✓ (tex:L487-L495); ENNReal division by positive finite reals is real division; Q−2 > 0 so no ∞ denominator. Direction check against the exponents: identity ℂ→(ℂ,D) Hölder exponent < ξ(Q−2) gives dimQ ≤ dim⁰/(ξ(Q−2)); inverse exponent ξ⁻¹(Q+2)⁻¹ gives dim⁰ ≤ ξ(Q+2) dimQ ✓.

### D12 `cor_1_10_rectifiable` (D:L133-L139) — ACCEPT
Path notion: `ContinuousOn (pt ∘ η) (Icc a b)` (D-continuity ⇔ Euclidean continuity since `ContMetric` induces the Euclidean topology) plus `len ≠ ⊤`, `a ≤ b` (allows constants and a=b). The radicand ξ²−2Qξ+4 ≥ 0 (shown above), bound = ξ(Q−ξ+√(ξ²−2Qξ+4)) = (1.17) with s = 1 ✓. The source's proof (D_h-dim of a rectifiable curve ≤ 1 then monotonicity of (1.15) in s ≤ 1 < 2/(ξQ)) is a proof step, not a premise ✓ (ξQ < 2 is true since d_γ > γQ... standard, shown in S1).
Scope: `∀ (a b η)` inside `∀ᵐ ω`: "a.s. every path" ✓. `curveLength = eVariationOn`, proved equal to the partition sup in the base.

### D13 `cor_1_10_geodesic` (D:L142-L148) — ACCEPT
Geodesic ≡ continuous path with `len = D(η a, η b)`; this is the standard notion (tex:L500, "D_h-geodesic"), independent of parametrization (stronger than constant-speed). It is a mechanical consequence of D12 (len finite) — companion per AUTO-6 ✓.

### D14 `cor_1_10_sqrt83_of_dGamma` (D:L152-L158) — ACCEPT-WITH-NOTE
R3 conditional. `hd : dGamma √(8/3) = 4` gives ξ = √(8/3)/4 = 1/√6; value (4+√15)/6 verified numerically and exactly (ξ(Q−ξ) = 2/3, ξ√(5/2) = √15/6). Note: `hd` is a true external theorem (d_{√(8/3)} = 4) that cannot be proved in the project; the anchor is meaningful only if it is true in the base's formalization of `dGamma`. It is not covered by the non-vacuity lemma (see G1).

### D15 `cor_1_11_of_dGamma` (D:L162-L169) — ACCEPT-WITH-NOTE
Reading: ball complement = `{u | s < D_h(z,u)}` (complement of the closed ball), component by `connectedComponentIn`, boundary = `frontier`; bound (3+2√2)/3 verified (= (1.15) at s = 2 with ξ = 1/√6, 2 < 2/(ξQ) = 2.4). Notes:
(i) "metric ball of radius s" in tex:L524 is read as the closed ball; with an open ball the complement `{D ≥ s}` has components that are not the usual "complementary components" ; in a length space the closure of the open ball is the closed ball, so the intended components are those of ℂ \ closed ball, which is what is written. State this reading in RESULTS.md.
(ii) The R3 hypothesis "quantum dimension ≤ 2" is placed as a per-component implication under `∀ w`; this is logically stronger than "assume a.s. every such frontier has dimQ ≤ 2" and is correct, but the unbounded component is included too; it is covered by the same implication, no issue.
(iii) The statement is a rewrite of `thm_1_8_euclid` at the set `frontier C` (a Borel set); it contains no ball-specific content beyond naming the set. That is faithful to the paper's own argument.

### D16 `prop_2_5` (D:L172-L178) — ACCEPT
α fixed, then `∀ᵐ ω, ∀ X Borel` ✓ (tex:L796-L803, "setting of Thm 1.5": α ∈ [−2,2]). Lower bound `dim⁰(X∩T)/(ξ(Q−α)) ≤ dimQ(X∩T)` in ℝ≥0∞ division by a positive real ✓; no `toReal`, so no finiteness fudge. No independence premise ✓ (source: "does not require X independent").

### D17 `hypotheses_satisfiable` (D:L182-L186) — ACCEPT-WITH-NOTE (see G1)
Right claim for the shared hypothesis package (strong D, Ω : Type, probability measure, `IsGFFPlusCont`, `IsCircleAvgVersion`) for each γ ∈ (0,2), with the same D, h, H as in the anchors, in universe `Type` like the anchors.

## Global issues

* G1 (non-vacuity gaps; not blocking). The satisfiability lemma does not cover (a) `dGamma √(8/3) = 4` of the two R3 anchors (true by DZZ + Miller–Sheffield, not provable here; if the base's `dGamma` ever mismatched
  4 those anchors would be vacuous: record it as an external, unverified premise in RESULTS.md); (b) the Cor 1.11 per-component hypothesis (an implication, so cannot make the statement vacuous);
  (c) the stronger and more useful form "for every `h` with `IsGFFPlusCont h P` there is an `H`", which PLAN §5 lists as the AUTO-3 existence lemma. Recommended: make (c) a graph node with a proof (the base lemma `exists_isCircleAvgVersion` handles the GFF; adding `circleAvg` of the continuous part must be shown), so the thick-point anchors are not conditional on a merely existential witness.
* G2 (thm_1_3 deviation). Pending item S1-Q1 must be decided by the author, not AUTO, because the existence half is weaker than the literal source.
* G3 (indep anchors are formally redundant). `*_indep` follow from `*_det` and impose no real measurability or independence content. The author already ruled this (R2) and the PLAN records "no measurability theory". The reviewer's only request is to say so in RESULTS.md.
* G4 (ball-content bridge, AUTO-2). `dimQ`/Euclidean `dimH` use Mathlib `dimH`; the bridge to the content definition in tex:L355-L360 is outstanding and must be reviewed before sealing; it does not change the frozen text.
* G5 (naming/numbering): result numbers follow the PDF (Cor 1.7 = TeX `cor-lqg-dim`, Prop 2.5 = TeX `prop-thick-lower`); docstring line citations match the TeX; no edit required.
* G6 (junk values). `xiGamma`/`dGamma`/`circleAvg` carry junk fallbacks in the base (`chiDZZ` junk 1/2, `circleAvg` junk 0). For γ ∈ (0,2) the former is a genuine value (base `dzzChiIdent_holds`); the latter is only used through `hH`, which ties H to `circleAvg` a.s. and `circleAvg`
  of a GFF plus continuous function converges a.s. So no anchor uses a fallback on a source-relevant branch. Worth stating in the audit packet.
* G7 No anchor adds a source-external premise; the only conditional ones are R3 (`hd`, per-component hypothesis) and AUTO-3 (`hH`). Frozen files will be one declaration per file; the two definitions and 17 theorems are fine as separate files.

No REJECT. Each ACCEPT-WITH-NOTE needs only a note in RESULTS.md or the packet, except D1 (`thm_1_3`) which needs the author decision on S1-Q1 before freeze.

DECLARATION_FIDELITY: PASS (pending author S1-Q1 for `thm_1_3`)
DRAFT_ALLOWLIST: PASS (all `by sorry`, no other hole; none imported by production code)
PROOF_STATUS: FROZEN_UNPROVED

VERDICT: 11 ACCEPT, 8 NOTE, 0 REJECT
