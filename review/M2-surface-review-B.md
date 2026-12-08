# M2 statement-surface review B (fresh, refute-first, pre-freeze)

Reviewer B. Inputs: `review/plans/M2-surface-draft.lean.txt` (18 theorems + `dimQ`, `thickPts`), tex
L285-344, 346, 360-368, 369-378, 384-387, 393-400, 404-410, 416-418, 427-447, 487-495, 500-513, 515-527,
796-803; ERRATA R1-R4, AUTO-3..6, AUTO-14; `review/approvals/M1-M2-pending.md`; base `Statement/{GFF,Metric,
LQGMetric,Dimension,Thm12}.lean`, `DFGPS/L2_3Tail.lean`. Review A was not read. The draft was recompiled
(`lake env lean` on a probe copy plus `#print dimQ`; probe deleted): it elaborates, 18 `sorry` warnings only.
`#print dimQ` shows the instance is `MetricSpace.toEMetricSpace D.Space (instMetricSpaceSpace D)`, i.e. the
D-metric, not the Euclidean one (no instance diamond).

## Binder classification (common to all anchors; expanded recursively)

`IsStrongLQGMetric γ D` expands to measurable, length, locality, weyl, coord (GM Axioms I-IV; base
statement layer, STANDING). `IsGFFPlusCont h P` expands to `Measurable h` and a coupled measurable
continuous `f` with `h - f` a whole-plane GFF (GM l.211; STANDING). `DFGPS.IsCircleAvgVersion h P H`
expands to joint continuity on `(0,∞)×ℂ` for every ω and `H r z = circleAvg (h ω) r z` a.s. for each
`r>0, z` (AUTO-3; RULED, not an extra premise because it only names the object the source writes `h_ε(z)`).

| Binder | Bin | Citation |
|---|---|---|
| `γ`, `hγ0`, `hγ2` | SOURCE | tex:L346 "γ in (0,2)" |
| `D`, `hD : IsStrongLQGMetric γ D` (5 fields) | STANDING | tex:L309 Def 1.2, R1 (whole plane) |
| `Ω`, `MeasurableSpace`, `P`, `IsProbabilityMeasure` | TYPING | probability space |
| `h`, `hh : IsGFFPlusCont h P` (3 fields) | STANDING | tex:L309, R1 |
| `H`, `hH : IsCircleAvgVersion` (2 fields) | RULED | AUTO-3 (tex:L380-387) |
| `X`, `hX : MeasurableSet X` | SOURCE | tex:L369 "Borel set" (R2 det form) |
| `Ω'`, `P'`, `X : Ω' → Set ℂ`, `hX : ∀ ω', MeasurableSet` | RULED | R2 |
| `α`, `hα : α ∈ Icc (-2) 2` | SOURCE | tex:L393 |
| `hd : dGamma √(8/3) = 4` | RULED | R3 (tex:L512 "d = 4") |
| `z`, `s`, `hs : 0 < s` | SOURCE | tex:L524 |

Counts over the 18 theorems: SOURCE/STANDING/TYPING/RULED binder groups as in the table; EXCESS = 0 in every
theorem (checked per theorem below; no theorem has any binder outside the table). Nothing is hidden in a
project-owned Prop: the only project-owned defs are `dimQ`, `thickPts`.

## Definitions

### `dimQ` (draft L15)
BODY_MATCH: OK (`dimH (D.pt '' X)` is the Hausdorff dimension of `(X, D_h)` since Hausdorff measure is
intrinsic to the subset metric; AUTO-2 for content vs measure). PUBLIC_CARRIER: OK (all `Set ℂ`, values in
ℝ≥0∞, no fallback). WELL_DEFINEDNESS/CHARACTERIZATION: N/A_LITERAL. CHOICE_INDEPENDENCE: N/A.
DEFINITION_VERDICT: PASS. **ACCEPT.**

### `thickPts` (draft L19-20)
Body `{z | Tendsto (fun ε => H ε z / Real.log ε⁻¹) (𝓝[>] 0) (𝓝 α)}` matches (1.7)/tex:L384-387: limit ε→0⁺ of
`h_ε(z)/log ε⁻¹`, exact value α, no fallback; `log ε⁻¹ > 0` near 0 so no division junk. `H` is a free
function, so the definition alone is not tied to the field; the tie is the hypothesis `IsCircleAvgVersion` in
every consumer (AUTO-3). Versions agree a.s. everywhere (joint continuity plus a.s. equality at rationals), so
quantifying over all versions loses nothing. Additive random constant in the whole-plane GFF is harmless
(divided by `log ε⁻¹`). DEFINITION_VERDICT: PASS. **ACCEPT.**

## Theorems (each: premises, quantifier order, conclusion; verdict)

**thm_1_3 (L24-29). ACCEPT-WITH-NOTE.** Premises γ in (0,2) only. Order: existence of `D`, then for all
`D D'`, `∃ C > 0` (constant fixed before every `Ω, P, h`, hence deterministic and universal), then a.s. for all
`u v`. Matches tex:L346/L312-315 and base `theorem12Shape` minus the LFPP clause. NOTE (known, pending item 1):
base `IsStrongLQGMetric` has translation/scaling Axiom IV only and a weaker locality than tex Def 1.2, so the
existence half is weaker than the literal source and the uniqueness half is stronger. Acceptable only with the
author's deviation record; no EXCESS binder. The dropped LFPP-convergence clause is not in the source Thm 1.3.

**thm_1_4_det (L32-38). ACCEPT.** Binders in table. Order: X deterministic outside, a.s. inside. Conclusion
`dimQ ≠ ⊤ ∧ (dimH X).toReal = ξQ s - ξ²/2 s²` with `s = (dimQ).toReal`. `toReal` justification: the
`≠ ⊤` conjunct is part of the conclusion (source implicitly real-valued), and `dimH X ≤ 2` for `X ⊆ ℂ`
so its `toReal` is exact. The conjunct is a strengthening, not an excess premise. The relation is invertible
on `[0, d_γ]` because `d_γ = γ/ξ < Q/ξ`, so no spurious solutions are lost or added.

**thm_1_4_indep (L42-49). ACCEPT-WITH-NOTE.** R2 literal: `∀ᵐ ω' ∂P', ∀ᵐ ω ∂P`. NOTE: because the inner
statement is exactly `thm_1_4_det` applied to the fixed Borel set `X ω'`, this anchor follows from
`thm_1_4_det` for every ω' (not only a.e.) by `Eventually.of_forall`; it carries no independence content, and
it is strictly weaker than "a.s. under `P.prod P'`" (iterated a.e. does not imply product a.e. without joint
measurability of the bad set, which the draft neither assumes nor needs). This is exactly what R2 asked for,
so not a reject, but the author should know the `_indep` anchors are mechanical corollaries. No EXCESS.

**thm_1_5_det (L52-59). ACCEPT.** α fixed before the a.s. quantifier (source "for each α a.s."); X fixed
outside. `(ξ(Q-α))⁻¹`: `Q-α ≥ Q-2 > 0` since `Q-2 = (2-γ)²/(2γ) > 0`, and `ξ > 0` (base `xiGamma_pos`), so
no inverse junk. `toReal` OK via the `≠ ⊤` conjunct; `(dimH X).toReal` exact (≤ 2). `max (· - α²/2) 0` matches
(1.12). Endpoints α = ±2 included as in the source.

**thm_1_5_indep (L63-71). ACCEPT-WITH-NOTE.** Same R2 note as thm_1_4_indep; α outside both a.e. quantifiers.

**cor_1_6_det (L74-80). ACCEPT.** `Q² - 2 dimH X ≥ Q² - 4 ≥ 0` (Q ≥ 2 and `dimH X ≤ 2`), so the sqrt
argument is nonnegative; the resulting α = Q - √(Q²-2d) lies in [0,2] (needs `d ≤ 2Q-2`, true), so it is a
legitimate instance of Thm 1.5 and (1.13) is exactly `dimQ X = dimQ (X ∩ T^α)`. α depends only on X, so
placing it inside the a.s. is faithful.

**cor_1_6_indep (L84-91). ACCEPT-WITH-NOTE.** R2 note as above.

**cor_1_7 (L94-99). ACCEPT.** X = ℂ and α = γ in [-2,2]; both equalities with `ENNReal.ofReal (dGamma γ)`
(`dGamma > 0`), one conjunction under one a.s. as in tex:L416. The `H` hypothesis is typing for T^γ, and
non-emptiness of the class is covered by `exists_circleAvgVersion`.

**thm_1_8_quantum (L102-110). ACCEPT.** a.s. outside, `∀ X` Borel inside (worst-case). Branch tests are in ℝ≥0∞
(AUTO-5). First branch: `dimH X < ofReal(2-γ²/2) < 2`, so `4 - 2·dimH ≥ 0` and
`Q - √(4-2d) ≥ Q - 2 > 0`; `toReal` exact; value `d/(ξ(Q-√…))` matches (1.14). Second branch `d_γ`. The
conjunction of two implications is correctly parenthesised (elaborates).

**thm_1_8_euclid (L113-122). ACCEPT.** `s = (dimQ).toReal` is finite on the first branch (`< ofReal(...)`);
the sqrt argument `4 - 2Qξs + ξ²s²` is `> 0` for `s < 2/(ξQ)` (then `2Qξs < 4`). Shape equals (1.15) term
by term. Second branch `dimH X ≤ 2` matches. Split of (1.14)/(1.15) shares no witness (AUTO-14).

**remark_1_9 (L125-130). ACCEPT.** `ofReal(ξ(Q+2))`, `ofReal(ξ(Q-2))` both positive and finite, so ℝ≥0∞
division is the real division (numerator ≤ 2 finite). Matches (1.16)/tex:L494. Not a source theorem number
but AUTO-4.

**cor_1_10_rectifiable (L133-139). ACCEPT.** a.s. outside; every `a ≤ b` and `η` with
`ContinuousOn (D.pt ∘ η) (Icc a b)` and `len ≠ ⊤`. `ContMetric.len = eVariationOn` over `Icc a b`, equal to the
partition supremum for continuous curves; image of a finite-length curve has D-dimension ≤ 1, which is the
source's proof. Constant paths allowed (dimension 0, true). Bound `ξ(Q-ξ+√(ξ²-2Qξ+4))` is (1.15) at s = 1; it is
legal since `ξQ < 2` (`d_γ > 1+γ²/4`), and the sqrt argument is positive there. Matches (1.17).

**cor_1_10_geodesic (L142-148). ACCEPT.** Geodesic = continuous path with `len = ofReal (D(η a, η b))`
(shortest length). Since the length is the finite number D(η a,η b), this is a special case of the previous
anchor (mechanical companion, AUTO-6); conclusion identical.

**cor_1_10_sqrt83_of_dGamma (L152-158). ACCEPT-WITH-NOTE.** Constant verified: `ξ = √(8/3)/4 = 1/√6`,
`Q = 5/√6`, value `(1/6)(4 + √6·√(15/6)) = (4+√15)/6 ≈ 1.3122`. R3 conditional via `hd`. NOTE: `hd` is a
hypothesis the project cannot prove (needs Brownian-map identification). Also `dGamma` is `2/chiDZZ` with
junk fallback `chiDZZ = 1/2` (i.e. d = 4) when no DZZ exponent exists (`Dimension.lean:57`); if the formal
`IsLGDExponent` had no solution, `hd` would hold by junk and the general-γ anchors (which use `dGamma`)
would be false. See global issue G1.

**cor_1_11_of_dGamma (L162-169). ACCEPT-WITH-NOTE.** Order: `z, s` outside, a.s. inside, then `∀ w`. Value: at
`s = 2` the bound is `(2/√6)(3/√6 + 2/√3) = 1 + 2√2/3 = (3+2√2)/3 ≈ 1.9428` (verified), `s=2 < 2/(ξQ) = 2.4`, and the
(1.15) bound is increasing in s there, so quantum dimension `≤ 2` gives the stated bound. The per-component
implication `dimQ(frontier C) ≤ 2 → …` is the right Lean shape for R3's hypothesis "quantum dimension ≤ 2"
(a hypothesis about an a.s. random object cannot be a binder), and is stronger than a global hypothesis.
NOTE: (a) ball reading is the complement of the closed ball `{D ≤ s}`, i.e. components of the open set
`{s < D(z,·)}`, with `frontier` in ℂ — pending author item 2, ACCEPT only with that confirmed; (b) the
unbounded component is included (its frontier is covered only if the hypothesis holds; harmless as a
conditional); (c) the conditional hypothesis of dimension ≤ 2 is not shown satisfiable by this project.

**prop_2_5 (L172-178). ACCEPT.** α fixed outside; a.s. `∀` Borel X (this is the point of the proposition,
stronger than the independent case). ℝ≥0∞ division by a positive finite `ofReal`. Matches (2.16)/tex:L796-803.

**exists_circleAvgVersion (L182-185). ACCEPT.** Not a source result; labelled so. True statement: for
`h = g + f`, take the base version for the GFF `g` (`DFGPS.exists_isCircleAvgVersion`) plus the circle average of
the continuous `f ω` (continuous in `(r,z)`); `circleAvg` is linear on these. It is the right well-posedness
statement because without it the `hH` hypothesis of the anchors could be empty for some `h`. Not tied to
any anchor binder as a premise, so no excess.

**hypotheses_satisfiable (L189-193). ACCEPT-WITH-NOTE.** Right shape: one joint model for `IsStrongLQGMetric γ D`,
a probability space with `IsGFFPlusCont`, and a version `H`, for every γ in (0,2). It covers all anchors'
SOURCE/STANDING/RULED binders except `hd` (R3) and the product-space/Borel `X` binders (trivially satisfiable
with any probability space and `X ω' = ∅`). NOTE: `hd` (R3) is not provable here, so record in RESULTS.md that R3's `hd` and Cor 1.11's dimension hypothesis are not covered by this lemma. Also it is only the existential joint instance, not "for every h" (that is
`exists_circleAvgVersion`), which is sufficient together with it.

## Global issues

G1 (NOTE, project-wide). `dGamma γ = 2 / chiDZZ γ`, and `chiDZZ` has a junk branch `1/2` when the formal
`IsLGDExponent` (DZZ Thm 1.1 in a.s.-limit form with `Nat` truncation of `ℕ∞`) has no solution. All anchors
with `ξ`/`d_γ` are true for generic γ only if the base's formal DZZ exponent exists for every γ in (0,2).
This is the base's standing definition of `d_γ` (tex:L296 "d_γ the LQG dimension exponent"), so it is not an
EXCESS premise, but it is an unproved trust point. Record it in RESULTS.md / `hypotheses_satisfiable`
documentation.

G2 (NOTE, R2). `*_indep` anchors are implied by the `*_det` anchors for every ω'; if the author wants real
independence content the form must be `∀ᵐ p ∂(P.prod P')` with joint measurability of `(ω',x) ↦ X ω'`. Under the
literal R2 text the draft is correct.

G3 (NOTE, pending item 1). Thm 1.3 uses the GM (translation/scaling) strong metric predicate; KPZ anchors
assume the weaker predicate and are therefore stronger, the existence half of `thm_1_3` weaker.

G4. No `ENNReal.ofReal` is applied to a possibly negative real on its stated range, no `Real.sqrt`
argument is negative on its range, no division junk (all checked above). No `toReal` is unjustified.

G5. Constants verified by hand: (4+√15)/6 and (3+2√2)/3 as above; (1.11)-(1.13), (1.15) shapes match the TeX.

No REJECT. VERDICT: 13 ACCEPT, 7 NOTE, 0 REJECT
