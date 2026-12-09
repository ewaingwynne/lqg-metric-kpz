# AU-1: fresh seal audit of `thm_1_3` and `hypotheses_satisfiable`

Auditor: fresh, refute-first, read-only (only this report written). Date 2026-12-09.
Env: `export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"`.

## Pinned targets (manifest `frozen-anchor-manifest.json`)
| ID | state | frozen path | export | provider module / export | source |
|---|---|---|---|---|---|
| `thm.thm_1_3.v1` | SEALED | `LQGMetricKPZ/Frozen/Anchors/thm_1_3.lean` | `LQGMetricKPZ.thm_1_3` | `LQGMetricKPZ.Internal.Anchors.thm_1_3` / `LQGMetricKPZ.Internal.thm_1_3` | paper.txt:L284-L285 |
| `thm.hypotheses_satisfiable.v1` | SEALED | `.../Frozen/Anchors/hypotheses_satisfiable.lean` | `LQGMetricKPZ.hypotheses_satisfiable` | `...Internal.Anchors.hypotheses_satisfiable` / `LQGMetricKPZ.Internal.hypotheses_satisfiable` | non-source (non-vacuity) |

Both: approval ref `review/approvals/M1-M2.md`, surface sha256 e54af23f...35354, `draft_allowlist` empty.

## Source reconstruction (paper.txt L225-L285, Def 1.2, Thm 1.3)
Premise: gamma in (0,2). Conclusion: a gamma-LQG metric exists, and is unique up to a deterministic global
multiplicative constant. Quantifier order: for all D, D' strong metrics, exists C>0 (before Omega, P, h), for all
GFF-plus-continuous h, a.s. D_h = C D'_h. Carriers: whole plane (R1), `DistC -> ContMetric`.
R6: re-export of base `theorem12_proved`, recorded deviation (no rotation clause in Axiom IV; locality as
measurability; no LFPP clause).

## Target 1: `thm_1_3`

### Check Bytes: PASS
- Approved surface file sha256: `sha256sum review/plans/M2-surface-draft.lean.txt` gives
  e54af23fc42ad794c4876e36db4f0ec385ce9423f87c2a65e9b0734bb1835354 (matches).
- A python regexp comparison of the docstring+statement text of `theorem thm_1_3` in the surface draft vs the
  frozen file: `thm_1_3 True` (identical; draft ends `:= by sorry`, frozen ends with
  `by exact LQGMetricKPZ.Internal.thm_1_3 γ hγ0 hγ2` between the PROOF markers).
- `tools/check.sh --quick`: `FROZEN-ANCHOR GUARD OK`, `ALL CHECKS PASSED`.
- `lake build LQGMetricKPZ.Frozen.Anchors.thm_1_3 ...hypotheses_satisfiable`: `Build completed successfully`
  (only an unrelated base linter warning).

### Check Statement vs source and rulings: PASS (with recorded deviation, not a failure)
Five-bin binder table (expanded; `IsStrongLQGMetric` and `IsGFFPlusCont` recursively expanded, they are base
structures/defs with no hidden extra premises beyond the axioms of Def 1.2):

| # | Binder | Bin | Citation |
|---|---|---|---|
| 1 | `γ : ℝ` | TYPING | paper "for each gamma" |
| 2 | `hγ0 : 0 < γ` | SOURCE | Thm 1.3 "gamma in (0,2)" |
| 3 | `hγ2 : γ < 2` | SOURCE | same |
| 4 | `D D' : DistC → ContMetric` (bound, inside conclusion) | TYPING | R1: h -> D_h from D'(C) to continuous metrics |
| 5 | `IsStrongLQGMetric γ D` | SOURCE | "gamma-LQG metric" (Def 1.2; R1, R6) |
| 6 | `IsStrongLQGMetric γ D'` | SOURCE | same |
| 7 | `Ω : Type`, `[MeasurableSpace Ω]`, `P`, `[IsProbabilityMeasure P]` | TYPING | probability space on which h lives |
| 8 | `h : Ω → DistC` | TYPING | random distribution |
| 9 | `IsGFFPlusCont h P` | SOURCE | "h GFF plus continuous function" (Def 1.2) |

Counts: SOURCE 6 (rows 2,3,5,6,9, with 5/6 two binders; 5 distinct premise kinds), TYPING 4 rows, STANDING 0,
RULED 0 (R1/R6 act on the meaning of rows 4-6, not as extra binders), EXCESS 0.
Expansions: `IsStrongLQGMetric` (Statement/LQGMetric.lean:36) = measurable D + Axioms I (length), II (locality),
III (Weyl, xi = xiGamma gamma), IV (coordinate change with Q gamma), all "for h GFF plus continuous"; no
premise-type field (all fields are source axioms in conclusion position of a structure). `IsGFFPlusCont`
(Statement/GFF.lean:51) = measurable h and exists measurable f : Omega -> C(C,R) with h - f a whole-plane GFF
(`IsWholePlaneGFF`: measurable, Gaussian process, centered, covariance = logCov -log|x-y|). `ContMetric` =
continuous C(CxC,R) metric inducing Euclidean topology (matches "continuous metric ... induces the Euclidean
topology"). `DistC` = distributions on the whole plane (R1).
Quantifier order: `(exists D) ∧ ∀ D D', strong → strong → ∃ C > 0, ∀ Ω P h, GFFplusCont → a.s. ∀ u v, D = C D'`:
C chosen before Omega, P, h, so it is deterministic and universal; matches the source and the base Theorem12.
Conclusion carrier `(D (h ω)).1 (u,v)` real distance, equality for all u v simultaneously a.s. (stronger than or
equal to the paper's "a.s. D_h = C D'_h").
Deviations from Def 1.2 (all recorded in R6, so RULED, not failures; noted for the closure statement):
(a) Axiom IV has only real-scale-plus-translation r*u+z, no rotation (the paper's "complex affine map"); weaker
axiom so existence is weaker and uniqueness stronger than the paper's, mixed in direction.
(b) Axiom II is `exists F measurable, a.s. internal U = F(h|U)` for deterministic open U, with F allowed to depend on
(P,h,U) (via the existential after the universal binders), rather than a.s. equality with D_{h|V}.
(c) Existence clause drops the LFPP-convergence conjunct of the base theorem (weakening of the base result, harmless
to the source statement, which has no such clause).
Weyl/coordinate formulas checked: xi = xiGamma, Q = Q gamma, addConst by Q log r: consistent with (1.6),(1.7) for
complex-affine maps with real scaling r.

### Check Provider: PASS
`LQGMetricKPZ/Internal/Anchors/thm_1_3.lean` imports only `LQGMetric.Assembly.MainFinal` and does
`obtain ⟨⟨D, hD, -⟩, hU⟩ := theorem12_proved γ hγ0 hγ2; exact ⟨⟨D, hD⟩, hU⟩`.
`theorem12_proved : Theorem12` (MainFinal.lean:40), `def Theorem12 : Prop := ∀ γ, theorem12Shape γ`
(Statement/Thm12.lean); `theorem12Shape γ` is `0<γ→γ<2→ ...` with no open `Prop` hypotheses; proof is
`CONF.theorem12_openR_hbadB l53HbadBAll_proved`, where `l53HbadBAll_proved : DZZ.L53HbadBAll` is proved in-file by
`DZZ.l53HbadBAll_holds DZZ.l53Node4PartAll_holds DZZ.l53_node3_part` (the "open R / hbadB" Prop is discharged by a
named base theorem). `axioms`: only propext, Classical.choice, Quot.sound (no sorryAx), so no hidden axiomatic
input. Rule 13: satisfied (unconditional).

### Check Axioms: PASS
`python3 -I tools/leanprobe.py axioms LQGMetricKPZ.Frozen.Anchors.thm_1_3 LQGMetricKPZ.thm_1_3` ->
`{"decl": "LQGMetricKPZ.thm_1_3", "axioms": ["propext", "Classical.choice", "Quot.sound"], "nonstandard": []}`

### Check Quarantine: PASS
`grep -rn 'Internal.Anchors.thm_1_3\|Internal.thm_1_3'` over *.lean/*.py/*.sh/*.json (excluding .lake/packages):
only the manifest and `Frozen/Anchors/thm_1_3.lean` (import line 9, use line 31).

### Check exact-type composition (transient file, deleted): PASS
`example (γ) (hγ0) (hγ2) : <independently retyped Thm 1.3 type> := LQGMetricKPZ.thm_1_3 γ hγ0 hγ2` elaborated
with no errors.

### Non-vacuity of the strong-metric / GFF predicates: PASS
Both predicates are inhabited by real data: existence part of `theorem12_proved` provides a D with
`IsStrongLQGMetric` (and the LFPP convergence), `main_result.2.2` gives a genuine normalized whole-plane GFF
(Gaussian, covariance logCov, nondegenerate) and `isGFFPlusCont_of_isWholePlaneGFF` places it in `IsGFFPlusCont`.
Neither predicate is trivially true (the axioms constrain D; IsWholePlaneGFF fixes the covariance), and neither
is contradictory.

**OVERALL `thm_1_3`: ACCEPT** (modulo the R6-recorded deviations (a)-(c)).

## Target 2: `hypotheses_satisfiable`

### Check Bytes: PASS
Same procedure: `hypotheses_satisfiable True` (statement identical to approved surface; proof body is
`by exact LQGMetricKPZ.Internal.hypotheses_satisfiable γ hγ0 hγ2`); manifest prefix/suffix hashes recorded;
guard OK and build OK (above).

### Check Statement: PASS
Statement: `∃ D, IsStrongLQGMetric γ D ∧ ∃ Ω mΩ P (IsProbabilityMeasure P) h, IsGFFPlusCont h P ∧ ∃ H,
DFGPS.IsCircleAvgVersion h P H`.
Binders: `γ` TYPING; `hγ0`, `hγ2` SOURCE (gamma in (0,2), as in thm 1.3 and all anchors). All other items are
existential conclusions. Counts: SOURCE 2, TYPING 1, STANDING 0, RULED 0, EXCESS 0.
`DFGPS.IsCircleAvgVersion` (DFGPS/L2_3Tail.lean:41): `cont` jointly continuous on (0,inf) x C for every omega and
`ae_eq` a.s. equality with `circleAvg (h ω) r z` for each r>0, z: a genuine definition (not trivially true; it
pins H to the circle-average process, and it is how the base consumes it). It is not a source-defining object of
the paper but is the faithful reading of "version of the circle-average process" (AUTO-3).
The statement is an honest joint-satisfiability of all anchor hypotheses (D strong metric, h GFF plus
continuous, H a circle-average version), with one shared (Omega, P, h).

### Check Provider: PASS
Proof: `theorem12_proved` (existence of D), `main_result.2.2` (a normalized whole-plane GFF on a probability
space), `GM.isGFFPlusCont_of_isWholePlaneGFF hh.1`, `DFGPS.exists_isCircleAvgVersion hh.1`. Axioms of each base
result (checked with leanprobe): `theorem12_proved`, `main_result`, `DFGPS.exists_isCircleAvgVersion`,
`GM.isGFFPlusCont_of_isWholePlaneGFF` all only propext, Classical.choice, Quot.sound. All are unconditional
(no open Prop hypotheses; `main_result := ⟨theorem11_proved, theorem12_proved, GFFExist.exists_normalizedWPGFF⟩`).
Rule 13 satisfied. Note D and h are independent witnesses; this is correct since the strong metric applies to
every GFF-plus-continuous h.

### Check Non-vacuity strength: PASS
Witnesses the real objects: `IsStrongLQGMetric` has substantive axioms (see above, base proves existence with the
LFPP-convergence characterization) and the GFF is a genuine whole-plane GFF (covariance logCov, centered,
Gaussian). `IsGFFPlusCont` is not trivial: the field can be any continuous shift of a GFF, but requires the GFF
law. Transient composition check (deleted): `obtain ⟨D,hD,Ω,mΩ,P,hP,h,hh,H,hH⟩ := hypotheses_satisfiable γ ..;
have := hD.length P h hh` elaborated without error, i.e. the produced D really applies to the produced h.

### Check Axioms: PASS
`{"decl": "LQGMetricKPZ.hypotheses_satisfiable", "axioms": ["propext", "Classical.choice", "Quot.sound"], "nonstandard": []}`

### Check Quarantine: PASS
Provider names occur only in the manifest and `Frozen/Anchors/hypotheses_satisfiable.lean` (import line 9, use
line 29).

**OVERALL `hypotheses_satisfiable`: ACCEPT**

## Failures
None. Observations only (not failures): R6 deviations (a)-(c) above affect fidelity of "gamma-LQG metric" to
Def 1.2 and are already author-ruled; the dependency base is not under `LQGMetricKPZ`, and its result
`theorem12_proved` rests on `l53HbadBAll_proved`, discharged in the base itself.
