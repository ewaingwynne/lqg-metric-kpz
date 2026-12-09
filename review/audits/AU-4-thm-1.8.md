# AU-4: seal audit of `thm_1_8_quantum` and `thm_1_8_euclid`

Auditor: fresh, refute-first. Date 2026-12-09. Read-only except this report. Probe dir `.lake/probes/AU4/` created and deleted.

## Pinned identity (manifest `frozen-anchor-manifest.json`)

| | quantum | euclid |
|---|---|---|
| ID | `thm.thm_1_8_quantum.v1` | `thm.thm_1_8_euclid.v1` |
| path | `LQGMetricKPZ/Frozen/Anchors/thm_1_8_quantum.lean` | `.../thm_1_8_euclid.lean` |
| export | `LQGMetricKPZ.thm_1_8_quantum` | `LQGMetricKPZ.thm_1_8_euclid` |
| state | SEALED | SEALED |
| source range | paper.txt:L405-L425 | paper.txt:L426-L440 |
| provider | `LQGMetricKPZ.Internal.Anchors.thm_1_8_quantum` / `Internal.thm_1_8_quantum` | `...euclid` |
| approval | author, 2026-12-09, surface sha e54af23f...5354 | same |

`sha256sum review/plans/M2-surface-draft.lean.txt` = e54af23fc42ad794c4876e36db4f0ec385ce9423f87c2a65e9b0734bb1835354 (matches). `Frozen/Defs/DimQ.lean` sha = 4054128a...11e3 (matches manifest `definition_closure`).

## Source reconstruction (TeX L427-L446, paper.txt L405-L440, R1, R5)

Whole plane (R1, U = C). A.s., for every Borel X:
- (1.14) `dim^γ X <= dim^0 X / (ξ(Q - sqrt(4 - 2 dim^0 X)))` if `dim^0 X < 2 - γ²/2`; `<= d_γ` if `dim^0 X >= 2 - γ²/2`.
- (1.15) `dim^0 X <= ξ t (Q - ξ t + sqrt(4 - 2Qξ t + ξ² t²))`, t = dim^γ X, if `t < 2/(ξQ)`; `<= 2` if `t >= 2/(ξQ)`.
Premises: γ in (0,2), D a strong LQG metric, h whole-plane GFF plus continuous function. The a.s. event is X-free (the "for every Borel X" is inside the a.s.).

## Check 1: bytes — PASS

- Python comparison of the declaration text (docstring through `:=`) of each frozen file against the approved draft (`thm_1_8_*` blocks in `M2-surface-draft.lean.txt`): identical for both (True/True). Only the proof body differs: `by exact LQGMetricKPZ.Internal.thm_1_8_{quantum,euclid} hγ0 hγ2 hD P hh` between the PROOF markers.
- `tools/check.sh --quick`: `FROZEN-ANCHOR GUARD OK`, `ALL CHECKS PASSED`. (An earlier run during the audit failed on an unrelated `Thick/BMTilt.lean` sorry from the other worker; a later run was clean. Not attributable to these targets.)
- `lake build LQGMetricKPZ.Frozen.Anchors.thm_1_8_quantum LQGMetricKPZ.Frozen.Anchors.thm_1_8_euclid`: `Build completed successfully (7604 jobs)`, only linter warnings.

## Check 2: statement vs source — PASS

- Thresholds: `ENNReal.ofReal (2 - γ ^ 2 / 2)` and `ENNReal.ofReal (2 / (xiGamma γ * Q γ))` match the source. Branch at equality: `<` for the closed-form branch, `ofReal thr <= .` for the d_γ / 2 branch, matching "<" / ">=" in the TeX.
- Closed forms: (1.14) `(dimH X).toReal / (ξ (Q - sqrt (4 - 2 (dimH X).toReal)))` and (1.15) `ξ t (Q - ξ t + sqrt (4 - 2Qξ t + ξ² t²))` with t = `(dimQ ..).toReal` equal the TeX formulas term by term.
- `toReal` conventions: in the first branches the argument is below a finite threshold (`dimH X < 2 - γ²/2 <= 2`, `dimQ < 2/(ξQ)`), so `toReal` is faithful and `⊤` cannot occur; the provider proves the finiteness (`hfin` in `ReduceQ`/`ReduceE`). The second branch of (1.14) has no `toReal`. In (1.15) branch 2, `dimQ = ⊤` is allowed and the conclusion `dimH X <= 2` is trivial (`dimH X <= dimH univ = 2` via `Real.dimH_univ_eq_finrank`); neither branch is vacuous, and `dimH X = ⊤` is impossible since X ⊆ C (dimH <= 2).
- Denominators/radicands: for `x = dimH X < 2 - γ²/2`, `sqrt(4-2x) in (γ, 2]`, so `Q - sqrt > Q - 2 > 0` (no division by zero). For `0 <= t < 2/(ξQ)`, `u = ξ t` is below the smaller root γ of `u² - 2Qu + 4` (since `2/Q < γ`), so the radicand is positive and Lean's `sqrt` clamping never acts.
- Empty / null X: `dimH ∅ = 0 = dimQ ∅`; both inequalities read `0 <= 0` (RHS `ofReal 0`), true.
- A.s. simultaneously for all Borel X: `∀ᵐ ω, ∀ X, MeasurableSet X -> ...`, correct quantifier order (X after ω).
- Carrier: `X : Set ℂ`, `MeasurableSet X` (Borel by the standard Borel structure on C); `dimQ (D (h ω)) X = dimH (D.pt '' X)` in the metric space `(C, D)` (Frozen/Defs/DimQ, body `dimH (D.pt '' X)`, the Hausdorff dimension in `(C,D)`; AUTO-2 convention).
- `ξ = xiGamma γ = γ/dGamma γ`, `Q = Q γ`, `d_γ = dGamma γ = 2/chiDZZ γ` are base objects (rule 13), reused not redefined. Watch item (not a finding for this audit): `chiDZZ` has a junk fallback `1/2` if no DZZ exponent exists; the base proves `chiDZZ_pos` and the exponent is the paper's `χ` when it exists. This is the base statement layer shared by every anchor and the same convention as the other approved anchors.

## Check 3: five-bin binder table (both targets, identical binders)

| # | binder | bin | citation |
|---|---|---|---|
| 1 | `{γ : ℝ}` | TYPING | γ of Thm 1.8 |
| 2 | `hγ0 : 0 < γ` | SOURCE/RULED | γ in (0,2), R1 |
| 3 | `hγ2 : γ < 2` | SOURCE/RULED | γ in (0,2), R1 |
| 4 | `{D : DistC → ContMetric}` | TYPING | metric as a function of the field (base convention) |
| 5 | `hD : IsStrongLQGMetric γ D` | RULED | "D_h the γ-LQG metric", R1 (definition `IsStrongLQGMetric` is the base Def 1.2, ruled in R6 for the deviations) |
| 6 | `{Ω : Type}` | TYPING | probability space |
| 7 | `[MeasurableSpace Ω]` | TYPING | |
| 8 | `(P : Measure Ω)` | TYPING | |
| 9 | `[IsProbabilityMeasure P]` | TYPING | |
| 10 | `{h : Ω → DistC}` | TYPING | the field |
| 11 | `hh : IsGFFPlusCont h P` | RULED | "h whole-plane GFF plus continuous function", R1 |

Counts: SOURCE 2 (rows 2, 3, also tied to R1), STANDING 0, TYPING 7, RULED 2 (rows 5, 11; rows 2/3 counted as SOURCE), EXCESS 0. Recursive expansion: `IsStrongLQGMetric` (base structure, fields Axioms I-IV + measurability, all of Def 1.2 minus Axiom V which is not a premise of Thm 1.8 in the paper's `D_h` for the strong metric) and `IsGFFPlusCont` (`Measurable h ∧ ∃ f measurable, IsWholePlaneGFF (h - f) P`) are base objects, no project-owned bundle. No hidden premise. `Ω : Type` (universe 0) matches the base `IsStrongLQGMetric` fields, which quantify over `Ω : Type`; recorded in the approved surface (R5). EXCESS = 0: PASS.

## Check 4: exact-type / term-level consumption — PASS

Transient `.lake/probes/AU4/P.lean` (deleted) imported both Frozen anchors and elaborated, at the independently re-typed statements, `example ... : <exact type> := thm_1_8_quantum hγ0 hγ2 hD P hh` and the same for `thm_1_8_euclid`. Both elaborated without error (the only error was my own extra `#check @thm_1_3`, an unrelated unqualified-name typo inside the probe). Also the anchor files compile as part of the build above. Satisfiability of the premises (non-vacuity) is the frozen `hypotheses_satisfiable` / `thm_1_3` anchors (existence of D, base GFF), not re-audited here.

## Check 5: provider chain — PASS

- `Internal/Anchors/thm_1_8_quantum.lean`: filter_upwards of `thm_1_8_quantum_lt` (first conjunct, WorstCase) and `ae_forall_dimQ_le_dGamma` (KPZ/DimUniv, d_γ branch) with the exact statement; the implication `ofReal thr <= dimH X -> ...` is discharged by the X-wide bound (P6 repair realised: monotonicity of `dimH` image from `dimQ univ <= d_γ`, itself from `thm_1_4_lower` applied to `univ` through the extended ℓ-range, AUTO-11).
- `Internal/Anchors/thm_1_8_euclid.lean`: `exists_normalized_ae_dimQ_eq` (Reduction/Normalize) + `WC.euclid_normalized`; branch 2 is the trivial `dimH X <= dimH univ = 2`.
- Lattice translation (`WorstCase/Translate.lean`): `ae_translate` really uses `hD.coord P g _ 1 1 z` (Axiom IV with r = 1, translation by z), `hD.length` and `hD.weyl` (Axiom III) on the translated normalized field `gz z g = addConst (affineComp 1 z g) (-(circleAvg ..))`; `isNormalized_gz` shows the translate is again a normalized whole-plane GFF (via `IsWholePlaneGFF.affineComp`/`addConst` and `CircleAvg.ae_circleAvg_addConst_one_zero`); constant `K = exp(ξ·circleAvg)` positive; `dimH_image_translate` proves equality of dimensions by two Lipschitz maps with constants K and K⁻¹. `Decomp` and `dimH_pt_eq_iSup`/`dimH_eq_iSup_Yz` use countable stability over the lattice Z² (a.s. via `ae_all_iff`), reducing X to the pieces `X ∩ (z + [0,1)²)`.
- S2 repairs implemented (spot check): F1/F1' `WorstCase/Classes.lean` `sum_le_classes` caps the large classes by the total count `B` and the threshold σ (the repair `Σ_{k<k(x)} 2^{(e_k - p s_{k-1})N} + B 2^{-pσN}`), used in `QuantumLevel`/`EuclidLevel`; F3 count `2^{ℓ(m+1)}` in `TileCover.lean` (`(T m).card <= 2^(ℓ*(m+1))`) and `EuclidLevel`; P11 `ζ_j = min(..)/(j+1)` countable family (`QuantumDet`, `EuclidProb`) combined by `ae_all_iff`; P10 `ζ_j <= ξ(Q-2)/2` and `<= 1/(2ξ(Q+2))` so `s_0, t_0 > 0`; G6/G7 via `Tiling/Lem43*`, `DyadicCover`.
- No hidden hypotheses: all provider theorems carry only the frozen binders (checked signatures of `thm_1_8_quantum_lt`, `quantum_lt_normalized`, `euclid_normalized`, `unitE`, `ae_forall_dimQ_le_dGamma`); the final frozen export has exactly the approved binders and is axiom-clean, so nothing smuggled can remain.
- Base inputs (rule 13): `BaseInputs.lean` re-wraps unconditional base theorems (`dfgpsProp3_18` etc.); `Base.xiGamma_pos`, `Base.Q_sub_two_pos`, `DG.dGamma_pos`, `DG.chiDZZ_pos` are unconditional lemmas (no open Prop hypotheses).

## Check 6: axioms — PASS

```
python3 -I tools/leanprobe.py axioms LQGMetricKPZ.Frozen.Anchors.thm_1_8_quantum LQGMetricKPZ.thm_1_8_quantum
{"axioms": ["propext", "Classical.choice", "Quot.sound"], "nonstandard": []}
python3 -I tools/leanprobe.py axioms LQGMetricKPZ.Frozen.Anchors.thm_1_8_euclid LQGMetricKPZ.thm_1_8_euclid
{"axioms": ["propext", "Classical.choice", "Quot.sound"], "nonstandard": []}
```

No `sorryAx`, no project axiom.

## Check 7: quarantine — PASS

`grep` across `LQGMetricKPZ/` and the manifest: `LQGMetricKPZ.Internal.Anchors.thm_1_8_{quantum,euclid}` are imported only by their own Frozen anchor; the provider exports are referenced only in the anchor proof bodies. `WorstCase/QuantumThm.lean` mentions `Internal.thm_1_8_quantum_lt` only in prose (a distinct, non-anchor helper).

## Findings

None blocking. Observations (no action required): the `Ω : Type` universe restriction and the base `chiDZZ` junk fallback are inherited base conventions shared with all other approved anchors; the d_γ branch of (1.14) depends on the lower half of Thm 1.4 (S2 P6/Q2, AUTO-11), as recorded in the graph.

## Verdicts

- `thm_1_8_quantum`: **ACCEPT**
- `thm_1_8_euclid`: **ACCEPT**

Overall: **ACCEPT**
