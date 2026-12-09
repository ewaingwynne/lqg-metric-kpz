# AU-7a: fresh seal audit of Thm 1.5 (`thm_1_5_det`, `thm_1_5_indep`) and its (1.11) input

Auditor: fresh, refute-first, read-only. Probes in `.lake/probes/AU7a/` (deleted). No file other than this report was written.

## Pins
- Manifest entries `thm.thm_1_5_det.v1`, `thm.thm_1_5_indep.v1`: kind theorem, state SEALED, approval M1-M2 (R5), source `paper.txt:L355-L362`,
  paths `LQGMetricKPZ/Frozen/Anchors/thm_1_5_{det,indep}.lean`, exports `LQGMetricKPZ.thm_1_5_{det,indep}`,
  providers `LQGMetricKPZ.Internal.Anchors.thm_1_5_{det,indep}` exporting `LQGMetricKPZ.Internal.thm_1_5_{det,indep}`,
  definition closure DimQ.lean, ThickPts.lean (hashes in manifest, `tools/check.sh --quick` passes the frozen-anchor guard).
- Approved surface `review/plans/M2-surface-draft.lean.txt`: sha256 e54af23f...35354 (recomputed, matches).

## Source reconstruction (independent)
Thm 1.5 (paper.txt:L355-L362): X a deterministic Borel set or a random Borel set independent of h; for each alpha in [-2,2], a.s.
dim^gamma_H(X ∩ Th^alpha) = (xi(Q-alpha))^{-1} max(dim^0_H X - alpha^2/2, 0). Rulings: R1 (U = C, h whole-plane GFF + continuous,
D strong gamma-LQG metric, gamma in (0,2)); R2 (random X: "for P'-a.e. omega', P-a.s."); AUTO-3 (thick points of a continuous circle-average
version H). The paper's quantifier order is "for each alpha, a.s.", which is what the anchors state (alpha fixed outside the ae).

## Check 1: Bytes
PASS (both). Python comparison of the frozen theorem statement and docstring with the approved draft: identical for det and indep.
The only difference from the draft is the proof body `by exact LQGMetricKPZ.Internal.thm_1_5_{det,indep} ...` between the
`FROZEN_ANCHOR_PROOF_BEGIN/END` markers. `tools/check.sh --quick`: "FROZEN-ANCHOR GUARD OK", "ALL CHECKS PASSED".

## Check 2: Statement vs source, five-bin binder table
### thm_1_5_det (17 binders)
| binder | bin | citation |
|---|---|---|
| gamma : R | TYPING | R1 |
| hgamma0 : 0 < gamma, hgamma2 : gamma < 2 | SOURCE (2) | R1, gamma in (0,2) |
| D : DistC -> ContMetric | TYPING | R1 |
| hD : IsStrongLQGMetric gamma D | SOURCE | R1 (Def 1.2 strong metric; R6 deviation recorded) |
| Omega, [MeasurableSpace Omega], P, [IsProbabilityMeasure P] | TYPING (4) | probability space for h |
| h : Omega -> DistC | TYPING | |
| hh : IsGFFPlusCont h P | SOURCE | R1 |
| H : R -> C -> Omega -> R | TYPING-by-AUTO-3 (counted RULED with hH) | AUTO-3 |
| hH : DFGPS.IsCircleAvgVersion h P H | RULED | AUTO-3 (continuous on (0,inf) x C for every omega; H r z = circleAvg a.s.) |
| X : Set C | TYPING | |
| hX : MeasurableSet X | SOURCE | "Borel set" |
| alpha : R | TYPING | |
| hα : alpha ∈ Icc (-2) 2 | SOURCE | "for each alpha in [-2,2]" |

Counts: SOURCE 6, STANDING 0, RULED 2 (H, hH; AUTO-3), TYPING 9, EXCESS 0.

### thm_1_5_indep (21 binders)
Same as det, plus Omega', [MeasurableSpace Omega'], P', [IsProbabilityMeasure P'] (TYPING, 4 with X' below), X : Omega' -> Set C (TYPING),
and hX : forall omega', MeasurableSet (X omega') (SOURCE, R2: Borel). Counts: SOURCE 6, RULED 2, TYPING 13, EXCESS 0.
The independence is encoded by product-style quantification (R2) and is stronger than needed: no joint measurability of X in omega' is assumed,
and the conclusion holds for every omega' (so the outer ae is trivially realised).

Conclusion and vacuity: `≠ ⊤` conjunct plus `toReal` equation; `xi(Q-alpha) > 0` since xi > 0 and Q > 2 >= alpha (proved: `WC.Q_gt_two`,
`Q_gt_two_upper`, `Base.xiGamma_pos`), so the real inverse is genuine, no division by 0. `(dimH X).toReal`: dimH X <= 2 for X in C
(`Internal.dimH_le_two`), so no toReal of top. No `ofReal` clamping, no `Real.sqrt` in the statement. The `max(·,0)` is the source's. When
`max = 0` the statement forces `dimQ = 0` (i.e. toReal = 0 and not top), which is the source value (dim of a set of dim 0 / empty set is 0).
The `≠ ⊤` conjunct is a genuine strengthening (the source's equality is in R, so finiteness is implicit). Carriers: dimQ D X = dimH (D.pt '' X)
in the metric space (C, D) (ContMetric.Space with `dist x y = D.1 (x,y)`), dimH on X is the Euclidean one on C. Normalization alpha in
[-2,2] and the exponent alpha^2/2 match the source. VERDICT: PASS (both).

## Check 3: Provider
PASS (both). Providers are one-line assemblies: `Final.thm_1_5_{det,indep}_of_lower ... (thick_lower_ae_gffPlusCont hh hH hX hα)`
(for indep, `fun ω' => thick_lower_ae_gffPlusCont hh hH (hX ω') hα`). The (1.11) hypothesis `h11` of the conditional lemmas in
`Internal/Final/Thm15.lean` is discharged term-level by the (1.11) theorem, the upper bound by `Internal.thm_1_5_upper` and the lower bound
by the sealed anchor `LQGMetricKPZ.prop_2_5` (AU-6 ACCEPT). No conclusion-shaped Prop packages: the project-owned Prop defs in the chain
(`Lem23Event`, `LatBound`, `AnnSep`, `RatDense`, `RatClosed`, `CPath`, `CPathN`, `KValid`, `KOuter`, `ballEvent` (a Set), `CtsBM`) are
local events/structure predicates; `Lem23Event` is produced by `lem23_circleAvg_continuity` inside `ae_dimQ_thick_le`. Base inputs:
`DFGPS.L319.moment_eps Base.prop3_9 ... (GM.gm_eq1_15 hγ0 hD)` are applied to proved constants (see AU-6). Import closure of the two anchors:
112 project modules; the manifest has no non-SEALED entry, so no DRAFT_SORRY module is imported; no `sorry`/`axiom` grep hits in `LQGMetricKPZ/`.

## Check 4: Axioms
PASS (both). `python3 -I tools/leanprobe.py axioms LQGMetricKPZ.Frozen.Anchors.thm_1_5_det LQGMetricKPZ.thm_1_5_det` and the `indep` twin:
`["propext","Classical.choice","Quot.sound"]`, `nonstandard: []`. Same for `Internal.thick_lower_ae_gffPlusCont`, `Internal.thm_1_5_upper`,
`thick_lower_ae_unit` and the base `ZeroOneCM.measure_preimage_eq_zero_or_one_of_ratShift` (probe `#print axioms`).

## Check 5: Quarantine
PASS. `grep -rl "Internal.Anchors.thm_1_5"` over LQGMetricKPZ, review, tools: only the two frozen anchors.

## Check 6: Term-level consumption
PASS. Probe `.lake/probes/AU7a/P.lean` (deleted) compiled with 0 errors: `example`s at the independently reconstructed exact types of det and
indep with body `LQGMetricKPZ.thm_1_5_{det,indep} ...`, and an `example` at the exact (1.11) type
`∀ A measurable, α ∈ [-2,2], ∀ᵐ ω, ofReal ((dimH A).toReal - α²/2) ≤ dimH (A ∩ thickPts (fun ε z => H ε z ω) α)` with body
`Internal.thick_lower_ae_gffPlusCont hh hH hA hα`, i.e. under exactly the hypotheses (hh, hH, hA, hα) and nothing else.

## Extra focus
- (1.11): `thick_lower_ae_gffPlusCont` has no extra hypothesis (confirmed by the exact-type example). Chain: `thick_lower_ae` (alpha in [-2,2]) splits
  alpha >= 0 (`thick_lower_ae_nonneg`) and alpha < 0 (reflect h -> -h via `isWholePlaneGFF_neg`, `isCircleAvgVersion_neg`, `thickPts_neg`);
  `thick_lower_ae_nonneg` reduces rational b < d - alpha^2/2, d < dimH A, `μH[d] A = ⊤` (Mathlib `hausdorffMeasure_of_lt_dimH`) and a compact
  K ⊆ A with `μH[d] K ≠ 0` (Frostman input `exists_compact_hausdorffMeasure_ne_zero`, `A` analytic since measurable), a half-unit square piece, and
  translation (`thick_lower_ae_compact`, `IsometryEquiv.hausdorffMeasure_image`), then `thick_lower_ae_unit`. Plane GFF + continuous function
  handled by `exists_normalized_decomp` and `thickPts_congr_of_bounded_diff` (circle average of a continuous function is continuous in
  (centre, radius), so it is o(log 1/eps)).
  0-1 law (`thick_lower_ae_unit`): the base theorem `ZeroOneCM.measure_preimage_eq_zero_or_one_of_ratShift` is applied with `hX :=
  isGaussianProcess_cX hh` (proved from `CircleAvg.isGaussianProcess_incProc`), `hmeas := measurable_cX hh`, `hcent := integral_cX hh`
  (all proved theorems of `CanonField.lean`, on the countable index set CIdx of rational circle-average increments), measurability of
  `Gs = ⋃_{σ : CIdx →₀ ℚ} (· - shp σ)⁻¹' G'` proved, and `hinv` proved as an actual set equality (reindexing σ ↦ σ ± single i q), so the
  `=ᵐ` is discharged by `rw [hset]`. Positive probability of `G'` comes from `exists_event_dimH_thick_of_events` with the canonical-law
  events; `P(Gs) = 1` by the dichotomy; `thickPts_canonH_sub_shp` shows thick points are unchanged by a rational Cameron-Martin shift
  (the shift is o(log 1/eps)). The result is stated with `∀ᵐ` (outer measure form, no measurability of the dimension event assumed).
  No hidden hypothesis found.
- Upper bound: `thm_1_5_upper` reduces to a normalized field (`exists_normalized_version`), uses the ae statement `ae_dimQ_thick_le` for
  countably many (k, l, x) (rational) and the repair F1/F2 is implemented as the source audit prescribes (`ballEvent` with the increment
  h_{2s}(z) - h_1(z) on |h_1(z)| <= K, Chernoff with lambda in {m, M}, s <= 1/2, uniform in z; `UpperEvent.lean`/`UpperBall.lean`). The
  l range is `(0, 4 d_γ/γ²)` (hypothesis `hℓB : ℓ < 4 * dGamma γ / γ ^ 2` in `ae_dimQ_thick_le`; `Lem24.lem_2_4` has `p < 4 dGamma/γ²`);
  `thickUpperBound_lt` proves the target value V < 4 d_γ/γ² for all d <= 2, alpha <= 2, via the identity
  `4(Q-α)/γ - (2 - α²/2) = (αγ-4)²/(2γ²)` and `αγ < 4` (so the extremal case X = C, alpha = gamma is covered, S1 P1). `exists_upper_params`
  produces zeta = 1/(k+1) with `ζ² < 1/2`, `mHi < Q`, `0 < mLo` for alpha > 0 resp. `mHi < 0` for alpha < 0, a rational l in (V, V+delta) and
  tail exponent nu consistent with the `ν = 0 ∨ ...` side conditions, all within the ae-intersection over countable parameters.
- `max(·,0)` and `≠ ⊤`: in `thm_1_5_det_of_lower`, `ofReal m ≤ ofReal(d - α²/2)` (m = max) by cases, `hge` from prop_2_5 via
  `ENNReal.ofReal_div_of_pos` (denominator positive), `hup` gives `≠ ⊤` and `le_antisymm` gives equality with `ofReal(...)`, whence the toReal
  equation by `toReal_ofReal` of a nonnegative number. Sound.

## Notes (non-blocking)
- The indep anchor does not use P' beyond being a probability space; this is a (harmless) strengthening of R2.
- hX in the indep anchor is only pointwise measurability, which is what R2 needs.

## Verdicts
| target | bytes | statement/binders | provider | axioms | quarantine | consumption |
|---|---|---|---|---|---|---|
| thm_1_5_det | PASS | PASS (EXCESS 0) | PASS | PASS | PASS | PASS |
| thm_1_5_indep | PASS | PASS (EXCESS 0) | PASS | PASS | PASS | PASS |

(1.11) input `Internal.thick_lower_ae_gffPlusCont`: no extra hypothesis, axiom-clean, 0-1 law inputs discharged: PASS.

## Overall verdict: ACCEPT
