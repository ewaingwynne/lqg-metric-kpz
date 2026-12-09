# AU-7b: fresh seal audit of Thm 1.4 (det, indep), Cor 1.6 (det, indep), Cor 1.7

Auditor: fresh, refute-first (read-only; probe `.lake/probes/AU7b/P.lean`, deleted). Date 2026-12-09.
Targets: `thm.thm_1_4_det.v1`, `thm.thm_1_4_indep.v1`, `thm.cor_1_6_det.v1`, `thm.cor_1_6_indep.v1`,
`thm.cor_1_7.v1` (manifest state SEALED, `AUTHOR_APPROVED`; all 20 anchors SEALED, none DRAFT_SORRY).

## Common checks (all five targets)

| Check | Result | Evidence |
|---|---|---|
| Bytes | PASS | whitespace-normalised statement (from `theorem` to `:=`) of each frozen file is a substring of `review/plans/M2-surface-draft.lean.txt` (sha256 e54af23f...5354, verified); proof is only `by exact LQGMetricKPZ.Internal.<name> ...`; `tools/check.sh --quick`: FROZEN-ANCHOR GUARD OK, ALL CHECKS PASSED |
| Axioms | PASS | `leanprobe.py axioms` for all five: `[propext, Classical.choice, Quot.sound]`, nonstandard `[]`. Also same for `thm_1_5_det_of_lower`, `thm_1_4_lower`, `dimQ_univ_le_dGamma`, `thm_1_4_core_of_lower`, `thick_lower_ae_gffPlusCont`, `alphaStar_dimH_mem`, `eq_of_kpzF_le` |
| Exact-type / consumption | PASS | transient probe: independently re-typed statements (thickPts unfolded by hand for Cor 1.6/1.7) closed by exact `LQGMetricKPZ.<name>`; `*_indep` also closed by `Eventually.of_forall fun ω' => thm_1_4_det ...`. All elaborate with no error. |
| Quarantine | PASS | `grep Internal.Anchors.(thm_1_4|cor_1_6|cor_1_7)`: imported only by the five matching Frozen anchors. Frozen imports used by providers: only `Frozen.Anchors.exists_circleAvgVersion` (Thm14.lean) and `prop_2_5` (Thm15.lean), both SEALED. |
| Provider hygiene | PASS | no `sorry`/`native_decide` anywhere in `LQGMetricKPZ`; `Final.thm_1_4_core_of_lower`, `thm_1_5_det_of_lower`, `thm_1_4_lower`, `thm_1_5_upper`, `thick_lower_ae_gffPlusCont`, `lem_3_1_internal`, `exists_normalized_ae_dimQ_eq` carry only the source binders (no Prop-node/gate/bundle hypotheses). The only conditional lemmas are `*_of_lower`, whose `h11` (the (1.11) lower bound) is discharged in each provider by `thick_lower_ae_gffPlusCont hh hH hX (Final.alphaStar_dimH_mem ..)` at the exact exponent (types match term-for-term: `ofReal (dimH A.toReal - α^2/2) ≤ dimH (A ∩ thickPts (fun ε z => H ε z ω) α)`, `α ∈ Icc (-2) 2`). The `h11` in `thm_1_4_det_of_lower`/`indep_of_lower` is `∀ H, IsCircleAvgVersion → ...`; the provider supplies it for every version. AU-7a audits that lemma. |
| Base inputs (rule 13) | PASS | base inputs appear only as `IsStrongLQGMetric`, `IsGFFPlusCont`, `IsCircleAvgVersion` (STANDING/SOURCE) and unconditional base lemmas; axiom closure clean. |

## Mathematics (independent reconstruction)

Source: paper.txt L320-L330 (Thm 1.4), L360-L375 (Cor 1.6, 1.7); rulings R1 (U = C, whole-plane GFF + continuous,
strong metric), R2 (product form `for P'-a.e. ω', P-a.s.`), AUTO-3 (thick points of a circle-average version H).

Proof route (checked step by step in Lean text): d = dim_H X in [0,2] (`dimH_le_two`), r = sqrt(Q^2 - 2d) > 0
(Q > 2 so Q^2 > 4 >= 2d: no clamping, no negative radicand), alpha* = Q - r in [0, gamma] subset [-2,2],
d - alpha*^2/2 = r*alpha* >= 0, so `(xi(Q - alpha*))^-1 * max(d - alpha*^2/2, 0) = alpha*/xi` (`value_eq`).
Thm 1.5 at alpha* (upper bound + Prop 2.5 + (1.11)) gives dim^g(X ∩ T^alpha*) = alpha*/xi, finite; monotonicity gives
s := dim^g X >= alpha*/xi; the lower half K1 gives s <= d_gamma (hence s ≠ ⊤) and kpzF(s) <= d = kpzF(alpha*/xi);
`eq_of_kpzF_le` uses the factorisation kpzF(s) - kpzF(u) = xi(s-u)(Q - xi(s+u)/2) with xi*s <= gamma < Q to get
s = alpha*/xi (strict monotonicity on [0, Q/xi]; d_gamma < Q/xi since xi*d_gamma = gamma < Q). `kpz_eq_of_core` then
turns s = alpha*/xi into the KPZ equation via `kpzF_alphaStar`. All steps are real algebra, checked by Lean.

## Per target

### thm_1_4_det: PASS
Five-bin binder table (conclusion: dimQ ≠ ⊤ ∧ KPZ equation with toReal):

| Binder | Bin | Citation |
|---|---|---|
| γ, hγ0 : 0<γ, hγ2 : γ<2 | SOURCE/R1 | γ ∈ (0,2), R1 |
| D : DistC → ContMetric, hD : IsStrongLQGMetric γ D | STANDING | γ-LQG metric (Def 1.2, Thm 1.3), R1, R6 |
| Ω, [MeasurableSpace Ω], P, [IsProbabilityMeasure P] | TYPING | probability space carrying h |
| h : Ω → DistC, hh : IsGFFPlusCont h P | SOURCE/R1 | "h a GFF plus a continuous function" (U = C) |
| X : Set ℂ, hX : MeasurableSet X | SOURCE | "deterministic Borel set" |

Counts: SOURCE 4 (γ-range, h, hh, X/hX), STANDING 2 (D, hD), TYPING 3, RULED 0 extra (R1 supplies U = C), EXCESS 0.
Statement vs source (1.9): paper `dim0 X = ξQ dimγ X - ξ²/2 (dimγ X)²`; frozen has `(dimH X).toReal = ξQ s - ξ²/2 s²`
with s = `(dimQ ..).toReal`, plus the conjunct `dimQ ≠ ⊤`. toReal of dimH X is faithful (dimH X <= 2); the
`≠ ⊤` conjunct makes `toReal` of dimQ non-vacuous (no junk 0 from ⊤); no ofReal clamping; no ENNReal division.
`dimQ D X = dimH (D.pt '' X)` with `D.Space` carrying `dist x y = D.1 (x,y)`: Hausdorff dimension of (X, D). Faithful.
Verdicts: bytes PASS, statement/binders PASS, vacuity PASS, provider PASS, axioms PASS, quarantine PASS.

### thm_1_4_indep: PASS
Binder table = thm_1_4_det rows plus `Ω', [MeasurableSpace Ω'], P', [IsProbabilityMeasure P']` (TYPING, R2) and
`X : Ω' → Set ℂ`, `hX : ∀ ω', MeasurableSet (X ω')` (SOURCE: random Borel set, R2). Counts: SOURCE 5, STANDING 2,
TYPING 6, EXCESS 0. Conclusion `∀ᵐ ω' ∂P', ∀ᵐ ω ∂P, ...` is literally R2 ("for P'-a.e. ω', P-a.s."): independence is
encoded by the product structure (h depends only on ω, X only on ω'); the form follows pointwise from the
deterministic theorem (`Eventually.of_forall`), which is the correct and strongest reading (no measurability of
ω' ↦ X ω' is needed or assumed beyond Borel-ness of each section). Probe re-proved it by that composition.
Verdicts: all PASS.

### cor_1_6_det: PASS
Binder table = thm_1_4_det rows plus `H : ℝ → ℂ → Ω → ℝ`, `hH : DFGPS.IsCircleAvgVersion h P H` (SOURCE/AUTO-3: the
circle-average process used to define Th^α; version is jointly continuous and a.s. equal to `circleAvg` at each
fixed (ε,z)). Counts: SOURCE 6, STANDING 2, TYPING 3, EXCESS 0.
Statement: `dimQ X = dimQ (X ∩ thickPts H* α*)` in ℝ≥0∞ with `α* = Q - sqrt(Q^2 - 2 (dimH X).toReal)` equals the paper's
`Q - sqrt(Q^2 - 2 dim0 X)` (1.13); radicand > 0 as shown, so no sqrt-of-negative junk. Equality in ℝ≥0∞ (stronger than
real equality; both sides proved finite). `thickPts` body verified (`#print`): `Tendsto (H ε z / log ε⁻¹) (𝓝[>] 0) (𝓝 α)`.
Provider: `ENNReal.toReal_eq_toReal_iff'` with both sides ≠ ⊤. Verdicts: all PASS.

### cor_1_6_indep: PASS
cor_1_6_det binders plus `Ω', P', X, hX` as in thm_1_4_indep. Counts: SOURCE 7, STANDING 2, TYPING 6, EXCESS 0. R2 form, same
faithfulness argument; H is outside the ω'-quantifier and fixed, which is stronger than (implied by) the
paper reading, and H depends only on ω. Verdicts: all PASS.

### cor_1_7: PASS
Binders = cor_1_6_det binders without X (Th^γ and U = C fixed). Counts: SOURCE 4+1 (H, hH), STANDING 2, TYPING 3, EXCESS 0.
Checks: `dimH ℂ = 2` (`Real.dimH_univ_eq_finrank`, `Complex.finrank_real_complex`), `alphaStar γ 2 = γ`
(`alphaStar_two`: r = Q - γ since (Q-γ)² = Q²-4, Q-γ>0), `γ/ξ = d_γ` (`gamma_div_xi`, ξ = γ/d_γ, d_γ>0), and
`(2 - γ²/2)/(ξ(Q-γ)) = d_γ` is subsumed by the general `value_eq` at d = 2 (value = α*/ξ = γ/ξ). Conclusion
`dimQ univ = ofReal (dGamma γ) ∧ dimQ (thickPts H γ) = ofReal (dGamma γ)`; `ofReal` is exact since d_γ > 0
(`DG.dGamma_pos`) and both values are proved finite before `ofReal_toReal`. Matches paper "dim^γ(U) = dim^γ Th^γ = d_γ". Verdicts: all PASS.

## Extra-focus findings
* `toReal` of dimQ with `≠ ⊤`: closed. alpha* ∈ [0, gamma] proved (`alphaStar_nonneg`, `alphaStar_le`), kpzF(alpha*/ξ) = d (`kpzF_alphaStar`), strict
  monotonicity handled by the factorisation in `eq_of_kpzF_le`, `dimQ X <= d_γ < Q/ξ` via `thm_1_4_lower` and `xi*d_γ = γ < Q`.
* Junk branch of `chiDZZ` (1/2 if no DZZ exponent): recorded in S1 D9; irrelevant here because every proof step uses only
  `dGamma_pos` and algebra, no statement here asserts `dGamma` is the DZZ limit. Not a failure (pre-existing, accepted base convention).
* Lower half K1 (`Thm14Lower.lean`) with the extended ℓ-range (AUTO-11, S2 P2) and `exists_normalized_ae_dimQ_eq` (Weyl scaling reduction)
  have no extra hypotheses; sorry-free axiom closure.

## Overall verdict: ACCEPT
No EXCESS binder, no vacuity, no hidden hypothesis, bytes match approved surface, axioms clean, quarantine intact.
Residual notes (not failures): (1) `thick_lower_ae_gffPlusCont` itself is audited by AU-7a, here only its use is checked (matches
its statement exactly); (2) the manifest `abi_sha256` values were not independently recomputed beyond the repository's
`tools/check.sh --quick` guard.
