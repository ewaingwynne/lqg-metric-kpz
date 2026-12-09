# AU-6: fresh seal audit of `thm.prop_2_5.v1`

Auditor: fresh, refute-first, read-only. Date 2026-12-09.

## Pin
- Manifest: `thm.prop_2_5.v1`, state SEALED, path `LQGMetricKPZ/Frozen/Anchors/prop_2_5.lean`, export
  `LQGMetricKPZ.prop_2_5`, provider `LQGMetricKPZ.Internal.Anchors.prop_2_5` / `LQGMetricKPZ.Internal.prop_2_5`.
- Definition closure hashes (DimQ 4054128a..., ThickPts b86ccf97...) recomputed: match.
- Approved surface `review/plans/M2-surface-draft.lean.txt` sha256 e54af23f...5354: recomputed, matches.

## Verdicts

1. Bytes: PASS. The text from `/-- **Proposition 2.5**` to `:=` in the anchor is character-identical
   (scripted comparison, True) to the approved draft's statement. The only change is the proof body, which is the
   one-line `by exact LQGMetricKPZ.Internal.prop_2_5 hγ0 hγ2 hD P hh hH hα`. `tools/check.sh --quick`: FROZEN-ANCHOR
   GUARD OK, ALL CHECKS PASSED. `lake build LQGMetricKPZ.Frozen.Anchors.prop_2_5`: success.

2. Statement vs source and rulings: PASS.
   - Quantifier order: fixed γ, D, P, h, H, α, then `∀ᵐ ω, ∀ X, MeasurableSet X → ...`. This is "fixed α, a.s. for all
     Borel X simultaneously" (paper.txt:L851-L855, R1 sets U = ℂ, R2/R5 approve the surface).
   - α ∈ Icc (−2) 2 matches Thm 1.5's α ∈ [−2, 2]. The proof only uses α ≤ 2, which is stronger and allowed.
   - `IsGFFPlusCont h P` (R1) and the circle-average version `H` (`DFGPS.IsCircleAvgVersion`: continuity on
     (0,∞)×ℂ for every ω, a.e. equal to `circleAvg` at each fixed (r,z)) are AUTO-3 / R5.
   - The ENNReal division form is faithful. A scratch example showed `0 < ξ(Q−α)` on the whole range (ξ>0, Q−α ≥ Q−2 > 0
     for γ<2), so `ofReal` does not clamp to 0 and the division is not vacuous. `⊤/c = ⊤` forces `dimQ = ⊤`, matching
     the paper's `dim^γ ≥ dim⁰/ξ(Q−α)`. In-provider step: `ENNReal.div_le_of_le_mul` applied to
     `prop25_normalized` (`dimH ≤ ofReal(ξ(Q−α)) * dimQ`).
   - Definitions in the type: `dimQ D X := dimH (D.pt '' X)` and `thickPts H α := {z | H ε z / log ε⁻¹ → α along 𝓝[>] 0}`
     (both SEALED, hashes match). `xiGamma` and `Q` are base.

   Five-bin binder table (one row per expanded binder):

   | Binder | Bin | Citation |
   |---|---|---|
   | γ : ℝ | TYPING | |
   | hγ0 : 0 < γ | SOURCE | γ ∈ (0,2), R1 |
   | hγ2 : γ < 2 | SOURCE | γ ∈ (0,2), R1 |
   | D : DistC → ContMetric | TYPING | |
   | hD : IsStrongLQGMetric γ D | STANDING | Def 1.2, R1, R6. Structure fields measurable/length/locality/weyl/coord are the Def 1.2 axioms, no result smuggled |
   | Ω : Type, [MeasurableSpace Ω] | TYPING | |
   | P : Measure Ω, [IsProbabilityMeasure P] | TYPING | |
   | h : Ω → DistC | TYPING | |
   | hh : IsGFFPlusCont h P | SOURCE | setting of Thm 1.5, R1 |
   | H : ℝ → ℂ → Ω → ℝ | TYPING | |
   | hH : IsCircleAvgVersion h P H | RULED | AUTO-3, R5 (typing of the thick-point set) |
   | α : ℝ | TYPING | |
   | hα : α ∈ Icc (−2) 2 | SOURCE | Thm 1.5 |

   Counts: SOURCE 4 (hγ0, hγ2, hh, hα), STANDING 1 (hD), RULED 1 (hH), TYPING 7, EXCESS 0. No project-owned `Prop` bundles
   in the binders.

3. Provider reduction (`Reduction/Thick.lean`): PASS.
   - `thickPts_congr_of_bounded_diff`: if `H = H' + c` with `c ε z` continuous at ε = 0, then `c/log ε⁻¹ → 0` (since
     `log ε⁻¹ → ∞`), so the thick sets coincide. Correct.
   - `exists_normalized_version`: `exists_normalized_decomp` gives `h = g + F`, `g` normalized WPGFF.
     `Hg := H − circleAverage (F ω) z r`. Continuity of `Hg` is by `continuous_circleAverage_radius_centre`. The a.e.
     identity with `circleAvg (g ω)` is obtained through the mollifier limit. The same thick points hold for every ω,
     because `circleAverage (F ω) z ε` is jointly continuous including ε = 0. `dimQ` equality a.s. for all sets uses
     `hD.length`, `hD.weyl` and `dimH_image_weyl_eq` on a single a.s. event (weyl is a.s. simultaneously for all
     f ∈ C(ℂ,ℝ)). The statement is as claimed.
   - Exponent (T4): `lat_chain` proves `s^(ξ(Q−m)+τ) ≤ n^{−τ} s^{ξQ} e^{ξH(s,z')}` from `H ≥ m·log s⁻¹`. The `+ζ` (here
     `+τ`, with τ = ζ_k) sign is correct. `prop25_block` has `e = ξ(Q−mLo)+τ`. The limit
     `ξ(Q − mLo α ζ_k) + ζ_k → ξ(Q−α)` with ζ_k = 1/(k+2) is proved (`hlim`). The `q = ⊤` case and the eventual positivity
     of the exponent are handled.
   - Lemmas 2.6/2.7 genuinely a.s.: `lem27` is DFGPS `ann_bound_general` with failure probability `C A^{-p}`, p = 4/τ,
     A = n^τ, giving `≤ C n^{-4}` per lattice point (superpolynomial rate, T3). `lem26_prob_summable` is a union over
     ≤ 289 n²(R+1)² points, giving `c/n²`, summable. `lem26_ae` uses `ae_eventually_notMem` (Borel–Cantelli) and
     `ae_all_iff` over R, k. The Lemma 2.3 event is a.s. from `lem23_circleAvg_continuity` (ρ = ζ_k², ζ_k² < 1/2).
   - "D-small ⇒ Euclid-small" is proved, not assumed: `exists_lower_of_norm_ge` (compactness of `closedBall ×ˢ sphere`
     plus positivity of d, plus length-space crossing via `setDistIn_le_edist`) and then `key_ball`
     (`D(zc,w) < r ⇒ ‖w−zc‖ ≤ 3 r^{1/e}`).
   - AUTO-26 re-route keeps the statement: it changes only the proof route (lattice scale from the Euclidean radius,
     base annulus `B̄_{3s/4} → ∂B_{3s/2}` in `B_{2s}`). The anchor statement is unchanged (bytes check). Applying (2.23) to
     X' = X ∩ T^α (P3) is done (`Y`). Lemma 2.1 is used in countable-union form (P4, P10). No Borel hypothesis is used
     (P11), which is a stronger result.
   - No hidden hypotheses: every project lemma used has only analytic/probabilistic premises. `Lem23Event` and
     `LatBound` are deterministic predicates, and their a.s. validity is proved (not assumed) by `lem23_circleAvg_continuity`
     and `lem26_ae`. No conclusion-shaped `Prop` package. Grep of Sec2, Reduction/Thick and the provider for
     sorry/admit/native_decide/axiom/unsafe/maxHeartbeats/implemented_by: no hits.
   - Base inputs (rule 13) are unconditional. Probe: `DFGPS.P41.ann_bound_general (DFGPS.prop3_1 LM.lmLem3_1a)` with
     `LM.lmLem3_1a : Blueprint.LMLem3_1a` a proved constant, and `GM.gm_eq1_15 : 0<γ → IsStrongLQGMetric γ D →
     IsWeakLQGMetric γ D (r ↦ r^(ξQ))`. All four have axioms [propext, Classical.choice, Quot.sound].
   - Provider closure imports only the sealed provider `Internal.Anchors.exists_circleAvgVersion` among
     `Internal.Anchors.*` modules, so no DRAFT_SORRY provider is consumed (rule 4).

4. Axioms: PASS. `python3 -I tools/leanprobe.py axioms LQGMetricKPZ.Frozen.Anchors.prop_2_5 LQGMetricKPZ.prop_2_5` gives
   `["propext","Classical.choice","Quot.sound"]`, `nonstandard: []`. Probe `#print axioms LQGMetricKPZ.Internal.prop_2_5`
   gives the same.

5. Quarantine: PASS. Search for `Internal.Anchors.prop_2_5` / `Internal.prop_2_5` finds only the frozen anchor in Lean
   sources. The other hits are ERRATA.md and the manifest, not Lean files.

6. Term-level consumption: PASS. A transient `example` at the independently reconstructed exact type, with body
   `LQGMetricKPZ.prop_2_5 hγ0 hγ2 hD P hh hH hα`, elaborated with 0 errors. The probe file was in `.lake/probes/AU6/`
   and has been deleted.

## Notes (non-blocking)
- The anchor proves the stronger "all sets X" form, and the statement keeps the `MeasurableSet X` guard that the
  approved surface asked for. The guard is merely redundant.
- Prop 2.5 is stated for the whole plane (R1), so P12's reduction to bounded sets is not needed (the proof is for all
  of ℂ).

## Overall verdict: ACCEPT
