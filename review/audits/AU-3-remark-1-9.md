# AU-3: fresh seal audit of `thm.remark_1_9.v1`

Auditor: fresh, refute-first. Read-only except this report. Probe `.lake/probes/AU3/` created and deleted.

## Pin
- Manifest entry `thm.remark_1_9.v1`: state SEALED, path `LQGMetricKPZ/Frozen/Anchors/remark_1_9.lean`,
  export `LQGMetricKPZ.remark_1_9`, provider `LQGMetricKPZ.Internal.remark_1_9` (module
  `LQGMetricKPZ.Internal.Anchors.remark_1_9`), source `paper.txt:L471-L480`, `draft_allowlist` empty.
- Approved bytes `review/plans/M2-surface-draft.lean.txt`: sha256 e54af23f...5354 (matches the manifest and the brief).

## Checks

1. **Bytes: PASS.** The theorem statement in the frozen file (binders through the conclusion) is identical to the
   approved draft; `diff` of the two extracted statements prints no difference. The only change from the draft is the
   proof body `by exact LQGMetricKPZ.Internal.remark_1_9 hγ0 hγ2 hD P hh` (draft: `by sorry`).
   `tools/check.sh --quick`: "FROZEN-ANCHOR GUARD OK", "ALL CHECKS PASSED".

2. **Source reconstruction.** Remark 1.9 (tex L486-L493): DFGPS Thm 1.7 gives a.s. local Hölder continuity of
   id : (U, Euclid) -> (U, D_h) with every exponent < xi(Q-2), and of the inverse with every exponent < 1/(xi(Q+2)).
   Hence a.s., for any Borel X, dim0_H X / (xi(Q+2)) <= dim^gamma_H X <= dim0_H X / (xi(Q-2)). Rulings: R1 (U = C,
   h = whole-plane GFF plus continuous, D strong LQG metric, gamma in (0,2)), R5 (surface approved), AUTO-2 (dim = Mathlib
   `dimH`), AUTO-4 (anchor is (1.16); Hölder is a graph node), AUTO-19 (ball-dim bridge, not used here).

3. **Statement vs source: PASS.**
   - Quantifiers: `∀ᵐ ω, ∀ X, MeasurableSet X → ...`: one null set serves all Borel X simultaneously. The source
     phrase "a.s. for any Borel set" is naturally this simultaneous reading, and it is the form the Hölder argument
     gives; it is at least as strong as the per-X reading. The provider in fact proves it for all `X : Set ℂ`
     (see item 5), so restricting to measurable X loses nothing and matches the source.
   - Exponents: lower bound divides by `ofReal (xi*(Q+2))`, upper by `ofReal (xi*(Q-2))`, as in (1.13)/(1.16). Correct
     orientation: smaller dimension denominators-wise ordering `xi(Q-2) < xi(Q+2)`.
   - ℝ≥0∞ conventions: both denominators are strictly positive reals: `Base.xiGamma_pos` (xi > 0 for gamma > 0) and
     `Base.Q_sub_two_pos` (Q-2 > 0 for gamma in (0,2); Q+2 > 0 follows). So `ofReal` is faithful, there is no
     division by zero, and the `x/0 = ⊤` ℝ≥0∞ convention is never triggered. If `dimH X = ∞` (impossible for X ⊆ ℂ, where
     it is at most 2, but the statement does not need this) both sides are `⊤`, consistent with the real inequalities.
   - Carriers: `dimQ (D (h ω)) X = dimH (D.pt '' X)` (frozen `Defs/DimQ.lean`, definition_closure listed in manifest),
     the Hausdorff dimension of X as a subset of (C, D_h); the Euclidean dimension is `dimH X` on C. Matches paper.

   Binder table (five-bin test):

   | Binder | Type / role | Bin | Citation |
   |---|---|---|---|
   | `γ : ℝ` | gamma | SOURCE | R1 |
   | `hγ0 : 0 < γ`, `hγ2 : γ < 2` | gamma in (0,2) | SOURCE | R1 |
   | `D : DistC → ContMetric` | the metric | SOURCE | R1 |
   | `hD : IsStrongLQGMetric γ D` | D is a strong gamma-LQG metric (Axioms I-IV, measurable) | SOURCE | R1; base Def 1.2 (R6 deviation noted) |
   | `Ω : Type`, `[MeasurableSpace Ω]`, `P`, `[IsProbabilityMeasure P]` | probability space | TYPING | R1 |
   | `h : Ω → DistC`, `hh : IsGFFPlusCont h P` | h is a whole-plane GFF plus a continuous function | SOURCE | R1 |

   Counts: SOURCE 5 (γ with its two bounds counted as one input, D with hD, h with hh: γ-range, D/hD, h/hh), TYPING 1,
   STANDING 0, RULED 0 (R1 supplies the carriers of SOURCE rows), EXCESS 0. `IsStrongLQGMetric` and `IsGFFPlusCont` are
   base-library structure/Prop definitions (hidden premises expanded: measurability, Axioms I-IV; measurable `h`, random
   continuous `f`, whole-plane GFF `h - f`), not project-owned aliases.

4. **Provider chain: PASS.**
   - `Reduction/Normalize.lean`: `exists_normalized_decomp` builds `g = (h-f) - (h-f)_1(0)`, `F = f + (h-f)_1(0)` with
     `h ω = addFun (g ω) (F ω)` for every ω and `g` an `IsNormalizedWPGFF` (circle average vanishing a.s. via the base
     `ae_circleAvg_addConst_one_zero`). `exists_normalized_ae_dimQ_eq` uses `hD.length` and `hD.weyl` on the
     `IsGFFPlusCont` field `g` (a single a.s. set, quantified over all f and all z,w inside), then
     `dimH_image_weyl_eq` for each ω and X. Hypotheses of the helper are discharged by those two axioms.
   - `Reduction/WeylDim.lean`: local bi-Lipschitz of D and its Weyl scaling `e^{xi F}D` on small D-balls (uses locality of
     the internal metric for a length metric, `exp(±M)` bounds from compactness), then countable stability of `dimH`
     (`countable_cover_nhds`, `dimH_bUnion`) and `LipschitzOnWith.dimH_image_le` both directions. No hidden hypotheses.
   - `Holder/Pathwise.lean`: applies `Base.dfgpsProp3_18` (polynomially high probability, uniform in the scale r)
     at r = 1, c = r^{xi Q} (from `GM.gm_eq1_15`, strong implies weak), with `h_1(0) = 0`; geometric eps_n -> 0 and
     Borel-Cantelli (P(∩ bad_n) <= C eps_n^p -> 0, p > 0) give an a.s. scale for each integer ball. Exponents are
     `χ < xi(Q-2)` and `χ' > xi(Q+2)`.
   - `Holder/Deterministic.lean`: local to uniform constants on closed balls (compactness; positivity of D off the
     diagonal on the compact set {|u-v| >= eps}).
   - `Holder/Dimension.lean`: `dimQ_le_of_holder` (HolderOnWith.dimH_image_le, exponent χ) and
     `dimH_le_of_inv_holder` (HolderOnWith of exponent 1/χ' from the image to C); `holder_dim_bounds_ae` takes a countable
     family of exponents a(1-1/(k+2)) -> a=xi(Q-2) and b(1+1/(k+2)) -> b=xi(Q+2), `ae_all_iff`, and passes to the limit
     with `ENNReal.Tendsto.const_mul` (inverse ofReal is not 0, so no ⊤·0 issue). It proves the sharp exponents ξ(Q+2)
     (lower) and ξ(Q-2) (upper) for ALL `X : Set ℂ` simultaneously, as in (1.13). Normalized case only, correctly
     reduced to by the normalization step.
   - Anchor provider `Internal/Anchors/remark_1_9.lean`: obtains `g` normalized, `filter_upwards` with `holder_dim_bounds_ae`
     and the dimQ equality, `rw [h2 X]; exact h1 X`. Dimension-image equality `dimQ = dimH (D.pt '' X)` unfolds definitionally.

5. **Base inputs unconditional (hard rule 13): PASS.** `Base.dfgpsProp3_18` is `DFGPS.dfgpsProp3_18_cited LM.lmLem3_1a
   dgThm1_5KU dgProp3_21` with the DZZ/DG inputs discharged by named base theorems (`l53HbadBAll_proved`,
   `DG.L37Q.dgLem3_7`, ...). `#print axioms` for `LQGMetricKPZ.Base.dfgpsProp3_18`,
   `LQGMetricKPZ.Base.Q_sub_two_pos`, `LQGMetricKPZ.holder_dim_bounds_ae`,
   `LQGMetricKPZ.Internal.exists_normalized_ae_dimQ_eq`, `LQGMetricKPZ.Internal.dimH_image_weyl_eq` are each
   `[propext, Classical.choice, Quot.sound]`, so no `sorryAx` or project axiom is reachable from any base input.
   `DFGPSProp3_18` in the base is transcribed with the paper's quantifiers (K compact, χ in (0, ξ(Q-2)), χ' > ξ(Q+2), every
   scale 𝕣 > 0, polynomially high probability uniform in 𝕣). A grep for `sorry|native_decide|maxHeartbeats` over the
   chain and BaseInputs is empty; none of the chain files imports a Frozen anchor.

6. **Exact-type consumption: PASS.** Transient probe `.lake/probes/AU3/p.lean` (deleted): an `example` at the independently
   written exact type with body `LQGMetricKPZ.remark_1_9 hγ0 hγ2 hD P hh` compiled with no error.

7. **Axioms: PASS.** `python3 -I tools/leanprobe.py axioms LQGMetricKPZ.Frozen.Anchors.remark_1_9 LQGMetricKPZ.remark_1_9`:
   `{"axioms": ["propext", "Classical.choice", "Quot.sound"], "nonstandard": []}`.
   `lake build LQGMetricKPZ.Frozen.Anchors.remark_1_9`: "Build completed successfully (7559 jobs)", only a
   deprecation warning (`Set.mem_setOf_eq`) in `Holder/Deterministic.lean:74`.

8. **Quarantine: PASS.** `grep -rl 'Internal.Anchors.remark_1_9|Internal.remark_1_9'` over tracked `.lean` and `.json`: only
   `frozen-anchor-manifest.json` and the frozen anchor itself.

## Notes (non-blocking)
- The anchor depends on `IsStrongLQGMetric`, whose differences from GM Def 1.2 are recorded in R6; non-vacuity is the
  concern of `thm_1_3`, not of this anchor.
- Only the Hölder half "existence" of DFGPS Thm 1.7 is needed and is proved in-project (AUTO-4); the remark's final
  sentences ("strictly better than (1.16)") feed no root and are excluded.

## Verdict
No failure found in any check. **ACCEPT**.
