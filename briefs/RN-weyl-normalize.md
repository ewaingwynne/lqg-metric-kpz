# Packet RN: the Weyl-scaling / normalization reduction (`red:normalize`) and the provider of Remark 1.9

Project `~/lqg-metric-kpz` (read `CLAUDE.md`, `briefs/_hard_rules.md`). Graph node `red:normalize` in
`DEPGRAPH.md` (read it and its SOURCE_GAP S1-G1 note); source audit `review/source-audit/S1.md` (search G1, G2,
§5.5) and `S2.md` §5.5. Paper: `source/paper.txt` L650–L659 ("we may assume h is a whole-plane GFF normalized
so that h_1(0) = 0"). Ruling R1: whole plane only.

## Goal
Show that the quantum dimension is unchanged when the continuous part and the additive constant of the field are
removed, and use it to prove the frozen anchor `LQGMetricKPZ.remark_1_9`
(`LQGMetricKPZ/Frozen/Anchors/remark_1_9.lean`, read-only; state DRAFT_SORRY — **do not import it**) from the
already-proved normalized case `LQGMetricKPZ.holder_dim_bounds_ae` (`LQGMetricKPZ/Internal/Holder/Dimension.lean`).

## Targets (namespace `LQGMetricKPZ.Internal` unless stated; names may vary, report them)
1. `LQGMetricKPZ/Internal/Reduction/WeylDim.lean` — deterministic:
   if `D` is a `ContMetric` with `D.IsLength`, `f : C(ℂ, ℝ)`, `ξ : ℝ`, and `D' : ContMetric` satisfies
   `∀ z w, ENNReal.ofReal (D'.1 (z, w)) = weylScale ξ f D z w`, then `∀ X : Set ℂ, dimH (D'.pt '' X) = dimH (D.pt '' X)`.
   Suggested route: on every Euclidean ball `B_R(0)` the identity is bi-Lipschitz between `D` and `D'` for points
   that are `D`-close (paths of near-minimal length stay inside a larger compact, where `e^{ξ f}` is between two
   positive constants; use the base's `weylScale_le_exp_mul`, `le_weylScale_of_exit`, `exists_weylScale_le_near`,
   `weylScale_le_of_path`, `weylScale_euclidean_of_small`, …, in `LQGMetric/Metric/Weyl*.lean`). Then
   `LipschitzOnWith.dimH_image_le` on small pieces and countable stability (`dimH_iUnion`) for both directions.
   Also the constant case: `D' = e^{ξ c} • D` gives the same dimension (scaling, `weylScale_smul` or directly).
2. `LQGMetricKPZ/Internal/Reduction/Normalize.lean` — probabilistic: for `IsGFFPlusCont h P` (probability `P`)
   there is `g : Ω → DistC` with `IsNormalizedWPGFF g P` and, almost surely, a continuous `F ω : C(ℂ, ℝ)` with
   `h ω = addFun (g ω) (F ω)` (here `F ω = f ω + (h − f)_1(0)(ω)`; check how the base handles subtracting a
   random constant: `addConst`, `IsWholePlaneGFF` is tested against `TestC0`, which may already be mean-zero; look
   for base lemmas on normalization, e.g. in `LQGMetric/Papers/GM/` or `Field/CircleAvgRate.lean`
   `ae_circleAvg_addConst*`). Then, for `IsStrongLQGMetric γ D`:
   `∀ᵐ ω ∂P, ∀ X, dimQ (D (h ω)) X = dimQ (D (g ω)) X` via axiom III (`hD.weyl`, applied to the field `g`,
   which is GFF-plus-continuous by `GM.isGFFPlusCont_of_isNormalized…` or similar) and axiom I (`hD.length`).
   `dimQ` is `LQGMetricKPZ.dimQ` (`LQGMetricKPZ/Frozen/Defs/DimQ.lean`, a sealed definition you may import):
   `dimQ D X = dimH (D.pt '' X)`.
3. Provider `LQGMetricKPZ/Internal/Anchors/remark_1_9.lean` (currently an empty provider stub — you own it):
   `theorem LQGMetricKPZ.Internal.remark_1_9` with **exactly** the binders, order and conclusion of the frozen
   `LQGMetricKPZ.remark_1_9` (copy its statement byte-for-byte except the name/namespace), proved from 1 + 2 +
   `holder_dim_bounds_ae`. Keep the provider file's header docstring.

## Rules specific to this packet
- Do not add hypotheses to target 3. Targets 1–2 are internal helpers; their hypotheses must be ones the provider
  discharges.
- Measurability of `X` in the anchor is not needed by your proof; that is fine.
- Budget: ~600–1,200 lines in total; split files at 1,500 lines.

## Checks
`export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"; cd ~/lqg-metric-kpz && lake build LQGMetricKPZ.Internal.Anchors.remark_1_9`
(only your modules; no `lake clean`). `#print axioms` for each public theorem in a probe under `.lake/probes/RN/`
(delete each probe by explicit name). Check `df -h ~` before building. Measure new imports with
`python3 -I tools/closure/clos.py <Module>` and import narrowly.

## Hard rules (verbatim)
See `briefs/_hard_rules.md` — they all apply (no sorry/admit/axiom in `LQGMetricKPZ/`, no heartbeat overrides,
drafts only in `.lake/probes/`, no commits, no subagents, namespace `LQGMetricKPZ`, no name clashes, base theorems
only if unconditional — report the unconditional chain you used). Do not edit existing files other than the
provider stub `LQGMetricKPZ/Internal/Anchors/remark_1_9.lean`.

## Stop condition and handoff
Stop when all targets compile sorry-free with standard axioms, or when blocked (land every finished lemma; report
the exact blocking statement). The route is a suggestion: correct it if wrong. Handoff: files; approach; exact
commands and outputs; axioms; base chain used; anything unproved or uncertain.
