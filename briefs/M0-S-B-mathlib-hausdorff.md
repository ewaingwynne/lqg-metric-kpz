# M0 survey S-B — Mathlib and sibling libraries: Hausdorff dimension, Frostman, probability tools (read-only)

Project: Lean formalization of Gwynne–Pfeffer, *KPZ formulas for the LQG metric* (arXiv:1905.11790),
in `~/lqg-metric-kpz`. Read `CLAUDE.md` and `PLAN.md` first (especially PLAN §3 "To build here" and §6).
Paper TeX: `source/arxiv-src/metric-kpz-final.tex`. GHM15 §4 (thick points ∩ Borel set, uses
Frostman's lemma for a Borel set A, tex lines ~1231–1451): `source/secondary/1512.01223/tex/brownian_motion_kpz.tex`.

Mathlib is at `.lake/packages/mathlib` (commit a4c8ef0a, oleans available). The sibling library
`.lake/packages/lean-formalizations` is NOT built yet: read its source only (no probes importing it).
You may write tiny Lean probes importing only Mathlib in `.lake/probes/S-B/` and run them with
`export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"; cd ~/lqg-metric-kpz && lake env lean .lake/probes/S-B/X.lean`
(delete them afterwards). Do not run `lake build`.

## Goal

Write `review/M0-survey-mathlib-hausdorff.md` listing exact names (fully qualified, file, signature)
for each item, FOUND / PARTIAL / MISSING, and for MISSING items a concrete in-project route with a
rough line estimate.

## Items

1. Hausdorff dimension: `dimH` definition, `dimH_iUnion`/`dimH_countable_union`-style stability,
   `dimH_mono`, `dimH_le_of_…`, `dimH_image_le_of_holderOnWith` / `HolderOnWith.dimH_image_le`,
   `dimH_of_…` for `ℝ²`/`ℂ` (= 2), `dimH` of open sets, `Real.dimH_…`, relation to `μH` (`hausdorffMeasure`)
   and `le_dimH_of_hausdorffMeasure_ne_zero`, `dimH_le_of_hausdorffMeasure_ne_top`. Also anything giving
   dimension from covers (Hausdorff content via balls, `μH[d] s = 0` from covers with Σ rᵢ^d small).
   How to transport dimH across a homeomorphism that is locally Hölder in one direction, and for a
   type synonym carrying another metric (our `ContMetric.Space D` is ℂ with metric D).
2. Frostman's lemma (any form), the mass distribution principle (a measure with μ(B_r(x)) ≤ C r^s gives
   dim ≥ s), energy/capacity dimension, net measures / dyadic content, the "increasing sets lemma",
   Davies' theorem (Borel/analytic set with H^s = ∞ contains a compact subset with 0 < H^s < ∞),
   Choquet capacitability, analytic sets (`MeasureTheory.AnalyticSet`, Suslin), inner regularity of
   Hausdorff measure on Borel sets. Search Mathlib and ALL of `lean-formalizations` (e.g. `ReflectedGMS/
   MeasureTheory/HausdorffPlane.lean`, `ReflectedGMS/GeomTop/ValidGeneralBorelHausdorff.lean`,
   `MatedCRTHarmonic/GMS4*` thick points, `GaussianLQG`, `LQGDimension`, `SmallGammaGeodesics`,
   `HigherDim*`, `MathFin`, `InteractingSLE/Foundations`). Recommend a route for **Frostman for Borel
   subsets of ℂ** (statement we need: Borel A ⊂ ℂ, 0 < d < dimH A ⇒ ∃ Borel probability μ with
   μ(A) = 1 (or μ supported on a compact K ⊂ A) and μ(B) ≤ C diam(B)^d for all B), with a size estimate.
3. Thick points: any formalization of HMP thick points or their dimension, perfect thick points, or
   GHM's Theorem 4.1 anywhere in `lean-formalizations`.
4. Probability tools in Mathlib: Borel–Cantelli (`measure_limsup_eq_zero` etc.), Markov/Chebyshev
   (`mul_meas_ge_le_lintegral`…), Hölder for lintegral/integral, Gaussian real measure (`gaussianReal`,
   its mgf `mgf_gaussianReal`), Gaussian tail bounds, independence (`IndepFun`, `iIndepFun`),
   product measures + Fubini for `∀ᵐ` (`Measure.ae_prod`, `ae_ae_of_ae_prod`), weak convergence /
   Prokhorov (`ProbabilityMeasure`, `isCompact_closure_of_isTightMeasureSet`), Portmanteau.
5. Real analysis helpers used by the paper's optimisations: monotonicity of `Real.sqrt`, quadratic
   inversion, limits of `log`-ratios (`Real.tendsto_log_…`), `tsum` of geometric series.

## Rules

Read-only except `review/M0-survey-mathlib-hausdorff.md` and your own probes in `.lake/probes/S-B/`
(delete them when done). Hard rules (verbatim): see `briefs/_hard_rules.md` — they apply. Do not spawn
subagents. Use the full budget; do not stop early. Report when done: the path and a 15-line summary
(especially the Frostman route recommendation and its size).
