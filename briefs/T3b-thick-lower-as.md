# Packet T3b: GHM Thm 4.1 lower bound almost surely, for every Borel set (0–1 law and reductions)

Project `~/lqg-metric-kpz` (read `CLAUDE.md`, `briefs/_hard_rules.md`). **Read in full** `review/source-audit/S3.md`
§3.4 step 1, §3.5 (the zero–one law route and the measurability dodge), §3.6 rows G-A1 and G-A10, §5, and findings
**P8** (α = 0), **Q3** (compact K ⊂ A), **Q6** (`∀ᵐ` conclusion, no measurability claim on the dimension event).
ERRATA AUTO-3. Graph nodes `ghm15:thm4.1.lower#reduce`, `#positive-prob`, `#conclude`, `ghm15:thm4.1.lower` in
`DEPGRAPH.md`.

## Target (internal; namespace `LQGMetricKPZ.Internal`; new files under `LQGMetricKPZ/Internal/Thick/`, e.g.
## `Canonical.lean`, `ZeroOne.lean`, `Reduce.lean`, `LowerAS.lean`)
`thick_lower_ae`: for `IsWholePlaneGFF h P` (P a probability measure), a version `H` (`DFGPS.IsCircleAvgVersion h P H`),
a measurable `A : Set ℂ` and `α ∈ [−2, 2]`:
`∀ᵐ ω ∂P, ENNReal.ofReal ((dimH A).toReal - α ^ 2 / 2) ≤ dimH (A ∩ thickPts (fun ε z => H ε z ω) α)`.
Then the corollary for `IsGFFPlusCont h P` with a version `H`, via `Internal/Reduction/Thick.lean`
(`exists_normalized_version`: same thick points for every ω; a normalized whole-plane GFF is a whole-plane GFF).
This is (1.11) in the form the paper consumes (lower bound only; the "=" is not needed).

## Landed inputs (sorry-free)
- **Positive probability** (T3a): `LQGMetricKPZ.exists_positive_event_dimH_thick` (`Internal/Thick/LowerPos.lean`:
  `K` compact, `K ⊆ perfUnitHalfOpen = [0,1)²`, `μH[d] K ≠ 0`, `0 < α ≤ 2`, `b < d − α²/2`) and its **abstract core**
  `exists_event_perfect_measure` (`Internal/Thick/LowerPosAbs.lean`): over an **arbitrary** probability space and an
  arbitrary `H`, given measurable events `perfEn H α n z`, the one-point bound `hone` and the kernel pair bound
  `hpair`, it yields a measurable `G` with `0 < P G` and, for each `ω ∈ G`, a probability measure on
  `perfectPts H α K ω` with finite `b`-energy. `perfectPts_subset_thick` (`Perfect.lean`) is pathwise (needs only joint
  continuity of `H(·,·,ω)`), `ofReal_le_dimH_of_energy_lt_top` (`Infrastructure/Energy/Method.lean`) converts.
  Estimates: `perfEn_prob_ge` (`OnePoint.lean`, α ∈ [0, 2]), `perfEn_pair_kernel_le` (`PairBound.lean`),
  null-measurability `nullMeasurableSet_perfEn` (`NullMeas.lean`).
- **0–1 law (base):** `QuantumZipper.ZeroOneCM.measure_preimage_eq_zero_or_one_of_ratShift`
  (`.lake/packages/lean-formalizations/QuantumZipper/Proofs/LQG/ZeroOneCM.lean:287`): `X : I → Ω → ℝ` a centred
  Gaussian process with measurable coordinates, `A ⊆ (I → ℝ)` measurable and invariant up to `law X`-null sets under
  `x ↦ x + q • covK X P · i` (`q ∈ ℚ`, `i ∈ I`) ⇒ `P(X ∈ A) ∈ {0, 1}`. Read its hypotheses (`hX`, `hmeas`, `hcent`)
  and how `QuantumZipper/Proofs/LQG/Positivity.lean:400` uses it.
- Base field facts: `IsCircleAvgVersion.isGaussianProcess` (`LQGMetric/Papers/DFGPS/L2_3Tail.lean:83`),
  `measurable_circleAvg_left` (`LQGMetric/Field/MeasurableAvg.lean:116`), `IsWholePlaneGFF.affineComp`
  (`LQGMetric/Field/GFFInvariance.lean:156`), `CircleAvg.covariance_cInc`, the circle-average covariance kernel
  (log-potential of a circle measure; continuous in (ε, z)), `CircleAvgCont.circleAvg_ofCont`.
- Reductions: `exists_compact_hausdorffMeasure_ne_zero` (`Infrastructure/Frostman/Capacitability.lean:137`),
  `dimH_iUnion`, `Internal/Sec2/Lem21.lean` (`dimH_iUnion_eq`).

## Suggested route (correct it if wrong; S3 §3.5)
1. **Canonical space.** Let `I` be the countable set of rational `(ε, z)` with `ε > 0`, `X_i ω := H ε z ω` (or a
   measurable modification: `circleAvg (h ω) ε z`, which equals it a.s. by `ae_eq`; the version may not be measurable
   in ω, so pick the measurable one for `hmeas`). On the path space `I → ℝ` with law `L = P.map X`, define the
   measurable set `C` of paths that extend jointly continuously to `(0,∞) × ℂ` (uniform continuity on rational
   compact boxes: countable conditions) and the extension `ext x`. A.s. `X ω ∈ C` and `ext (X ω) = H(·,·,ω)`.
   Transport the events: `perfEn (ext ·) α n z` is a measurable subset of `C` with `L`-probability `P(perfEn H α n z)`,
   and similarly for pairs. Apply `exists_event_perfect_measure` **on the canonical space** to get a measurable
   `G' ⊆ I → ℝ`, `L G' > 0`, with the pathwise implication `x ∈ G' ∩ C ⇒ dimH (K ∩ thickPts (ext x) α) ≥ b`.
2. **Shift invariance.** For `i ∈ I` the shift `x ↦ x + q • covK X P · i` corresponds to adding `q` times the circle
   average of a continuous function `φ_i` (the log-potential of the circle measure at `i`, normalized as the field is);
   it maps `C` to `C`, and `thickPts (ext (x + s)) α = thickPts (ext x) α` because the circle average of a continuous
   function stays bounded as `ε → 0` (`thickPts_congr_of_bounded_diff`, `Reduction/Thick.lean`).
3. **Saturation** `G* := ⋃_{s ∈ 𝕊} (G' + s)`, `𝕊` the countable group of finite rational combinations: measurable,
   exactly invariant, `L G* ≥ L G' > 0`, and `G* ∩ C ⊆ {dim ≥ b}`. The base 0–1 law gives `P(X ∈ G*) = 1`, hence
   `∀ᵐ ω, ofReal b ≤ dimH (K ∩ thickPts H α)` (outer-measure form, Q6).
4. **Reductions (G-A1).** Borel `A`, rational `d < dimH A`, `b < d − α²/2`: a compact `K ⊆ A` with `μH[d] K ≠ 0`; a
   piece `K ∩ (c + [0,1)²)` (closed: intersect with a closed square slightly inside, or use countably many compact
   pieces) with positive `μH[d]`, translated to `[0,1)²` via `IsWholePlaneGFF.affineComp` (the translated field has
   version `H ε (z + c)`); `α < 0` via `−h` (prove `IsWholePlaneGFF` is preserved under negation if the base lacks it,
   and `thickPts (−H) (−α) = thickPts H α`); `α = 0` (P8: check whether T3a's assembly needs `0 < α`; if so, extend
   it for α = 0 in a new file using `perfEn_prob_ge` at α = 0); countable intersection over rational `(d, b)` and the
   trivial case `dimH A − α²/2 ≤ 0`.

## Rules specific to this packet
- Budget ~1,500–2,500 lines; split files at 1,500. New files only under `LQGMetricKPZ/Internal/Thick/`. Do not edit
  existing files; if T3a's abstract lemma needs a small generalization, add a variant in a new file.
- If a step of the route fails, stop that piece and report the exact obstruction (statement and why); land finished
  lemmas. Do not weaken the target.

## Checks
`export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"; cd ~/lqg-metric-kpz && lake build LQGMetricKPZ.Internal.Thick.<Module>`
(no `lake clean`; `df -h ~` first). `#print axioms` for every public theorem via a probe in `.lake/probes/T3b/` (delete
each probe by explicit name). New names checked with `python3 -I tools/name_clash.py`.

## Hard rules (verbatim)
See `briefs/_hard_rules.md` — they all apply (no sorry/admit/axiom in any file under `LQGMetricKPZ/` **at any time** —
drafts with `sorry` live only in `.lake/probes/T3b/`, never even for a few seconds in a tracked directory (two earlier
workers broke this; do not); no heartbeat overrides; no commits; no subagents; namespace `LQGMetricKPZ`; no name
clashes; base theorems only if unconditional — report the chain). Another worker is writing
`LQGMetricKPZ/Internal/Sec2/` (files `Upper*`, `Lem24*`): do not touch them.

## Stop condition and handoff
Stop when `thick_lower_ae` and its `IsGFFPlusCont` corollary compile sorry-free with standard axioms, or when blocked.
Handoff: files; approach; exact commands and outputs; axioms; exact statements; anything unproved or uncertain.
