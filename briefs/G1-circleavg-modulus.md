# Packet G1: the circle-average continuity modulus (GHM15 Lemma 3.13), a.s. form

Project `~/lqg-metric-kpz` (read `CLAUDE.md`, `briefs/_hard_rules.md`). Graph node `ghm15:lem3.13` in `DEPGRAPH.md`
(read it, `ghm15:lem3.13#*` children and `hmp10:prop2.1`). Source: GHM15
`source/secondary/1512.01223/tex/brownian_motion_kpz.tex` Lemma 3.13 (search `lem-circle-cont` / L1099–L1150);
HMP10 Prop 2.1 / Lemma A.4 (`source/secondary/0902.3842/`). Consumers: GHM Lemma 3.15 (`ghm15:lem3.15`, next
packet), paper (2.21) (`lem:2.6#circleavg-continuity`), the thick-point lower bound.

## Route (re-route of the HMP chaining, keeps the statement; the orchestrator logs it)
Instead of re-proving HMP Lemma A.4, use the Kolmogorov–Čentsov **moment** inequality already in the dependency:
`countable_kolmogorov_chentsov` (`.lake/packages/lean-formalizations/BrownianMotion/Continuity/KolmogorovChentsovInequality.lean:365`):
`∫⁻ ω, ⨆ s t ∈ T', edist (X s ω) (X t ω)^p / edist s t^(β p) ∂P ≤ M * constL c d p q β`, for an
`IsAEKolmogorovProcess X P p q M` on a set `U` with `HasCoveringExponent U c d`, `d < q`, `0 < β < (q − d)/p`
(see also `exists_modification_holder`, `IsKolmogorovProcess`, `Dense.holderOnWith_extend` in the same folder).
1. **Increment moments.** For a whole-plane GFF (`IsWholePlaneGFF h P`) and a version `H`
   (`DFGPS.IsCircleAvgVersion h P H`), `H r z − H s w` is centred Gaussian with variance
   `≤ 2 (|r − s| + ‖z − w‖)/min r s` (`IsCircleAvgVersion.variance_sub`, `CircleAvg.map_cInc` gives the law
   `gaussianReal 0 _`). Hence `E|H r z − H s w|^(2m) ≤ c_m ((|r−s| + ‖z−w‖)/min r s)^m` for every `m`
   (Gaussian absolute moments: `QuantumZipper.gaussianAbsMoment`, used in `LQGMetric/Field/CircleAvgKolm.lean:125`).
2. **Scale bands.** For `k ∈ ℕ` rescale the band `ε ∈ [2^(−k−2), 2^(−k)]`, `z ∈ B_R(0)`, to unit size: the field
   `(u, t) ↦ H (2^(−k) t) (2^(−k) u)` on `t ∈ [1/4, 1]`, `u ∈ B_{2^k R}(0)` satisfies the Kolmogorov condition with
   `M` independent of `k` (the `min r s` in the variance bound is ≥ 2^(−k−2)). Cover `B_{2^k R}` by `O(4^k)`
   unit blocks (or use one block with covering exponent `d = 3` and a constant `c` polynomial in `2^k`). Get
   `E[C_k^p] ≤ K · 4^k` for the β-Hölder constant `C_k` of the rescaled field.
3. **Borel–Cantelli** (`measure_limsup_atTop_eq_zero`): `P(C_k > 2^(k δ)) ≤ K 4^k 2^(−k δ p)` is summable for
   `p` large, so a.s. `C_k ≤ 2^(k δ)` for all large `k`. Undo the scaling: for `ε, ε' ∈ (0, 1]` with
   `ε/ε' ∈ [1/2, 2]` (both lie in one band) and `z, z' ∈ B_R(0)`,
   `|H ε z − H ε' z'| ≤ C_k (2^k |(z,ε) − (z',ε')|)^β ≤ C |(z,ε) − (z',ε')|^β ε^(−1/2)` once `β + δ ≤ 1/2`.
   Continuity of `H` passes the bound from the countable dense set to all points.

## Targets (namespace `LQGMetricKPZ.Internal`; files under `LQGMetricKPZ/Internal/CircleAvg/`; names may vary)
- `circleAvg_increment_moment`: step 1.
- `circleAvg_modulus_ae` (**main**): for `IsWholePlaneGFF h P` (probability `P`), `DFGPS.IsCircleAvgVersion h P H`,
  `R > 0`, `0 < β < 1/2`:
  `∀ᵐ ω ∂P, ∃ C : ℝ, ∀ z z' : ℂ, ‖z‖ ≤ R → ‖z'‖ ≤ R → ∀ ε ε' : ℝ, 0 < ε → ε ≤ 1 → 0 < ε' → ε' ≤ 1 →
   ε / ε' ∈ Icc (1/2) 2 → |H ε z ω − H ε' z' ω| ≤ C * (‖z − z'‖ + |ε − ε'|) ^ β / Real.sqrt ε`.
  (GHM's exponent `(1 − r)/2`, `r > 0`, is any `β < 1/2`.)
- `circleAvg_modulus_prob` (GHM's literal form): for every `η > 0` there is `C` with
  `P {ω | ¬ (bound with C)} ≤ η` (outer measure is fine), derived from the a.s. form by continuity from below.
- No normalization is needed (increments only); also give the statement for `IsNormalizedWPGFF` if convenient.

## Rules specific to this packet
- Internal helpers only; no frozen file is touched. Budget ~800–1,500 lines; split files at 1,500 lines.
- Measure the closure of `BrownianMotion.Continuity.KolmogorovChentsovInequality` with
  `python3 -I tools/closure/clos.py BrownianMotion.Continuity.KolmogorovChentsovInequality` before importing; if
  it is not built yet, `lake build` that module only (check `df -h ~` first; disk is shared, ~25 GB free).

## Checks
`export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"; cd ~/lqg-metric-kpz && lake build LQGMetricKPZ.Internal.CircleAvg.<Module>`
(only your modules; no `lake clean`). `#print axioms` for every public theorem via a probe in `.lake/probes/G1/`
(delete each probe by explicit name).

## Hard rules (verbatim)
See `briefs/_hard_rules.md` — they all apply (no sorry/admit/axiom in `LQGMetricKPZ/`, no heartbeat overrides,
drafts only in `.lake/probes/`, no commits, no subagents, namespace `LQGMetricKPZ`, no name clashes, base theorems
only if unconditional — report the unconditional chain you used). Do not edit existing files. Another worker is
writing `LQGMetricKPZ/Internal/Reduction/` and `LQGMetricKPZ/Internal/Anchors/remark_1_9.lean`: do not touch them.

## Stop condition and handoff
Stop when the targets compile sorry-free with standard axioms, or when blocked (land every finished lemma; report
the exact blocking statement). The route is a suggestion: correct it if wrong. Handoff: files; approach; exact
commands and outputs; axioms; base chain used; anything unproved or uncertain.
