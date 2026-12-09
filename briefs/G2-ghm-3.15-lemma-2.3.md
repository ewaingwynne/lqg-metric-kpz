# Packet G2: GHM15 Lemmas 3.14–3.15 (pair-free route) and paper Lemma 2.3

Project `~/lqg-metric-kpz` (read `CLAUDE.md`, `briefs/_hard_rules.md`). Sources: GHM15
`source/secondary/1512.01223/tex/brownian_motion_kpz.tex` Lemmas 3.14–3.15 and their proofs (around L1150–L1230);
paper Lemma 2.3 (`source/paper.txt` around L617–L626). **Read** `review/source-audit/S3.md` §3.4–§3.5 and §4.4
(the literal union bound of GHM 3.15 is false for r > 1/3: finding S3-F1; the adopted repair is the *pair-free*
route, AUTO-16), and the graph nodes (their fields are the target statements, with the constants corrected by the
slice-E and global reviews): `ghm15:lem3.14`, `ghm15:lem3.14#*`, `ghm15:lem3.15`, `ghm15:lem3.15#route-pairfree`,
`ghm15:lem3.15#pairfree-*`, `ghm15:lem3.15#net`, `ghm15:lem3.15#interpolate`, `lem:2.3`, `lem:2.3#as-from-prob` in
`DEPGRAPH.md`. Constants of the pair-free route: same-scale term at net pairs with threshold `(1/2)√(10r) log δ⁻¹`
(variance ≤ 8); same-centre term `√(10r) log δ⁻¹` (BM tail, exponent 5 > 2/(1−r)); discrete-good event threshold
`2√(10r) log δ⁻¹`; the interpolation step and the slack up to `3√(10r)` absorb the additive constants.

## Inputs already proved (project, `LQGMetricKPZ/Internal/CircleAvg/`)
`LQGMetricKPZ.Internal.circleAvg_modulus_ae`, `circleAvg_modulus_prob`, `ModBound` (GHM Lemma 3.13: for every
`β < 1/2` a random `C` with `|H ε z − H ε' z'| ≤ C (‖z−z'‖ + |ε−ε'|)^β / √ε` on `‖z‖,‖z'‖ ≤ R`,
`ε, ε' ∈ (0,1]`, `ε/ε' ∈ [1/2,2]`), `circleAvg_increment_moment`. Note GHM's `C~(C,R,r)` uses exponent `(1−r)/2`.
Base: `isPreBrownianReal_circleAvg` (`LQGMetric/Field/CircleAvgBridge.lean:156`: `t ↦ H(e^{−t},z) − H(1,z)` is a
pre-Brownian motion), `CircleAvg.map_cInc`, `IsCircleAvgVersion.variance_sub`, Mathlib Gaussian tails
(`gaussianReal`, `ProbabilityTheory.measure_ge_le_exp_mul_mgf` or similar).

## Targets (namespace `LQGMetricKPZ.Internal`; files under `LQGMetricKPZ/Internal/CircleAvg/` with new names
`Lem314*.lean`, `Lem315*.lean`, `Lem23.lean`; do not edit G1's files)
1. GHM Lemma 3.14 as needed by the pair-free route (at least `#same-centre-bm`).
2. GHM Lemma 3.15 (probability form): for `IsWholePlaneGFF h P`, a version `H`, `R > 0`, `r ∈ (0, 1/2)`:
   `P(C_ε(R,r)) → 1` as `ε → 0` with `C_ε` as in the node (use outer measure or prove null-measurability, as G1 did).
3. **Paper Lemma 2.3** (`lem:2.3`, main): for `IsWholePlaneGFF h P` (normalization is irrelevant here: increments)
   and a version `H`: `∀ ρ ∈ (0, 1/2), ∀ᵐ ω ∂P, ∀ R > 0, ∃ δ > 0, ∀ r ∈ (0, δ), ∀ z w, ‖z‖ ≤ R → ‖w‖ ≤ R →
   ‖z − w‖ ≤ 2 r → |H r w ω − H (r ^ (1 − ρ)) z ω| ≤ 3 * √(10 ρ) * Real.log r⁻¹`.
   (`C_ε` decreases in ε, so `P(⋃_ε C_ε) = 1`; take `R ∈ ℕ`. Every bounded X lies in some ball.)

## Rules specific to this packet
- Internal helpers only. Budget ~800–1,500 lines; split files at 1,500 lines. If the constants of the route do not
  close, stop and report the exact inequality that fails — do not change the conclusion's constant `3√(10ρ)`.

## Checks
`export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"; cd ~/lqg-metric-kpz && lake build LQGMetricKPZ.Internal.CircleAvg.<Module>`
(only your modules; no `lake clean`; `df -h ~` first). `#print axioms` for every public theorem via a probe in
`.lake/probes/G2/` (delete each probe by explicit name).

## Hard rules (verbatim)
See `briefs/_hard_rules.md` — they all apply (no sorry/admit/axiom in `LQGMetricKPZ/`, no heartbeat overrides,
drafts only in `.lake/probes/`, no commits, no subagents, namespace `LQGMetricKPZ`, no name clashes, base theorems
only if unconditional — report the unconditional chain you used). Do not edit existing files. Another worker is
writing `LQGMetricKPZ/Internal/Tiling/`: do not touch it.

## Stop condition and handoff
Stop when the targets compile sorry-free with standard axioms, or when blocked (land every finished lemma; report
the exact blocking statement). The route is a suggestion: correct it if wrong. Handoff: files; approach; exact
commands and outputs; axioms; base chain used; anything unproved or uncertain.
