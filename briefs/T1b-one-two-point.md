# Packet T1b: one-point and two-point estimates for perfect points (finish of T1)

Project `~/lqg-metric-kpz` (read `CLAUDE.md`, `briefs/_hard_rules.md`). Continuation of packet T1
(`briefs/T1-perfect-point-estimates.md` — read it: targets 3, 4 (joint part), 5 remain). **Read**
`review/source-audit/S3.md` §3.4 steps 3–5, §3.6 rows G-A3, G-A4, G-A5, §6 (P7, P8, P10, P11, T4).
Graph nodes: `ghm15:lem4.5`, `ghm15:lem4.5#*`, `hmp10:lem3.3`, `hmp10:lem3.3#annulus-indep`, `ghm15:lem4.6`,
`ghm15:lem4.6#distance-form` in `DEPGRAPH.md`.

## Already landed (commit c15647a; read, reuse, do not edit) — `LQGMetricKPZ/Internal/Thick/`
- `Defs.lean`: `perfEps n = 1/n!`, `perfE H α z j`, `perfF H z j`, `perfEn H α n z`, squares `perfSqC`/`perfSqH`,
  `perfGrid`, `perfD`, `perfDstar`, `perfectPts`, `perfEps_log_diff`.
- `BMBasic.lean` (`CtsBM`, `exists_ctsBM_of_cont`, `.shift/.scale/.neg`), `BMEvents.lean` (`bmEv`, `ratSet`,
  `CtsBM.prob_bmEv_eq`), `BMTube.lean` (`CtsBM.tube_lemma` = HMP A.3, `CtsBM.tube_alpha_zero`), `BMCone.lean`
  (`coneEv`, `CtsBM.cone_lemma`), `Blocks.lean` (`gauss_blocks_iIndepFun`, `gauss_blocks_meas_biInter`: block events of a
  Gaussian family with zero cross-covariances are independent), `CovZero.lean` (`incCov_annuli_zero`: increment
  covariance vanishes for nested or separated annuli).
- Base: `CircleAvg.isPreBrownianReal_circleAvg`, `isGaussianProcess_incProc` / `covariance_cInc` / `CircleAvg.map_cInc`,
  `DFGPS.IsCircleAvgVersion.sub_ae_eq`. Project: `LQGMetricKPZ/Internal/CircleAvg/` (moments, tails).

## Remaining targets (namespace `LQGMetricKPZ.Internal`; new files under `LQGMetricKPZ/Internal/Thick/`)
1. **Event matching:** for a version `H` and centre `z`, `X_t := H(e^{−t}, z) − H(1, z)` gives a `CtsBM` (via
   `exists_ctsBM_of_cont` and continuity of `H`), and `perfE H α z j`, `perfF H z j` equal (a.s. or exactly) `bmEv`/
   `coneEv` events of the shifted/scaled BM on the time interval `[log j!, log (j+1)!]`.
2. **Joint independence of field blocks:** for families of increments `H(ε,z) − H(ε',z)` over separated annuli,
   `P(⋂ k, block k) = ∏ P(block k)` (combine `isGaussianProcess_incProc`, `covariance_cInc`, `incCov_annuli_zero`,
   `gauss_blocks_meas_biInter`, the a.e. link from `H` to `cInc` at rational radii, and continuity in the radius).
3. **One-point** (GHM Lemma 4.5): `∀ η > 0, ∃ N, ∀ n ≥ N, ∀ z, ∀ α ∈ [0, 2], ofReal (perfEps n ^ (α²/2 + η)) ≤
   P (perfEn H α n z)` (uniformity in α on compacts is a bonus; per α is enough if easier — say which).
4. **Two-point, distance form** (GHM 4.6 / HMP 3.3, S3 step 5): `∀ η > 0, ∃ δ > 0, ∀ n, ∀ z w ∈ [0,1]²` (grid
   points of level n, `z ≠ w`, `‖z − w‖ < δ`, `‖z−w‖ ≥ ε_n` or as S3 states):
   `P(perfEn … z ∩ perfEn … w) ≤ ofReal (‖z − w‖ ^ (−α²/2 − η)) * P(perfEn … z) * P(perfEn … w)`.
Internal; no frozen file is touched.

## Rules
- Budget ~1,200–2,000 lines; ≤ 400 lines per file. Land in order 1, 2, 3, 4; if the budget runs out, stop after a
  complete piece and report.
- If a source estimate is false as stated, stop that piece and report the counterexample.

## Checks
`export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"; cd ~/lqg-metric-kpz && lake build LQGMetricKPZ.Internal.Thick.<Module>`
(no `lake clean`; `df -h ~` first). `#print axioms` for every public theorem via a probe in `.lake/probes/T1b/`
(delete each probe by explicit name). Check new names with `python3 -I tools/name_clash.py`.

## Hard rules (verbatim)
See `briefs/_hard_rules.md` — they all apply (no sorry/admit/axiom in any file under `LQGMetricKPZ/` **at any time** —
drafts with `sorry` live only in `.lake/probes/T1b/`; no heartbeat overrides; no commits; no subagents; namespace
`LQGMetricKPZ`; no name clashes; base theorems only if unconditional). Do not edit existing files. Another worker is
writing `LQGMetricKPZ/Infrastructure/Energy/`: do not touch it.

## Handoff
Files; approach; exact commands and outputs; axioms; base chain used; exact statements of targets 3 and 4; anything
unproved or uncertain.
