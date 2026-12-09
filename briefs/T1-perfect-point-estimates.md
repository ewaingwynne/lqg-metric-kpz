# Packet T1: perfect-point events and the one- and two-point estimates (GHM15 §4 / HMP10 §3, App. A)

Project `~/lqg-metric-kpz` (read `CLAUDE.md`, `briefs/_hard_rules.md`). This is the probabilistic core of the
thick-point lower bound (PDF (1.11) = GHM15 Thm 4.1), on the critical path. **Read in full**
`review/source-audit/S3.md` §3.4 steps 3–5, §3.6 rows G-A2a, G-A2b, G-A2c, G-A3, G-A4, G-A5, §6 (findings P4, P7, P8,
P10, P11, T4) and §7 (conventions). Sources: GHM15 `source/secondary/1512.01223/tex/brownian_motion_kpz.tex` §4
(around L1340–L1410) and HMP10 `source/secondary/0902.3842/` Lemmas 3.2–3.3, A.3. Graph nodes (target statements):
`ghm15:def-perfect`, `hmp10:lemA.3`, `hmp10:lemA.3#*` (incl. `#alpha-zero`), `ghm15:lem4.5`, `ghm15:lem4.5#*`,
`hmp10:lem3.3`, `hmp10:lem3.3#annulus-indep`, `ghm15:lem4.6`, `ghm15:lem4.6#distance-form` in `DEPGRAPH.md`.

## Setting and inputs
Whole-plane GFF `h` (`IsWholePlaneGFF h P`, probability `P`) with a version `H` (`DFGPS.IsCircleAvgVersion h P H`).
Scales `ε_j = 1/j!`. `B^z_t := H(e^{−t}, z) − H(1, z)` is a pre-Brownian motion with continuous paths: base
`CircleAvg.isPreBrownianReal_circleAvg` (`LQGMetric/Field/CircleAvgBridge.lean:156`). Covariance of circle-average
increments: base `covariance_cInc`, `incCov`, `CircleAvg.map_cInc`, `IsGaussianProcess.indepFun_of_covariance_eq_zero`,
`CircleAvgIndep.indepFun_circleAvg_restrict` (`Field/CircleAvgIndep2.lean:156`). Brownian tube / Girsanov
candidates listed in S3 G-A2b (measure any import closure with `python3 -I tools/closure/clos.py <Module>`; if a needed
lemma sits in a heavy module, re-prove it — do not copy base code without telling me in the handoff).
Mathlib: `Mathlib/Probability/BrownianMotion/`, Gaussian measures.
Project (already proved; reuse, do not edit): `LQGMetricKPZ/Internal/CircleAvg/` (moments, BM tails `Lem314.lean`).

## Targets (namespace `LQGMetricKPZ.Internal`; files under `LQGMetricKPZ/Internal/Thick/`)
1. `def-perfect`: the events `E_{z,j}`, `F_{z,n+1}`, `E^n(z)` exactly as S3 §3.4 step 3 (measurable: sup over
   rationals by continuity of `H`), stated for general `α ∈ ℝ`; and the squares `S_n(z)` / grid `𝒟_n` as needed
   (half-open squares for the measures ν_n later, closed for `𝒫`: S3 P4 — define both).
2. **Tube lemma** (HMP A.3) for `μ > 0`, `T ≥ 1`, and the α = 0 bound (`#alpha-zero`); the cone event
   `P(F_{z,n+1}) ≥ c > 0` uniform in `n, z` (G-A2c).
3. **One-point** (GHM Lemma 4.5): `P(E^n(z)) ≥ ε_n^{α²/2 + o_n(1)}` uniformly in `z`, for `α ∈ [0, 2]` (state the
   `o_n(1)` as an explicit `∀ η > 0, ∃ N, ∀ n ≥ N, ∀ z` bound; α < 0 is handled later by `h ↦ −h`).
4. **Annulus independence** (G-A3): the covariance-zero lemma for separated annuli and joint independence of the three
   families of S3 §3.4 step 5.
5. **Two-point** (GHM Lemma 4.6 / HMP 3.3) in the distance form `#distance-form`:
   `P(E^n(z) ∩ E^n(w)) ≤ |z − w|^{−α²/2 − η} P(E^n(z)) P(E^n(w))` for `|z−w|` small depending on `η`, uniformly in `n`
   and in `z, w ∈ [0,1]²` (`|z − w| ≥ ε_n` or as the source states; read S3 P10).
These are internal; no frozen file is touched.

## Rules specific to this packet
- Budget ~1,500–2,500 lines; split files at 1,500 lines (aim for ≤ 400 per file).
- Land pieces in dependency order (1, 2, 4, 3, 5). If the budget runs out, stop after a complete piece and report.
- If a source estimate is false as stated, stop that piece and report the counterexample.

## Checks
`export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"; cd ~/lqg-metric-kpz && lake build LQGMetricKPZ.Internal.Thick.<Module>`
(no `lake clean`; `df -h ~` first — disk is shared). `#print axioms` for every public theorem via a probe in
`.lake/probes/T1/` (delete each probe by explicit name).

## Hard rules (verbatim)
See `briefs/_hard_rules.md` — they all apply (no sorry/admit/axiom in `LQGMetricKPZ/`, no heartbeat overrides,
drafts only in `.lake/probes/`, no commits, no subagents, namespace `LQGMetricKPZ`, no name clashes, base theorems
only if unconditional — report the unconditional chain you used). Do not edit existing files. Another worker is
writing `LQGMetricKPZ/Internal/WorstCase/` and the providers `thm_1_8_euclid` / `thm_1_8_quantum`: do not touch them.

## Stop condition and handoff
Stop when the targets compile sorry-free with standard axioms, or when blocked (land every finished lemma; report
the exact blocking statement). The route is a suggestion: correct it if wrong. Handoff: files; approach; exact
commands and outputs; axioms; base chain used; anything unproved or uncertain.
