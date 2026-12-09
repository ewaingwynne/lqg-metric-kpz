# AU-5: seal audit of Cor 1.10 (three anchors) and Cor 1.11

Auditor: fresh, refute-first (lean-statement-audit). Read-only apart from this report. Probe `.lake/probes/AU5/` created and deleted.

## Pinned identity
Manifest ids `thm.cor_1_10_{rectifiable,geodesic,sqrt83_of_dGamma}.v1`, `thm.cor_1_11_of_dGamma.v1`, all `SEALED`, approval ref `review/approvals/M1-M2.md`
(surface sha256 e54af23f... verified equal to the file on disk). Exports `LQGMetricKPZ.<name>`, providers `LQGMetricKPZ.Internal.<name>`.

## Mathematics (independent reconstruction)
- Cor 1.10 (paper.txt:L490-L496): a.s., every D_h-geodesic / D_h-rectifiable path has Euclidean dimH <= xi(Q - xi + sqrt(xi^2 - 2Q xi + 4)). Proof: D_h-dimension of a rectifiable curve is <= 1, then (1.15) with h(1).
- Value at gamma = sqrt(8/3), d = 4: xi = 1/sqrt6, bound (4+sqrt15)/6 ~ 1.31216 (paper.txt:L503-L506). Numerically checked: 1.31216.
- Cor 1.11 (R3, R7): gamma = sqrt(8/3), z, s > 0; a.s. every complementary component C of the closed ball {D(z,.) <= s} has dimH(frontier C) <= (3+2 sqrt2)/3 ~ 1.9428 (checked), given quantum dim of frontier <= 2 (replaces Bet15/MS15/LG19).

## Check 1: bytes (all four PASS)
The statement text (docstring through `:=`) of each anchor is byte-identical to the corresponding block of the approved draft (script comparison: True x4). Only the proof body is changed
(`by exact LQGMetricKPZ.Internal.<name> ...`, a one-line assembly). `tools/check.sh --quick`: FROZEN-ANCHOR GUARD OK, ALL CHECKS PASSED. Anchors build (`lake build` x4 succeeded, only unused-variable lint notes).
Transient exact-type `example`s whose body is the exact frozen export compiled for all four (including the composition for the conditional ones with `hd` supplied as a hypothesis).

## Check 2: statement vs source and rulings

Binder tables (bins: S=SOURCE, T=TYPING, R=RULED, E=EXCESS).

Cor 1.10 rectifiable / geodesic (identical binders except last curve hypothesis):
| Binder | Bin | Citation |
|---|---|---|
| gamma, hgamma0 : 0<gamma, hgamma2 : gamma<2 | S | gamma in (0,2) (setting), R1 |
| D : DistC -> ContMetric, hD : IsStrongLQGMetric gamma D | S | strong LQG metric, R1 |
| Omega, [MeasurableSpace], P, [IsProbabilityMeasure] | T | probability space |
| h, hh : IsGFFPlusCont h P | S | h = GFF + continuous, R1 |
| a b, a <= b | T | interval [a,b] |
| eta : R -> C, ContinuousOn ((D (h w)).pt o eta) (Icc a b) | S/T | "path"; D-continuity, AUTO-14 (equivalent to Euclidean for a continuous metric; provider `continuousOn_of_D` proves the direction used) |
| len eta a b != top (rect.) / len = ofReal D(eta a, eta b) (geod.) | S | rectifiable / geodesic (AUTO-6) |
Counts: S 7 (incl. curve hyps), T 3-4, R 0 (R1 only for setting), E 0.

Cor 1.10 sqrt83: same as rectifiable with gamma := sqrt(8/3) (no gamma binders: 0<gamma<2 proved in provider), plus `hd : dGamma (sqrt(8/3)) = 4` : R (R3). Counts S 5, T 4, R 1, E 0.

Cor 1.11: `hd` R (R3); `hD`, `hh`, P, Omega as above (S/T); `z : C` S; `s`, `hs : 0<s` S; `w`, `w in {u | s < D(z,u)}` T (component base point, matches "each complementary component"); `dimQ (D (h w)) (frontier C) <= 2` R (R3, quantum dimension replaces Bet15). Counts S 5, T 4, R 2, E 0.

Findings:
- Exponent: xi(Q - xi + sqrt(xi^2 - 2Q xi + 4)) matches (1.17) exactly (tex:L500-L508, reordered inside radicand only). Radicand is positive (>= xi^2 > 0) for gamma in (0,2) since xi Q < 2 (provider `xiGamma_mul_Q_lt_two`), so `Real.sqrt` never clamps. For gamma = sqrt(8/3): radicand = 5/2, 4 - ... at s=2 = 4/3; the closed forms (4+sqrt15)/6 and (3+2sqrt2)/3 are proved from `hd` (`hfun_one_sqrt83`, `hfun_two_sqrt83`) and match the paper's stated numerics.
- Curves: image `eta '' Icc a b`; `len` is the base `MetricGeometry.curveLength (D.pt o eta) a b` (D-length). The geodesic hypothesis len = D(eta a, eta b) is the standard metric-geodesic condition (finite, subsumed by rectifiable; the provider derives finiteness). Non-injective/non-constant-speed parametrizations are allowed: strictly more general than "geodesic", which is harmless (stronger result, same conclusion); a=b trivial case consistent.
- Cor 1.11 set `{u | s < D(z,u)}` is the complement of the closed ball (R7); `connectedComponentIn` of it at w (w in set so component nonempty), `frontier` in C. Closed vs open ball differs from "ball of radius s" prose but is R7-ruled. Not vacuous: components with empty frontier have dimQ = 0 <= 2; the hypothesis is per component as R3 requires.
- Non-vacuity of `hd`: `dGamma (sqrt(8/3)) = 4` is a true literature fact (d_{sqrt(8/3)} = 4, paper.txt:L503) but not provable in this project (R3 intends exactly this); anchors are honest conditional versions with distinct names. Not smuggled: it is a binder visible in the type. Verdict on vacuity: not vacuous (no contradictory/never-satisfiable hypotheses; hd is satisfiable in the true model).
- No hypothesis quantifies a negative radicand or an empty-range junk branch; `Q`, `xiGamma`, `dGamma` are base objects (rule 13), not redefined. `dimQ` (`Frozen/Defs/DimQ.lean`) = `dimH (D.pt '' X)`, a literal definition matching tex:L360-L366 (hash recorded in manifest `definition_closure`).

Verdict Check 2: PASS x4.

## Check 3: provider
- `two_lt_dGamma` (Cor/Params.lean): from `gmXiQBound'` (built from base DG theorems with `DG.dzzInputsDGForm` etc., unconditional: `#print axioms` standard only) and `DG.one_le_dGamma`; algebra checked (2d^2 - (4+g^2)d + g^2 > 0, d >= 1 => d > 2). Correct, unconditional.
- `hfun_mono` / `hfun_u_mono`: h(s) = 2 - (u - R(u))^2/2 monotone on [0, 2/(xi Q)], proved by explicit inequalities; used only for s <= t <= 2/(xi Q) with t < 2/(xi Q); fine.
- `dimQ_image_le_one`: arc-length reparametrization (`lengthParam`, 1-Lipschitz on [0,L]), dimH(Icc 0 L) <= 1. Correct; requires only a <= b, D-continuity, finite length. `measurableSet_image_Icc` obtains Borel image from compactness (via `continuousOn_of_D`, using `euclidean_of_small`).
- Consumption: `Cor.cor_1_10_core` and `cor_1_11_core` call `LQGMetricKPZ.thm_1_8_euclid` (sealed; axioms standard) with `filter_upwards`; `dimH_le_hfun` uses both conjuncts' first branch, handling t < 2/(xi Q): 1 < 2/(xiQ) by `one_lt_two_div`; at sqrt83, 2 < 2/(5/6) = 12/5. For Cor 1.11 the Borel hypothesis is discharged by `isClosed_frontier.measurableSet`.
- No hidden hypotheses: provider theorem types equal anchor types; no sorry/axiom/native_decide in `Internal/Cor` or the four providers (grep). Base inputs unconditional (every base input is a named theorem with clean axiom closure, rule 13).

Verdict Check 3: PASS x4.

## Check 4: axioms
`python3 -I tools/leanprobe.py axioms LQGMetricKPZ.Frozen.Anchors.<n> LQGMetricKPZ.<n>` for each of the four: `[propext, Classical.choice, Quot.sound]`, nonstandard `[]`.
Also clean: `thm_1_8_euclid`, `Internal.Cor.two_lt_dGamma`, `Internal.Cor.hfun_mono`.

## Check 5: quarantine
Only each anchor imports its provider `Internal.Anchors.<n>` (grep over `LQGMetricKPZ`: the four anchors and the four providers/Cor files only). `Internal/Cor/*` imports only the sealed `thm_1_8_euclid` anchor, `Frozen/Defs/DimQ`, and base/internal helpers. PASS x4.

## Verdicts
- thm.cor_1_10_rectifiable.v1: ACCEPT
- thm.cor_1_10_geodesic.v1: ACCEPT
- thm.cor_1_10_sqrt83_of_dGamma.v1: ACCEPT (conditional on R3 `hd`, as ruled)
- thm.cor_1_11_of_dGamma.v1: ACCEPT (conditional on R3 `hd` and dimQ <= 2, closed ball per R7)

Overall: ACCEPT. No failures.
