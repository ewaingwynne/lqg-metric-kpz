# AU-2: fresh seal audit of `thm.exists_circleAvgVersion.v1`

Auditor: fresh, refute-first. Read-only except this report. Date 2026-12-09.

## Pin
- Manifest id `thm.exists_circleAvgVersion.v1`, kind theorem, state SEALED, approval_version 1, ref `review/approvals/M1-M2.md`.
- Path `LQGMetricKPZ/Frozen/Anchors/exists_circleAvgVersion.lean`, export `LQGMetricKPZ.exists_circleAvgVersion`.
- Provider module `LQGMetricKPZ.Internal.Anchors.exists_circleAvgVersion`, export `LQGMetricKPZ.Internal.exists_circleAvgVersion`.
- Not a source theorem: AUTO-3 well-posedness lemma (ERRATA.md AUTO-3; paper.txt:L336-L338).
- Surface file `review/plans/M2-surface-draft.lean.txt` sha256 = e54af23f...5354 (recomputed, matches).

## Check 1: Bytes -- PASS
- The statement (docstring, binders, conclusion) was diffed against the approved surface. The only difference is the line ending `:= by` (surface, body `sorry`) versus `:=` followed by the proof block. The proof is `by exact LQGMetricKPZ.Internal.exists_circleAvgVersion P hh`, a one-line assembly between the PROOF markers.
- `tools/check.sh --quick`: "FROZEN-ANCHOR GUARD OK", "ALL CHECKS PASSED".
- One public declaration in the file. Manifest `definition_closure` is empty, which is correct because no project-owned definitions occur in the type.

## Check 2: Semantics -- PASS
Source (reconstructed from paper.txt:L336-L338 and AUTO-3): h_eps(z) is the circle average of the GFF h on dB_eps(z). Thick-point sets need a version of (eps,z) -> h_eps(z) that is continuous in every omega and equals h_eps(z) a.s. at each fixed (eps,z).

Lean objects read:
- `IsCircleAvgVersion h P H` (L2_3Tail.lean:41) has two fields. `cont`: for every omega, `ContinuousOn (p => H p.1 p.2 ω) (Ioi 0 ×ˢ univ)`. `ae_eq`: for all r>0 and all z, `H r z =ᵐ[P] circleAvg (h ω) r z`. This matches the intended notion exactly: pathwise joint continuity on (0,inf) x C, and a.s. equality at each fixed pair. A "version" in the usual stochastic-process sense is exactly this.
- `circleAvg h r z = limUnder atTop (n => Real.circleAverage (x => h (bumpTest n x)) z r)`. It has junk value 0 where the limit does not exist. This does not trivialize the statement: `ae_tendsto_mollAvg` (provider) shows the limit exists a.s. for the GFF part, and `circleAvg_eq_sub_ofCont_add` shows it exists a.s. for h.
- `IsGFFPlusCont h P := Measurable h ∧ ∃ f : Ω → C(C,R), Measurable f ∧ IsWholePlaneGFF (h - ofCont f) P`. `IsWholePlaneGFF` bundles measurability, a Gaussian process, centred, and covariance = logCov. It allows a random additive constant (docstring "any additive constant, possibly random"), which is consistent with the paper's "GFF plus a continuous function" and with AUTO-3 (no normalization imposed).

Triviality attack: can H be chosen without reference to h? No. `ae_eq` pins H(r,z,.) a.e. to `circleAvg (h .) r z`, so H is determined up to a.s. modification at each (r,z), and continuity makes it a.s. unique (AUTO-3 notes the uniqueness lemma). Taking H = 0 fails `ae_eq` since the circle averages are non-degenerate Gaussians. The existential claims a genuine continuous modification, and is not trivially satisfiable. The statement is also not vacuous because the hypothesis `IsGFFPlusCont` is satisfiable (a whole-plane GFF exists in the base, and the anchor `hypotheses_satisfiable` covers joint satisfiability).

Observation, not a defect: `IsCircleAvgVersion` does not assert measurability of H in omega. Downstream (thick-point sets as events) must derive it from continuity plus a.s. equality, or avoid it. This is a property of the base's approved definition and not of this anchor. It is mentioned for the later consumers.

Domain: continuity only on r>0 and the paper uses eps>0 with B_eps(z) inside U = C. This matches. There is no restriction r<=1, which is stronger than needed and so fine.

### Five-bin binder table (theorem)
| # | Binder | Expanded content | Bin | Citation |
|---|---|---|---|---|
| 1 | `Ω : Type` | sample space | TYPING | probability space implicit in the paper |
| 2 | `[MeasurableSpace Ω]` | sigma-algebra | TYPING | same |
| 3 | `P : Measure Ω` | law | TYPING | same |
| 4 | `[IsProbabilityMeasure P]` | P is a probability measure | TYPING | h is a random field in the paper |
| 5 | `{h : Ω → DistC}` | random distribution | SOURCE | paper.txt:L336 "the GFF h" |
| 6a | `hh : IsGFFPlusCont h P`, conjunct `Measurable h` | h is a measurable random distribution | TYPING | random-variable convention for h |
| 6b | `hh`, `Measurable f` | f is a measurable random continuous function | SOURCE | "GFF plus a continuous function" (AUTO-3 target) |
| 6c | `hh`, `IsWholePlaneGFF (h - ofCont f) P`: measurable, Gaussian, centred, covariance logCov | h - f is a whole-plane GFF | SOURCE | paper.txt:L336-L338 (GFF) |
| 6d | `∃ f` witness in `IsGFFPlusCont` | decomposition h = g + f | SOURCE | same |

Counts: SOURCE 4 (rows 5, 6b, 6c, 6d), STANDING 0, TYPING 5 (rows 1-4, 6a), RULED 0, EXCESS 0. There are no closure, result, or estimate premises and no hidden bundles. `IsGFFPlusCont` expands to exactly the premises above. Conclusion: an existential over H of the two-field Prop, whose fields are the two properties in the source. Quantifier order is h, then H, which is correct (H may depend on h and P). EXCESS count is 0.

## Check 3: Provider -- PASS
- Construction: `H r z ω = Hg r z ω + Real.circleAverage (f ω) z r`, with Hg from `DFGPS.exists_isCircleAvgVersion` for g = h - ofCont f (applied to `hg`).
- `cont`: `(hHg.cont ω).add (continuous_circleAverage_radius_centre (f ω)).continuousOn`. The lemma `continuous_circleAverage_radius_centre` is proved by `continuous_parametric_intervalIntegral_of_continuous'`, with the integrand continuous by `fun_prop`; it has no hypothesis. Correct: the classical circle average of a continuous function is jointly continuous in (r,z), including r in all of R.
- `ae_eq`: for r>0, `hHg.ae_eq r hr z` gives Hg r z = circleAvg g r z a.s. `CircleAvg.ae_tendsto_mollAvg hg z hr` gives a.s. existence of the mollified limit for g. `CircleAvg.circleAvg_eq_sub_ofCont_add ha` then gives `circleAvg g' r z = circleAvg (g' - ofCont f) r z + avg f`, where g' = h ω. The `.2` rewrite yields the goal. The mathematics is correct: h = g + f and the mollified averages split additively, with the classical average of f as the continuous limit.
- Unconditional base lemmas (hard rule 13): `DFGPS.exists_isCircleAvgVersion (hh : IsWholePlaneGFF h P)`, `CircleAvg.ae_tendsto_mollAvg (hh : IsWholePlaneGFF h P) z hr`, and `CircleAvg.circleAvg_eq_sub_ofCont_add` (hypothesis `ha` is a concrete Tendsto, supplied from the a.s. event) have only the whole-plane-GFF hypothesis, which the provider supplies from `hh`. No open Prop-node hypotheses. The underlying `exists_continuous_version_circleAvg` (CircleAvgKolm.lean:173) takes only `IsWholePlaneGFF`.
- Axiom closure of provider theorems (below) shows no `sorryAx`, so the whole base closure used is proved.

## Check 4: Axioms -- PASS
- `python3 -I tools/leanprobe.py axioms LQGMetricKPZ.Frozen.Anchors.exists_circleAvgVersion LQGMetricKPZ.exists_circleAvgVersion` gives `["propext","Classical.choice","Quot.sound"]`, nonstandard `[]`.
- Provider `LQGMetricKPZ.Internal.exists_circleAvgVersion` and `LQGMetricKPZ.Internal.continuous_circleAverage_radius_centre`: the same three standard axioms.
- `lake build LQGMetricKPZ.Frozen.Anchors.exists_circleAvgVersion`: "Build completed successfully (3597 jobs)" (only a base unused-variable linter warning). This compiles the exact-type export, which serves as the term-level check: the anchor body is literally `exact Internal.exists_circleAvgVersion P hh` at the manifest type.

## Check 5: Quarantine -- PASS
`grep` for `Internal.Anchors.exists_circleAvgVersion` and `Internal.exists_circleAvgVersion` over `*.lean` and `*.json` outside `.lake` finds only: the provider file itself, the frozen anchor, and `frozen-anchor-manifest.json` (provider registration). No other module imports the provider.

## Notes (non-blocking)
- No consumption check by a downstream anchor is required for this audit; the AUTO-3 consumers (thick-point anchors) take H with `IsCircleAvgVersion` as input, so this theorem is the producer for those.
- Measurability of H in omega is not part of `IsCircleAvgVersion` (see Check 2).

## Overall verdict: ACCEPT
No failure found.
