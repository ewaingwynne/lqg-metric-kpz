# M0 survey S-A — base API map (read-only)

Project: Lean formalization of Gwynne–Pfeffer, *KPZ formulas for the LQG metric* (arXiv:1905.11790),
in `~/lqg-metric-kpz`. Read `CLAUDE.md` and `PLAN.md` first (especially PLAN §2, §3, §5, §6).
The paper: `source/arxiv-src/metric-kpz-final.tex`. Cited inputs: `source/secondary/1905.00380/tex/`
(DFGPS), `source/secondary/1512.01223/tex/` (GHM15), `source/secondary/0902.3842/tex/` (HMP10).

Base library (read-only): `.lake/packages/lean-formalizations` (leobon12/lean-formalizations @ d9e0f7d),
mainly `LQGMetric/` and `QuantumZipper/`. It is being compiled in the background right now, so do
NOT run `lake build`, and do not write Lean probes that import `LQGMetric.*` (the oleans are not ready).
Work by reading source (grep/sed). Ruling R1: whole-plane setting only.

## Goal

Write `review/M0-survey-base-api.md`: for every object and cited input this paper needs, the exact
base declaration(s) (fully qualified name, file, full signature copied verbatim), and whether it is
**unconditional**. A base theorem whose hypotheses include open `Prop` nodes (e.g. `(h31 : Prop3_1)`,
`(hS : DFGPSScaling)`) counts as unconditional only if you exhibit the named base terms that discharge
every such hypothesis (trace them, e.g. through `LQGMetric/Assembly/MainReducedS.lean`,
`MainOpen*.lean`, `MainFinal.lean`). Give the discharge chain explicitly.

## Items

A. Statement layer: `DistC`, `circleAvg`, `IsWholePlaneGFF`, `IsNormalizedWPGFF`, `IsGFFPlusCont`,
   `affineComp`, `addFun`, `addConst`, `ContMetric` (+ `Space`, `pt`, `internal`, `len`, `IsLength`),
   `weylScale`, `IsStrongLQGMetric`, `IsWeakLQGMetric`, `TightAcrossScales`, `xiGamma`, `dGamma`,
   `chiDZZ`, `Q`, `Theorem12`, `theorem12_proved`, `main_result` (and GFF existence).
B. Parameter facts: proved lemmas giving `2 < dGamma γ` (or other bounds), positivity of `xiGamma`,
   `2 < Q γ`, that `chiDZZ γ` is the genuine exponent (not the junk branch) for γ ∈ (0,2).
C. Strong ⇒ weak: the base theorem that a strong γ-LQG metric is a weak one, and with which scaling
   constants `c` (we need c_r = r^{ξQ}); `scaleFac` and its definition.
D. DFGPS inputs, each with paper locator (DFGPS TeX line) and base statement:
   Prop 3.1 (two-set distance), Prop 3.9 (moment of internal diameter), Prop 3.10, Lemma 3.19
   (dyadic square diameters, our Lemma 4.1), Lemma 3.21 (distance from S to ∂B_{|S|}(S), our Lemma 4.3),
   Theorem 1.7 (local bi-Hölder continuity with exponents < ξ(Q−2) and < ξ⁻¹(Q+2)⁻¹; check the
   numbering in the TeX). Also `DFGPSScaling` and how it is discharged.
E. GFF / circle averages (W1 is critical): is `(z, r) ↦ circleAvg (h ω) r z` proved to be a.s.
   jointly continuous (or is there a continuous modification, and how is it related to `circleAvg`)?
   Base results for: law of `circleAvg h r z` (Gaussian, variance `log(1/r)`-type for normalized h);
   independence of `h_r(z)` from `(h − h_r(z))|_{B_r(z)}`; translation invariance modulo additive
   constant; the Markov property (`Field/MarkovFinal`); Kolmogorov/Hölder modulus of the circle-average
   process (HMP Prop 2.1 / GHM Lemma 3.13 analogue); Gaussian tail bounds.
F. Metric API: Weyl scaling by a constant (`D_{h+c} = e^{ξc} D_h`), locality as a measurable function
   of `restrictTo`, internal diameters (`internalDiam`), `setDistIn`, geodesics / rectifiable paths
   (does the base define D_h-geodesics? e.g. `Papers/MQ`), the relation between `D.internal` and
   `D` on small balls.
G. Anything already about Hausdorff dimension, thick points, or KPZ in `LQGMetric`/`QuantumZipper`.

For each item: FOUND (name, file:line, signature, unconditional? + chain) / PARTIAL / MISSING, and a
one-line note on how our paper would use it. End with a list of gaps we must build ourselves, ranked
by size.

## Rules

Read-only: do not edit any file except `review/M0-survey-base-api.md`. Hard rules (verbatim):
see `briefs/_hard_rules.md` — they apply. Do not spawn subagents. Use the full budget; do not stop
early; if the file gets long, keep going (it is a reference document). Report when done: the path and
a 15-line summary of the most important findings (especially W1 and the DFGPS inputs).
