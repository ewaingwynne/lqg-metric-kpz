## Common instructions for source audits S1–S4

Project: `~/lqg-metric-kpz` (read `CLAUDE.md`, `PLAN.md` §§1–2 and §5, `ERRATA.md`, and the base API
survey `review/M0-survey-base-api.md`). Paper: `source/arxiv-src/metric-kpz-final.tex` (authoritative for
formulas; cite `tex:Lx`) and `source/paper.txt` (PDF transcript; result NUMBERS follow the PDF: Def 1.1,
Def 1.2, Thm 1.3, Thm 1.4, Thm 1.5, Cor 1.6, Cor 1.7, Thm 1.8, Rem 1.9, Cor 1.10, Cor 1.11, Lemmas 2.1–2.4,
Prop 2.5, Lemmas 2.6–2.7, Lemma 3.1, Lemmas 4.1–4.3; cite `paper.txt:Lx`). Cited inputs (TeX):
DFGPS `source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex`, GHM15
`source/secondary/1512.01223/tex/brownian_motion_kpz.tex`, HMP10 `source/secondary/0902.3842/tex/aop498.tex`.
Rulings: R1 whole plane only (U = ℂ); R2 random independent X via product space, "for a.e. X, a.s. in h";
R3 √(8/3) facts as conditional versions; R4 base library unmodified.

Posture: refute-first. For every definition and numbered statement in your range transcribe hypotheses,
quantifier order, conclusion and constant dependence; check every derivation step that a Lean proof will
need (not just the idea), including all exponent arithmetic. Classify findings: T (typo), P (precision
issue with a unique repair), Q (needs an author/orchestrator reading), F (false as stated — give a
counterexample or a numeric witness), G (gap: a step asserted without proof that a Lean proof must
supply; estimate its size). Every "same as"/"similarly"/"immediate"/"standard" claim is a potential G:
say exactly what has to be proved. Watch especially: "almost surely for every Borel set X" vs "for each
X, almost surely" scopes; where random objects (covers, ε̄, δ) are chosen after ω; boundary cases
(α = 0, ℓ = d_γ, dim = 2, x at thresholds 2 − γ²/2 and 2/(ξQ)); values of ℝ≥0∞-valued dimensions.

Python checks (standard library only; run with `python3 -I`) go in `tools/ref/<name>.py` with a
`selftest` entry point (e.g. to verify the closed-form optimisations numerically over a grid of γ and
dimensions, using d_γ as a free parameter in (2, ∞) subject to the known constraints); report exact
commands and outputs.

Report: `review/source-audit/S<k>.md` — summary counts per class; one entry per finding (locator, quote,
problem, proposed reading/repair, evidence); a section "Lean-relevant conventions" (carriers, a.s. scopes,
measurability needs, degenerate cases the Lean statements must fix); a section "Proposed anchor list" for
your range (which results should be frozen theorem anchors vs graph nodes, with det/random splits); and a
section "Dependencies on other sections and cited inputs" (with locators, and for base-provided inputs
the base name from the survey).

Hard rules: read-only except your report and your `tools/ref/` files. No Lean work, no commits, no
subagents. Use the full budget; do not stop early; if a check is infeasible say so and move on. Stop when
the report is complete; reply with the path and a 15-line summary.
