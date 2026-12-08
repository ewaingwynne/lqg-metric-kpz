# Packet BC: the paper's ball-content Hausdorff dimension equals Mathlib's `dimH` (AUTO-2)

Project `~/lqg-metric-kpz`. Read `CLAUDE.md` and `briefs/_hard_rules.md` first.

Source: `source/arxiv-src/metric-kpz-final.tex` L360–L366 (also `source/paper.txt:L303-L314`). The Δ-Hausdorff content of a metric space (X, D) is

C^Δ(X, D) := inf { Σ_j r_j^Δ : X is covered by D-balls of radii {r_j} }.

The Hausdorff dimension is defined as inf{Δ > 0 : C^Δ(X, D) = 0}.

All the dimension anchors use Mathlib's `dimH`. This lemma justifies that choice, and it must be proved before any dimension anchor is sealed.

## Targets

Use the namespace `LQGMetricKPZ`. Report the final names you choose.

Files are yours: `LQGMetricKPZ/Infrastructure/BallContent.lean`. Each file may have at most 1500 lines.

```lean
/-- the paper's Δ-Hausdorff content by covers with (open) balls; countable covers, radii in (0,∞) -/
noncomputable def ballContent {X : Type*} [PseudoMetricSpace X] (Δ : ℝ) (A : Set X) : ℝ≥0∞ :=
  ⨅ (c : ℕ → X) (r : ℕ → ℝ) (_ : ∀ j, 0 < r j) (_ : A ⊆ ⋃ j, Metric.ball (c j) (r j)),
    ∑' j, ENNReal.ofReal (r j) ^ Δ

/-- the paper's Hausdorff dimension `inf {Δ > 0 : C^Δ(A) = 0}` -/
noncomputable def ballDim {X : Type*} [PseudoMetricSpace X] (A : Set X) : ℝ≥0∞ :=
  ⨅ (Δ : ℝ) (_ : 0 < Δ) (_ : ballContent Δ A = 0), ENNReal.ofReal Δ

theorem ballContent_eq_zero_iff {X : Type*} [MetricSpace X] {Δ : ℝ} (hΔ : 0 < Δ) (A : Set X) :
    ballContent Δ A = 0 ↔ μH[Δ] A = 0          -- needs a MeasurableSpace/BorelSpace on X; add `[MeasurableSpace X] [BorelSpace X]`

theorem ballDim_eq_dimH {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (A : Set X) :
    ballDim A = dimH A
```

Notes:

- **Empty set.** Check the degenerate case A = ∅. There `ballContent = 0` for every Δ > 0, since you may take radii tending to zero fast. So `ballDim ∅ = 0 = dimH ∅`.
- **Singletons and countable sets.** The same convention gives dimension 0.
- **Finite covers.** The paper's covers are countable families, possibly finite. A finite cover can be padded with balls of tiny radii, so the infimum is unchanged. State whatever form you prove and document it.
- **Ball diameters.** A ball of radius r has diameter at most 2r. A set of diameter d > 0 lies in a ball of radius d around any of its points, and a set of diameter 0 lies in a ball of radius ε, for any ε. So C^Δ = 0 iff the Hausdorff content in the diameter form is 0. That holds iff μH[Δ] = 0: use Mathlib's `hausdorffMeasure`, `mkMetric`, and a standard ε-argument that a zero-content cover has small pieces. `LQGMetricKPZ/Infrastructure/Frostman/HContent.lean` already proves `hausdorffMeasure_eq_zero_of_hContent_eq_zero` and `hContent_le_hausdorffMeasure` for ℂ with diameter covers. Copying that argument or generalizing it is fine; do not edit that file.
- **From zero sets to dimension.** Use `dimH` facts: `hausdorffMeasure_of_lt_dimH` (μH[d] A = ⊤ for d < dimH A, hence ≠ 0) and `hausdorffMeasure_of_dimH_lt` (μH[d] A = 0 for dimH A < d). Infimum manipulation in ℝ≥0∞ then finishes the proof.
- **Instances.** The anchors use `dimH` on `ContMetric.Space` (a `MetricSpace`, which has a `MeasurableSpace` via `borel`?). Check how Mathlib's `dimH` is defined: it uses `borel X` internally, so `dimH` needs no measurable-space instance. Prefer a statement that needs no `[MeasurableSpace X]`. If you must use μH, set `borel X` locally (`letI := borel X; haveI : BorelSpace X := ⟨rfl⟩`).
- **Application to the anchors.** Also prove the corollary for the dimension notions the anchors use:
  `theorem dimQ_eq_ballDim (D : ContMetric) (X : Set ℂ) : dimQ D X = ballDim (D.pt '' X)`.
  `dimQ` will be a frozen definition `LQGMetricKPZ.dimQ D X := dimH (D.pt '' X)`. It is not yet available as a module, so prove the statement with `dimH (D.pt '' X)` written out in place of `dimQ D X`. Add `theorem dimH_eq_ballDim_complex (X : Set ℂ) : dimH X = ballDim X` as well.

## Checks

Build only your own module, and never run `lake clean`:

`export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"; cd ~/lqg-metric-kpz && lake build LQGMetricKPZ.Infrastructure.BallContent`

Run `#print axioms` for each public theorem in a probe under `.lake/probes/BC/`. Delete each probe file by its explicit name, because wildcard `rm` is blocked.

## Hard rules (verbatim)

Every rule in `briefs/_hard_rules.md` applies:

- No sorry/admit/axiom in `LQGMetricKPZ/`.
- No heartbeat overrides.
- Drafts only in `.lake/probes/`.
- No commits.
- No subagents.
- Namespace `LQGMetricKPZ`.
- No name clashes.
- Do not edit existing files.

## Stop condition and handoff

Stop when all targets compile sorry-free with standard axioms, or when you are blocked. If blocked, land every finished lemma and report the exact blocking statement. If the definitions above misstate the source (e.g. the open/closed ball choice or the radius sum), say so and use the faithful form.

Handoff:
- files;
- approach;
- exact commands and outputs;
- axioms;
- anything unproved or uncertain.
