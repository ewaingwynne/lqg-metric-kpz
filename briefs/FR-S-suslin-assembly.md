# Packet FR-S — capacitability (Suslin scheme) and Frostman's lemma for Borel/analytic sets

Project `~/lqg-metric-kpz` (read `CLAUDE.md`, `briefs/_hard_rules.md`). **Design:
`review/plans/frostman-borel-design.md` §4 (capacitability) and §5 (assembly).** Off-frontier
infrastructure: the Borel Frostman lemma is needed by the lower bounds of Thm 1.4/1.5 and by (1.8).

## Existing code to import and reuse (do NOT edit)

- `LQGMetricKPZ/Infrastructure/Frostman/*.lean`:
  - `Compact.lean`: `frostman_compact (hK : IsCompact K) (hd : 0 < d) (hK0 : μH[d] K ≠ 0) : ∃ μ : Measure ℂ, IsFiniteMeasure μ ∧ μ Kᶜ = 0 ∧ μ K ≠ 0 ∧ ∃ C : ℝ≥0, ∀ x r, 0 < r → μ (closedBall x r) ≤ C * ENNReal.ofReal r ^ d`, and `frostman_compact_of_lt_dimH`.
  - `IncreasingSets.lean`: `netContent_iUnion_of_monotone_real (d) (hE : Monotone E) : netContent d (⋃ i, E i) = ⨆ i, netContent d (E i)`. This is the replacement for `Monotone.measure_iUnion` in the sibling's `lusin_step`.
  - `HContent.lean`: `hContent`, `hContent_le_netContent`, `netContent_le_hContent (hd) (k : ℤ × ℤ) (hE : E ⊆ Frostman.dSq 0 k)` with the constant `4 * 8^d`, `hContent_le_hausdorffMeasure`, `hausdorffMeasure_eq_zero_of_hContent_eq_zero`.
  - `HContentCompact.lean`: `hContent_iInter_of_antitone_compact`.
  - `Dyadic.lean`: `Frostman.dSq n k`, the half-open level-`n` squares; level 0 gives the unit squares, which partition ℂ.
- Dependency module **`QuantumZipper.Proofs.Thm18.G4CMeasLusin`**. Import it directly; its closure is that 1 module plus Mathlib. Do not copy it.
  - Namespace `QuantumZipper.Thm18Asm.G4Core`.
  - It provides `lusinCyl`, `lusinBox`, `lusinBox_isCompact`, `lusinCyl_zero`, `lusinCyl_antitone`, `lusinCyl_eq_iUnion`, `lusinCyl_mono_update`, `lusinSeq`, `lusinLim`, `lusinSeq_agree`, and `lusin_iInter_closure_subset (hf : Continuous f) (m) : (⋂ k, closure (f '' lusinCyl k m)) ⊆ f '' lusinBox m`.
  - Use `lusin_step` and `lusin_inner` as templates: they run the same argument with a finite measure where we need `netContent`.
  - Before using the lemma names, read the full file: `.lake/packages/lean-formalizations/QuantumZipper/Proofs/Thm18/G4CMeasLusin.lean`, 238 lines.

## Targets (namespace `LQGMetricKPZ`; report the final names)

```lean
-- §4 capacitability: analytic A inside a unit square with positive net content contains a compact
-- set of positive Hausdorff content
theorem exists_compact_hContent_pos {d : ℝ} (hd : 0 < d) {A : Set ℂ} (hA : MeasureTheory.AnalyticSet A)
    (k : ℤ × ℤ) (hAk : A ⊆ Frostman.dSq 0 k) (hM : netContent d A ≠ 0) :
    ∃ K ⊆ A, IsCompact K ∧ hContent d K ≠ 0

-- inner regularity for μH[d] on analytic sets, in the "nonzero" form
theorem exists_compact_hausdorffMeasure_ne_zero {d : ℝ} (hd : 0 < d) {A : Set ℂ}
    (hA : MeasureTheory.AnalyticSet A) (h : μH[d] A ≠ 0) :
    ∃ K ⊆ A, IsCompact K ∧ μH[d] K ≠ 0

-- §5 Frostman for analytic sets (hence Borel sets, via `MeasurableSet.analyticSet`)
theorem frostman_analytic {d : ℝ} (hd : 0 < d) {A : Set ℂ} (hA : MeasureTheory.AnalyticSet A)
    (h : μH[d] A ≠ 0) :
    ∃ μ : Measure ℂ, IsFiniteMeasure μ ∧ μ Aᶜ = 0 ∧ μ A ≠ 0 ∧
      ∃ C : ℝ≥0, ∀ (x : ℂ) (r : ℝ), 0 < r → μ (closedBall x r) ≤ C * ENNReal.ofReal r ^ d
theorem frostman_borel {d : ℝ} (hd : 0 < d) {A : Set ℂ} (hA : MeasurableSet A) (h : μH[d] A ≠ 0) :
    <same conclusion>
theorem frostman_borel_of_lt_dimH {d : ℝ} (hd : 0 < d) {A : Set ℂ} (hA : MeasurableSet A)
    (hlt : ENNReal.ofReal d < dimH A) : <same conclusion>
```

`μ Aᶜ = 0` is not measurable-set sensitive: the measure is obtained on a compact `K ⊆ A`, so
`μ Aᶜ ≤ μ Kᶜ = 0`.

## Proof sketch (design §4)

1. If `A = ∅` there is nothing to prove. Otherwise use Mathlib's `AnalyticSet` definition to get `A = range f` with `f : (ℕ → ℕ) → ℂ` continuous; check its exact form, e.g. `MeasureTheory.analyticSet_iff_exists_polishSpace_range` or the definition's `∃ f, Continuous f ∧ range f = s` branch.
2. Set `δ := netContent d A / 2`. If `netContent d A = ⊤`, use any finite positive δ below it. Note that `netContent d A ≤ 1`, since A lies in a unit square (`netContent_dSq_le`), so it is finite.
3. Choose the bounds recursively with `lusinSeq` and a choice function `J` from a `netContent` analogue of `lusin_step`, with slack `ε_k = δ/2^(k+1)` (or any summable schedule). This gives `netContent d (f '' lusinCyl k m) ≥ netContent d A − δ` for every `k`, with `m = lusinLim J`. Use `lusinSeq_agree` and `lusinCyl_congr` to pass from stage `k` to the limit `m`.
4. `K := f '' lusinBox m` is compact and `K ⊆ A`. The sets `Kₖ := closure (f '' lusinCyl k m)` are compact: they are closed and contained in `closure (dSq 0 k)`, which is bounded. They are antitone, and `⋂ Kₖ ⊆ K` by `lusin_iInter_closure_subset`.
5. Lower bound: `hContent d Kₖ ≥ hContent d (f '' cyl_k) ≥ netContent d (f '' cyl_k) / (4·8^d) ≥ (netContent d A − δ)/(4·8^d) > 0`. Apply (b) to `f '' cyl_k ⊆ A ⊆ dSq 0 k`. By `hContent_iInter_of_antitone_compact`, `hContent d (⋂ Kₖ) > 0`, and monotonicity gives `hContent d K > 0`.
6. The second target:
   - Write `A = ⋃ k, A ∩ dSq 0 k` over the countable index `ℤ × ℤ`. Countable subadditivity of `μH[d]` gives a `k` with `μH[d] (A ∩ dSq 0 k) ≠ 0`. The set `A ∩ dSq 0 k` is analytic because `dSq 0 k` is Borel; use `AnalyticSet.inter`, or `MeasurableSet.analyticSet` plus intersection lemmas, and check the names.
   - Then `netContent ≠ 0`: if `netContent = 0`, then `hContent = 0` by (a), hence `μH = 0` by (c), a contradiction.
   - Apply step 5. From `hContent d K ≠ 0`, (c) gives `μH[d] K ≠ 0`.
7. The third target follows from the second and `frostman_compact`. The fourth follows from `MeasurableSet.analyticSet`. The fifth follows from `hausdorffMeasure_of_lt_dimH`; mirror the `frostman_compact_of_lt_dimH` proof.

## Files (yours)

- `LQGMetricKPZ/Infrastructure/Frostman/Capacitability.lean`, for §4 and the inner regularity.
- `LQGMetricKPZ/Infrastructure/Frostman/Borel.lean`, for the assembly.
- Split as needed. Each file must stay ≤ 1500 lines; aim for ≤ 600.

## Checks

Run only your own modules, and never run `lake clean`:

`export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"; cd ~/lqg-metric-kpz && lake build LQGMetricKPZ.Infrastructure.Frostman.Borel`

Run `#print axioms` for each public theorem in a probe under `.lake/probes/FR-S/`. Delete each probe file by its explicit name, since wildcard rm is blocked.

## Hard rules (verbatim)

See `briefs/_hard_rules.md`; every rule there applies:

- No sorry, admit or axiom in `LQGMetricKPZ/`.
- No heartbeat overrides.
- Drafts only in `.lake/probes/`.
- No commits.
- No subagents.
- Namespace `LQGMetricKPZ`.
- No name clashes: check against the imported sibling namespace as well.
- Do not edit existing files.

## Stop condition and handoff

Stop when all targets compile sorry-free with standard axioms, or when you are blocked. If blocked, land every finished lemma and report the exact blocking statement.

The design is a suggestion; correct it if it is wrong. Use the full budget, land pieces as you go, and do not stop after one helper.

Handoff:
- files;
- approach;
- exact commands and outputs;
- axioms;
- anything unproved or uncertain.
