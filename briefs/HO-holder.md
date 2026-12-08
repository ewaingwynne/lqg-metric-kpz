# Packet HO: the a.s. local bi-Hölder bounds (positive halves of DFGPS Thm 1.7) and their dimension consequences

Project `~/lqg-metric-kpz` (read `CLAUDE.md`, `briefs/_hard_rules.md`). Route: `review/source-audit/S2.md`
§5.5 (read it in full). Source: DFGPS `source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex`
Thm 1.7 (T:453–460), Prop 3.18 (T:2247–2254). Used by Remark 1.9 (tex:L486–493) and Prop 2.5
(tex:L903–906). Sharpness halves (`lem-no-holder`) are **not** needed.

## Base inputs (dependency `.lake/packages/lean-formalizations`, read-only)

- `LQGMetric.DFGPSProp3_18` (`LQGMetric/Blueprint/DFGPSEstimates.lean:128`) with `PolyHighProbU`
  (line 67). Unconditional instance:
  `DFGPS.dfgpsProp3_18_cited LM.lmLem3_1a dgThm1_5KU_holds dgProp3_21_holds`
  (`LQGMetric/Papers/DFGPS/DFGPSM2Asm2.lean:27`; `LM.lmLem3_1a` in `LQGMetric/Papers/LM/L3_4M6.lean:102`).
  `dgThm1_5KU_holds`, `dgProp3_21_holds`, `dzzInputsDGForm_holds` are one-line wrappers in
  `SmallGammaGeodesics/Core/GMInputs.lean:20–33`. If that module is not importable cheaply, re-create those
  three wrappers in your own file `LQGMetricKPZ/Internal/BaseInputs.lean` under **distinct names**
  (`LQGMetricKPZ.Base.dgThm1_5KU`, `…dgProp3_21`, `…dzzInputsDGForm`, `…dfgpsProp3_18`) by the same terms.
  Measure closures with `python3 -I tools/closure/clos.py <Module>` and import as narrowly as possible.
- `GM.gm_eq1_15 : 0 < γ → IsStrongLQGMetric γ D → IsWeakLQGMetric γ D (fun r => r ^ (xiGamma γ * Q γ))`.
- `IsNormalizedWPGFF h P := IsWholePlaneGFF h P ∧ ∀ᵐ ω ∂P, circleAvg (h ω) 1 0 = 0`.
- Mathlib: `measure_limsup_atTop_eq_zero` (Borel–Cantelli), `HolderOnWith`, `HolderOnWith.dimH_image_le`.
  Note `scaleSet 1 0 K` should reduce to `K` (check the base lemma).

## Targets (namespace `LQGMetricKPZ`; names may vary, report them)

Files: `LQGMetricKPZ/Internal/Holder/Pathwise.lean` (a.s. bounds), `.../Holder/Dimension.lean` (deterministic
dimension consequences); split as needed (≤ 1500 lines each).

```lean
-- (1) a.s. upper Hölder bound, every compact ball, normalized whole-plane GFF
theorem holder_upper_ae {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P)
    {χ : ℝ} (hχ0 : 0 < χ) (hχ : χ < xiGamma γ * (Q γ - 2)) :
    ∀ᵐ ω ∂P, ∀ R : ℝ, 0 < R → ∃ C : ℝ, ∀ u ∈ Metric.closedBall (0 : ℂ) R,
      ∀ v ∈ Metric.closedBall (0 : ℂ) R, (D (h ω)).1 (u, v) ≤ C * ‖u - v‖ ^ χ
-- (2) a.s. lower (inverse-Hölder) bound
theorem holder_lower_ae ... {χ' : ℝ} (hχ' : xiGamma γ * (Q γ + 2) < χ') :
    ∀ᵐ ω ∂P, ∀ R : ℝ, 0 < R → ∃ C : ℝ, ∀ u ∈ Metric.closedBall (0 : ℂ) R,
      ∀ v ∈ Metric.closedBall (0 : ℂ) R, ‖u - v‖ ≤ C * (D (h ω)).1 (u, v) ^ (1 / χ')
-- (3) deterministic: such bounds give the dimension inequalities, for every set X ⊆ ℂ
theorem dimQ_le_of_holder (D : ContMetric) {χ : ℝ} (hχ0 : 0 < χ)
    (H : ∀ R : ℝ, 0 < R → ∃ C : ℝ, ∀ u ∈ closedBall (0:ℂ) R, ∀ v ∈ closedBall (0:ℂ) R,
      D.1 (u, v) ≤ C * ‖u - v‖ ^ χ) (X : Set ℂ) :
    dimH (D.pt '' X) ≤ dimH X / ENNReal.ofReal χ
theorem dimH_le_of_inv_holder (D : ContMetric) {χ' : ℝ} (hχ' : 0 < χ')
    (H : ∀ R : ℝ, 0 < R → ∃ C : ℝ, ∀ u ∈ closedBall (0:ℂ) R, ∀ v ∈ closedBall (0:ℂ) R,
      ‖u - v‖ ≤ C * D.1 (u, v) ^ (1 / χ')) (X : Set ℂ) :
    dimH X / ENNReal.ofReal χ' ≤ dimH (D.pt '' X)
-- (4) the combined a.s. statement for every X with the sharp exponents (pass χ ↑ ξ(Q−2), χ' ↓ ξ(Q+2)
--     along rational/explicit sequences; countable intersection of a.s. events)
theorem holder_dim_bounds_ae (same hypotheses as (1)) :
    ∀ᵐ ω ∂P, ∀ X : Set ℂ,
      dimH X / ENNReal.ofReal (xiGamma γ * (Q γ + 2)) ≤ dimH ((D (h ω)).pt '' X) ∧
      dimH ((D (h ω)).pt '' X) ≤ dimH X / ENNReal.ofReal (xiGamma γ * (Q γ - 2))
```

Also prove (and export) `Q γ - 2 > 0` and `xiGamma γ > 0` facts if you need them (check the base first:
`dGamma`, `xiGamma` positivity lemmas likely exist; grep `xiGamma_pos`, `dGamma_pos`).

## Route (S2 §5.5)

Apply Prop 3.18 with 𝕣 = 1, c_1 = 1^{ξQ} = 1, `circleAvg (h ω) 1 0 = 0` a.s., K = closedBall 0 R (R ∈ ℕ).
Borel–Cantelli along ε_n = ε₀·2^{-n} (or just: the events increase as ε ↓; P(fail at ε_n) ≤ Cε_n^p summable
⇒ a.s. eventually good; one good ε suffices). Then: on K × K, for ‖u−v‖ > ε use boundedness of D (continuous
on compact): C := max(1, M·ε^{-χ}). Lower bound: for ‖u−v‖ ≤ ε directly; for ‖u−v‖ > ε, D(u,v) ≥ δ > 0
on the compact set {(u,v) ∈ K×K : ‖u−v‖ ≥ ε} (D continuous, positive off the diagonal), so
‖u−v‖ ≤ 2R ≤ C·D^{1/χ'} with C := 2R·δ^{-1/χ'}. Dimension: `HolderOnWith` on each closedBall 0 R for the
identity ℂ → D.Space (resp. D.Space → ℂ), `dimH_image_le`, countable union over R ∈ ℕ (`dimH_iUnion`).
Watch the `ENNReal` division conventions (dimH X / ofReal χ with χ > 0).

## Checks
`export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"; cd ~/lqg-metric-kpz && lake build LQGMetricKPZ.Internal.Holder.Dimension`
(only your modules; no `lake clean`). `#print axioms` for each public theorem in a probe under
`.lake/probes/HO/` (delete each probe file by explicit name; wildcard rm is blocked). Check `df -h ~` before
the first build of a large base closure.

## Hard rules (verbatim)
See `briefs/_hard_rules.md` — they all apply (no sorry/admit/axiom in `LQGMetricKPZ/`, no heartbeat
overrides, drafts only in `.lake/probes/`, no commits, no subagents, namespace `LQGMetricKPZ`, no name
clashes, base theorems only if unconditional — report the unconditional chain you used). Do not edit existing files.

## Stop condition and handoff
Stop when all targets compile sorry-free with standard axioms, or when blocked (land every finished lemma;
report the exact blocking statement). The route is a suggestion: correct it if wrong. Use the full budget;
land pieces as you go. Handoff: files; approach; exact commands and outputs; axioms; base chain used;
anything unproved or uncertain.
