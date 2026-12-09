# Packet C1: Corollaries 1.10 (three anchors) and 1.11, and the parameter fact 2 < d_γ

Project `~/lqg-metric-kpz` (read `CLAUDE.md`, `briefs/_hard_rules.md`). Source: paper Cor 1.10 and Cor 1.11
(`source/paper.txt` around L490–L530; TeX around L500–L530). Rulings: `ERRATA.md` R3 (conditional √(8/3) versions),
R7 (closed ball for Cor 1.11), R5, AUTO-6. **Read** `review/source-audit/S1.md` §3 (closed forms; D9, G13, G14; the
derivation of `2 < dGamma γ` from `GMXiQBound` and `one_le_dGamma`, checked in `tools/ref/s1_closed_forms.py`) and the
graph nodes `cor:1.10*`, `cor:1.11*`, `eq:1.15#h-monotone`, `par:gamma-facts`, `par:sqrt83-values` in `DEPGRAPH.md`.

## Frozen targets (read-only; DRAFT_SORRY — do not import them) and their providers (empty stubs you own)
- `LQGMetricKPZ/Frozen/Anchors/cor_1_10_rectifiable.lean` → provider `LQGMetricKPZ/Internal/Anchors/cor_1_10_rectifiable.lean`
- `cor_1_10_geodesic` → `Internal/Anchors/cor_1_10_geodesic.lean`
- `cor_1_10_sqrt83_of_dGamma` → `Internal/Anchors/cor_1_10_sqrt83_of_dGamma.lean`
- `cor_1_11_of_dGamma` → `Internal/Anchors/cor_1_11_of_dGamma.lean`
Each provider: `theorem LQGMetricKPZ.Internal.<name>` with **exactly** the binders and conclusion of the frozen
`LQGMetricKPZ.<name>` (copy byte-for-byte except name/namespace; keep the stub's header docstring).

## Inputs
- **Sealed, audited anchor you may import:** `LQGMetricKPZ.thm_1_8_euclid`
  (`LQGMetricKPZ.Frozen.Anchors.thm_1_8_euclid`): (1.15).
- Base: `gmXiQBound_holds` / `GMXiQBound`, `DG.one_le_dGamma`, `chiLeTwo`, `DG.xiGamma_pos`, `DG.xiGamma_mul_Q`,
  `Q_gt_two` (see S1 §8 table for locations); `ContMetric.len` = `MetricGeometry.curveLength`.
- Project: `LQGMetricKPZ.dimQ` (`dimQ D X = dimH (D.pt '' X)`), `LQGMetricKPZ/Internal/BaseInputs.lean`.

## Steps
1. `two_lt_dGamma : 0 < γ → γ < 2 → 2 < dGamma γ` (S1 D9), hence `ξQ < 2`, so `1 < 2/(ξQ)` and `2 < 2/(ξQ)` at
   γ = √(8/3) under `dGamma = 4` (ξ = 1/√6, Q = 5/√6, ξQ = 5/6).
2. `eq:1.15#h-monotone`: `h(s) = ξ s (Q − ξ s + √(4 − 2Qξ s + ξ² s²))` is monotone on `[0, 2/(ξQ)]`.
3. `cor:1.10#rect-dim` (S1-G13): a curve `η` on `[a,b]` with `ContinuousOn (D.pt ∘ η) (Icc a b)` and finite
   `D.len η a b` has `dimH (D.pt '' (η '' Icc a b)) ≤ 1` (arc-length reparametrization is 1-Lipschitz onto the image;
   or cover by `n` pieces of length `len/n`, so `μH[1] ≤ len`). Use the base `curveLength` API.
4. Geodesic ⇒ rectifiable: `len = ofReal (D (η a, η b)) ≠ ⊤`.
5. Assemble Cor 1.10 from (1.15) + 1 + 2 + 3 (for every curve simultaneously on the a.s. event of `thm_1_8_euclid`,
   with `X = η '' Icc a b` Borel since compact: `cor:1.10#image-borel`), then the √(8/3) value
   `h(1) = (4 + √15)/6`, and Cor 1.11: on the frontier, `dimQ ≤ 2 < 12/5`, so `dimH ≤ h(2) = (3 + 2√2)/3`
   (`cor:1.11#arith`; the frontier is closed hence Borel).

## Rules
- Budget ~600–1,200 lines; split at 1,500. Do not add hypotheses to the providers.

## Checks
`export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"; cd ~/lqg-metric-kpz && lake build LQGMetricKPZ.Internal.Anchors.<name>`
for the four providers (no `lake clean`; `df -h ~` first). `#print axioms` for each via a probe in `.lake/probes/C1/`
(delete each probe by explicit name). New names checked with `python3 -I tools/name_clash.py`.

## Hard rules (verbatim)
See `briefs/_hard_rules.md` — they all apply (no sorry/admit/axiom in any file under `LQGMetricKPZ/` **at any time** —
drafts with `sorry` live only in `.lake/probes/C1/`; no heartbeat overrides; no commits; no subagents; namespace
`LQGMetricKPZ`; no name clashes; base theorems only if unconditional). Put helper lemmas in new files under
`LQGMetricKPZ/Internal/Cor/`. Do not edit existing files other than the four provider stubs. Another worker is writing
`LQGMetricKPZ/Internal/Thick/`: do not touch it.

## Handoff
Files; approach; exact commands and outputs; axioms; base chain used; anything unproved or uncertain.
