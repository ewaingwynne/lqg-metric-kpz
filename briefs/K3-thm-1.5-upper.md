# Packet K3: Lemma 2.4 and the upper bound of Theorem 1.5

Project `~/lqg-metric-kpz` (read `CLAUDE.md`, `briefs/_hard_rules.md`). Source: paper §2.2, `source/arxiv-src/`
`metric-kpz-final.tex` L650–L790 (`source/paper.txt` L650–L846). **Read in full** `review/source-audit/S1.md` §5.4,
§5.5 and the findings they cite: **F1** (independence is false off the unit disc under h_1(0) = 0; repair: split
`h_{2r}(z) = (h_{2r}(z) − h_1(z)) + h_1(z)` and bound `sup_{z ∈ B_1(X)} |h_1(z)| ≤ K` on an event of probability
≥ 1 − ε/2), **F2** (variance; fixed by the F1 repair), **P1** (ℓ ranges over `(0, 4d_γ/γ²)`, so the extremal case
X = ℂ, α = γ works), **P4** (blocks `X_n`, ε̄ = 1/n), **P6b** (ζ small so `M < Q`, `0 ∉ [m, M]` for α ≠ 0), **P7**
(Lemma 2.4 instantiation), **P8** (δ(ε) ≤ ε² and small), **T6, T7, T9**, **G1, G2, G10, G11**. Graph nodes (targets):
`lem:2.4*`, `thm:1.5#upper-*`, `thm:1.5#proof-upper`, `red:normalize` in `DEPGRAPH.md`. ERRATA AUTO-3, AUTO-26.

## Target (internal theorem; namespace `LQGMetricKPZ.Internal`; files under `LQGMetricKPZ/Internal/Sec2/Upper*.lean`)
`thm_1_5_upper`: with the binders of the frozen `LQGMetricKPZ.thm_1_5_det` (`LQGMetricKPZ/Frozen/Anchors/`
`thm_1_5_det.lean`, read-only; it is DRAFT_SORRY — do not import it): `0 < γ < 2`, `IsStrongLQGMetric γ D`,
`IsGFFPlusCont h P`, a version `H`, measurable `X`, `α ∈ [−2, 2]`:
`∀ᵐ ω ∂P, dimQ (D (h ω)) (X ∩ thickPts (fun ε z => H ε z ω) α) ≤
   ENNReal.ofReal ((xiGamma γ * (Q γ - α))⁻¹ * max ((dimH X).toReal - α ^ 2 / 2) 0)`.
(The lower bound already exists: Prop 2.5 (sealed, `LQGMetricKPZ.prop_2_5`); the (1.11) input is being proved by
another packet. The orchestrator will combine them into `thm_1_5_det`.)

## Inputs (all landed and sorry-free)
- **Lemma 2.4 / moments.** Base `L319.moment_eps` (`.lake/packages/lean-formalizations/LQGMetric/Papers/DFGPS/`
  `L3_19Fin.lean:37`: general centre, ρ ≤ r); see how `Internal/KPZ/Lem31.lean` (`lem_3_1_internal`, `moment_unit`
  in `Internal/KPZ/Moment.lean`) instantiates it and handles AE-measurability of `internalDiam` (G11). Lemma 2.4 is
  that bound **without** the Gaussian average over `h_{2r}(z)`: `E[(e^{−ξ h_{2r}(z)} internalDiam(B_r(z); B_{2r}(z)))^ℓ]
  ≤ C r^{ξQℓ}` uniformly for z in a compact (P7).
- **Independence (F1 repair).** Base `CircleAvgIndep.indepFun_circleAvg_restrict`
  (`LQGMetric/Field/CircleAvgIndep2.lean:156`) and its use in `Internal/KPZ/Lem31.lean`; `variance_cInc_one`,
  `CircleAvg.map_cInc`; the K1 Gaussian estimates in `Internal/KPZ/Lem31Gauss.lean` (`lintegral_exp_circleAvg_one_le`).
  The sup bound for `h_1(·)` on a compact: continuity of the version (`DFGPS.IsCircleAvgVersion.cont`).
- **Lemma 2.2** (`Internal/Sec2/Lem22.lean`: `lem22`, `Lem23Event`, `mLo`, `mHi`, `tendsto_mLo/mHi`) and the a.s.
  Lemma 2.3 event (`Internal/CircleAvg/Lem23.lean`, `lem23_circleAvg_continuity`).
- **Lemma 2.1** (`Internal/Sec2/Lem21.lean`: `thickBlock`, `inter_thickPts_subset_iUnion`, `dimQ_iUnion_eq`).
- **Reduction** (`Internal/Reduction/Thick.lean`: `exists_normalized_version`, `thickPts_congr_of_bounded_diff`).
- **Covering / Borel–Cantelli template.** `Internal/KPZ/Thm14Lower.lean` (`ae_dimQ_le_of_bounded`) proves
  `dimQ Y ≤ ℓ` a.s. from Euclidean covers with `Σ s_j^x` small and a moment bound, via Markov and Borel–Cantelli
  (`Internal/KPZ/LowerCover.lean`: `exists_ball_cover_centres`, `dimH_le_of_covers`). The upper bound of Thm 1.5 is
  the same argument with the moment replaced by the product (2.12)–(2.15) restricted to covering balls meeting the
  thick block. Reuse that structure; do not edit those files.
- Real arithmetic: `Internal/KPZ/LowerReal.lean` (`kpzF`, `dGamma_lt_four_div`), `Internal/Cor/Params.lean`.

## Route (S1 §5.5 steps 1–11; correct it if wrong)
Reduce to the normalized field and bounded X; for each (rational ℓ ∈ (0, 4d_γ/γ²), ζ = 1/k small, block n): the
tail estimate (2.10) via Markov (2.11), the F1-repaired factorization (2.12), (2.13) from Lemma 2.4, (2.14)–(2.15)
Gaussian tail with exponent `(m² ∧ M²)/2 − o(1)` (α ≠ 0) or the α = 0 variant, the exponent bookkeeping, and
Borel–Cantelli to `μH[ℓ](D.pt '' X_n^{α,ζ}) = 0`; then the countable limit (step 11) including the max(·, 0) branch.

## Rules specific to this packet
- Budget ~1,500–2,500 lines; split files at 1,500. New files only under `LQGMetricKPZ/Internal/Sec2/` (prefix
  `Upper` or `Lem24`). Do not edit any existing file.
- If an S1 repair does not close, stop that piece and report the exact failing inequality; land finished lemmas.

## Checks
`export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"; cd ~/lqg-metric-kpz && lake build LQGMetricKPZ.Internal.Sec2.<Module>`
(no `lake clean`; `df -h ~` first). `#print axioms` for every public theorem via a probe in `.lake/probes/K3/` (delete
each probe by explicit name). New names checked with `python3 -I tools/name_clash.py`.

## Hard rules (verbatim)
See `briefs/_hard_rules.md` — they all apply (no sorry/admit/axiom in any file under `LQGMetricKPZ/` **at any time** —
drafts with `sorry` live only in `.lake/probes/K3/`, never even for a few seconds in a tracked directory; no heartbeat
overrides; no commits; no subagents; namespace `LQGMetricKPZ`; no name clashes; base theorems only if unconditional —
report the chain). Another worker is writing `LQGMetricKPZ/Internal/Thick/` and
`Infrastructure/Energy/WeakLimit.lean`: do not touch them.

## Stop condition and handoff
Stop when `thm_1_5_upper` compiles sorry-free with standard axioms, or when blocked. Handoff: files; approach; exact
commands and outputs; axioms; exact statement; S1 repairs applied; anything unproved or uncertain.
