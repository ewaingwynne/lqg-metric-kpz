# Packet K2: Proposition 2.5 (with Lemmas 2.1, 2.2, 2.6, 2.7) — the lower bound dim^γ ≥ dim⁰/(ξ(Q−α)) on thick points

Project `~/lqg-metric-kpz` (read `CLAUDE.md`, `briefs/_hard_rules.md`). Source: paper §2.1 and §2.3,
`source/arxiv-src/metric-kpz-final.tex` L577–L660 and L796–L932 (`source/paper.txt` L582–L660, L848–L1003).
**Read in full** `review/source-audit/S1.md` §5.1, §5.2, §5.3, §5.6 and the findings it cites: **P2** (ℓ ranges over
`(dim^γ X^{α,ζ}, ∞)`), **P3** (apply (2.23) to `X' = X ∩ T^α`), **P4** (`ε̄ = 1/n`, sets `X_n`), **P6** (ζ < 1/√2 and
`M < Q`), **P9/T8** (random Hölder constant), **P10** (∞ dimensions: use the "for every real c < dim" form), **P11**
(the proof gives all sets `X` at once), **P12** (bounded reduction), **T3**, **T4** (sign `+ζ` in (2.26)), **T5**, **F3**,
**G2, G3, G6, G7, G8**. Graph nodes (the target statements): `lem:2.1*`, `lem:2.2*`, `eq:2.1`, `eq:2.3`, `lem:2.6*`,
`lem:2.7*`, `prop:2.5*`, `red:normalize` in `DEPGRAPH.md`.

## Frozen target (read-only; DRAFT_SORRY — do not import it) and its provider (empty stub you own)
- `LQGMetricKPZ/Frozen/Anchors/prop_2_5.lean` → provider `LQGMetricKPZ/Internal/Anchors/prop_2_5.lean`:
  `theorem LQGMetricKPZ.Internal.prop_2_5` with **exactly** the binders and conclusion of the frozen
  `LQGMetricKPZ.prop_2_5` (copy byte-for-byte except name/namespace; keep the stub's header docstring). Note the
  frozen statement is a.s. **for all** measurable `X` simultaneously, for a fixed `α ∈ [−2, 2]`, with `h` a GFF plus a
  continuous function and `H` a circle-average version of `h` (thick points of `H`).

## Inputs (all landed and sorry-free)
- **Lemma 2.3** (done): `LQGMetricKPZ.Internal.lem23_circleAvg_continuity` (`Internal/CircleAvg/Lem23.lean`), for a
  whole-plane GFF and a version `H`, every `ρ ∈ (0,1/2)`.
- **(2.21) circle-average continuity** (G6): `circleAvg_modulus_ae` / `circleAvg_modulus_ae_normalized`
  (`Internal/CircleAvg/Modulus.lean`, `ModulusProb.lean`): a.s. random constant `C`, exponent any `β < 1/2`. The
  paper's constant 1 is not needed: the random constant is absorbed (it only has to beat `r^{ζ/2}`); route the
  proof of Lemma 2.6 so that it uses the random-constant form directly.
- **Lemma 2.7** from DFGPS Prop 3.1: base `DFGPS.prop3_1 LM.lmLem3_1a : DFGPS.Prop3_1` (unconditional), centred forms
  `DFGPS.prop3_1_centre` (`T1_5Centre.lean:94`) / `prop3_1_centre_plane` (`L4_5Det.lean:83`); see how
  `Internal/Tiling/Lem43Prob.lean` (`DFGPS.P41.ann_bound_general`) instantiates it with K₁, K₂ circles, `U = ℂ`,
  `c_r = r^{ξQ}` (`GM.gm_eq1_15`). Superpolynomial ⇒ the lattice union bound over `n^{-2}ℤ² ∩ B_1(U)`, `n ≥ (2ε)^{-1}`.
- **Annulus crossing** (G7): `Internal/Tiling/Geom43.lean` (`setDistIn_le_edist`, `setDistIn_le_boundaryDist`) already
  proves "a short path from inside `B_b(z)` to outside hits `∂B_b(z)`" for a length metric (`ContMetric.IsLength`; the
  strong LQG metric is a length metric by its `length` field). Reuse it.
- **Hölder** (P9, G8): `Internal/Holder/Pathwise.lean`: `holder_upper_ae`, `holder_lower_ae` (normalized field, every
  closed ball `B̄_R(0)`, random constant). The lower one gives "D_h-bounded ⇒ Euclid-bounded" locally and the
  smallness `r_i → 0` of (2.24)–(2.25); `holder_upper_ae` gives the ε-room in (2.27).
- **Reduction** (`red:normalize`, P12): `Internal/Reduction/Normalize.lean` (`exists_normalized_decomp`,
  `exists_normalized_ae_dimQ_eq`), `Internal/Reduction/WeylDim.lean`. For `h = g + f` (g normalized, f continuous) and
  the given version `H` of `h`, `H_g r z ω := H r z ω − Real.circleAverage (f ω) z r` is a version of `g` (continuity:
  `continuous_circleAverage_radius_centre` in `Internal/Anchors/exists_circleAvgVersion.lean` — that file is sealed,
  you may import it; a.e. equality: `CircleAvg.circleAvg_eq_sub_ofCont_add`), and `thickPts H α = thickPts H_g α`
  because `circleAverage f z ε` stays bounded as `ε → 0` locally uniformly while `log ε⁻¹ → ∞`. Put this reduction in
  a **new shared file** `LQGMetricKPZ/Internal/Reduction/Thick.lean` with a clean statement (it will be reused by the
  Thm 1.5 packets).
- Dimensions: `LQGMetricKPZ.dimQ` (`dimQ D X = dimH (D.pt '' X)`), `Infrastructure/BallContent.lean`
  (`ballDim_eq_dimH`, ball covers), `Internal/KPZ/LowerCover.lean` (`exists_ball_cover_centres`, `dimH_le_of_covers`).
  `thickPts` is the project definition in `LQGMetricKPZ/Frozen/Defs/` (sealed).

## Route (S1 §5.6; correct it if wrong)
1. `Internal/Sec2/Lem21.lean`: Lemma 2.1 in the P4/P10 form: `X ∩ T^α ⊆ ⋃ n, X_n` (X_n increasing, ε̄ = 1/n,
   deterministic in `H`), and for any metric-space image, "for every real `c < dim(X ∩ T^α)` there is `N` with
   `c < dim X_n` for `n ≥ N`" (countable stability `dimH_iUnion`, monotone union).
2. `Lem22.lean`: Lemma 2.2 (with `eq:2.3` m, M; ζ < 1/√2) from Lemma 2.3 at ρ = ζ² and step 1 — deterministic on
   the Lemma-2.3 event.
3. `Lem27.lean`, `Lem26.lean`: Lemma 2.7 (probability `1 − O(r^p)` for every p, T3) and Lemma 2.6 in its **a.s.** form
   (graph note on `lem:2.6`: a.s. for every bounded U there is a random ε such that (2.17) holds for all z ∈ U,
   r ∈ (0, ε]), via the lattice union bound + Borel–Cantelli (or monotone events), the selection of n = ⌈1/r⌉ and
   the nearest lattice point z' (S1 §5.6 numbers: works for r < 0.0276), the comparison (2.22) of circle averages
   from the modulus bound, the annulus crossing, and the F3-corrected constant.
4. `Prop25.lean`: on the intersection of the a.s. events of steps 2–3 and Hölder (none depends on α or X, P11),
   prove (2.23) with `+ζ` (T4) for every set `X'` and every ℓ > dim^γ X'^{α,ζ}_n (P2), via the quantum cover
   (2.24)–(2.27) (closed balls or radius 2r_i, G8), Lemma 2.2 at (r_i, z_i), Lemma 2.6, and the exponent chain
   (ξ(Q−m)+ζ > 0). Then the limits (P3: apply to X' = X ∩ T^α; ζ = 1/k → 0, m → α) give
   `dim⁰(X∩T^α) ≤ ξ(Q−α) · dim^γ(X∩T^α)`, first for bounded X then all X (P12), then the `ENNReal` division form of
   the anchor (mind `ξ(Q−α) > 0` for α ≤ 2 < Q, and the ⊤ / 0 cases of `ENNReal` division).
5. Provider `Internal/Anchors/prop_2_5.lean`: reduce `IsGFFPlusCont` + version `H` to the normalized case via step 0
   (`Reduction/Thick.lean`) and `exists_normalized_ae_dimQ_eq`, and conclude.

## Rules specific to this packet
- Budget ~1,500–2,500 lines; split files at 1,500. New files only under `LQGMetricKPZ/Internal/Sec2/` plus
  `Internal/Reduction/Thick.lean` and the provider stub. Do not edit any other existing file.
- If an S1 repair does not close, stop that piece and report the exact failing inequality; land every finished lemma.

## Checks
`export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"; cd ~/lqg-metric-kpz && lake build LQGMetricKPZ.Internal.Anchors.prop_2_5`
(and each new module; no `lake clean`; `df -h ~` first). `#print axioms LQGMetricKPZ.Internal.prop_2_5` and every
public theorem via a probe in `.lake/probes/K2/` (delete each probe by explicit name). New names checked with
`python3 -I tools/name_clash.py`.

## Hard rules (verbatim)
See `briefs/_hard_rules.md` — they all apply (no sorry/admit/axiom in any file under `LQGMetricKPZ/` **at any time** —
drafts with `sorry` live only in `.lake/probes/K2/`; no heartbeat overrides; no commits; no subagents; namespace
`LQGMetricKPZ`; no name clashes; base theorems only if unconditional — report the unconditional chain you used).
Another worker is writing `LQGMetricKPZ/Internal/Thick/`: do not touch it.

## Stop condition and handoff
Stop when the provider compiles sorry-free with standard axioms, or when blocked. Handoff: files; approach; exact
commands and outputs; axioms; base chain used; S1 repairs applied (which, where); anything unproved or uncertain.
