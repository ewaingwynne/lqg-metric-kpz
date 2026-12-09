# RESULTS — paper → Lean

E. Gwynne and J. Pfeffer, *KPZ formulas for the Liouville quantum gravity metric*, arXiv:1905.11790v2 (source pin:
`source/SHA256SUMS`; result numbers follow the PDF `source/kpz.pdf`; locators `paper.txt:Lx-Ly`). Lean 4
`v4.34.0-rc2`, Mathlib `a4c8ef0a`, dependency `leobon12/lean-formalizations` @ `d9e0f7d` (`LQGMetric`, the Lean
formalization of Gwynne–Miller arXiv:1905.00383 and its supporting papers), consumed unmodified by import (R4).

**Status: every anchor (18 theorems, 2 definitions) is sealed and proved, with no `sorry` and the standard axioms
only (`propext`, `Classical.choice`, `Quot.sound`).** Every anchor was checked by a fresh Sonnet statement audit
(`lean-statement-audit`: approved bytes, binder classification, source comparison, provider consumption, axioms,
quarantine).

## 1. The results

Each anchor is one declaration in `LQGMetricKPZ/Frozen/Anchors/<name>.lean`, frozen after the author's approval of
the statement surface (R5, `review/approvals/M1-M2.md`; tag `surface-v1`); the only change since then is the proof
body `by exact LQGMetricKPZ.Internal.<name> …` (provider in `LQGMetricKPZ/Internal/Anchors/<name>.lean`). The two
frozen definitions are `LQGMetricKPZ.dimQ` (`dimQ D X = dimH (D.pt '' X)`, the Hausdorff dimension for `D_h`) and
`LQGMetricKPZ.thickPts` (α-thick points of a circle-average version, AUTO-3).

| Paper | Lean anchor | Source | Status | Audit |
|---|---|---|---|---|
| Thm 1.3 (existence and uniqueness of the LQG metric; re-export) | `thm_1_3` | L284-285 | PROVED | AU-1 |
| The hypotheses are satisfiable (a strong LQG metric, a GFF plus continuous function, a version exist) | `hypotheses_satisfiable` | L284-285 | PROVED | AU-1 |
| A continuous circle-average version exists (defines T^α) | `exists_circleAvgVersion` | L336-338 | PROVED | AU-2 |
| Thm 1.4 (KPZ for dim^γ, deterministic X) | `thm_1_4_det` | L322-326 | PROVED | AU-7b |
| Thm 1.4 (X random, independent of h) | `thm_1_4_indep` | L322-326 | PROVED | AU-7b |
| Thm 1.5 (dim^γ of X ∩ T^α, deterministic X) | `thm_1_5_det` | L355-362 | PROVED | AU-7a |
| Thm 1.5 (X random, independent of h) | `thm_1_5_indep` | L355-362 | PROVED | AU-7a |
| Cor 1.6 (dim^γ X is carried by T^{α*}) | `cor_1_6_det` | L367-370 | PROVED | AU-7b |
| Cor 1.6 (X random, independent of h) | `cor_1_6_indep` | L367-370 | PROVED | AU-7b |
| Cor 1.7 (dim^γ ℂ = dim^γ T^γ = d_γ) | `cor_1_7` | L375 | PROVED | AU-7b |
| Thm 1.8 (1.14), worst-case bound for dim^γ | `thm_1_8_quantum` | L405-425 | PROVED | AU-4 |
| Thm 1.8 (1.15), worst-case bound for dim⁰ | `thm_1_8_euclid` | L426-440 | PROVED | AU-4 |
| Remark 1.9 (1.16), Hölder bounds for all X | `remark_1_9` | L471-480 | PROVED | AU-3 |
| Cor 1.10, D_h-rectifiable paths | `cor_1_10_rectifiable` | L490-496 | PROVED | AU-5 |
| Cor 1.10, D_h-geodesics | `cor_1_10_geodesic` | L490-496 | PROVED | AU-5 |
| Cor 1.10, value (4+√15)/6 at γ = √(8/3) (conditional, R3) | `cor_1_10_sqrt83_of_dGamma` | L503-506 | PROVED | AU-5 |
| Cor 1.11, boundaries of complementary components of a D_h-ball (conditional, R3) | `cor_1_11_of_dGamma` | L523-527 | PROVED | AU-5 |
| Prop 2.5 (dim^γ ≥ dim⁰ / (ξ(Q−α)) on thick points) | `prop_2_5` | L851-855 | PROVED | AU-6 |

Audit reports: `review/audits/AU-1-reexport-seals.md`, `AU-2-circleavg-version.md`, `AU-3-remark-1-9.md`,
`AU-4-thm-1.8.md`, `AU-5-cor-1.10-1.11.md`, `AU-6-prop-2.5.md`, `AU-7a-thm-1.5.md`, `AU-7b-thm-1.4-cor-1.6-1.7.md`.

## 2. Intermediate results of the paper and its cited inputs

Proved as internal lemmas (no separate anchors); the dependency graph `DEPGRAPH.md` (tag `depgraph-v1`, 251 nodes)
records every step.

| Paper / cited result | Lean | Location |
|---|---|---|
| Lemma 2.1 (thick blocks, countable stability) | `thickBlock`, `inter_thickPts_subset_iUnion`, `dimH_le_mul_dimQ_of_levels` | `Internal/Sec2/Lem21.lean` |
| Lemma 2.2 | `lem22` | `Internal/Sec2/Lem22.lean` |
| Lemma 2.3 = [GHM15, Lemma 3.15] | `lem23_circleAvg_continuity` | `Internal/CircleAvg/Lem23.lean`, `Lem315*.lean` |
| [GHM15, Lemma 3.13] (circle-average modulus) | `circleAvg_modulus_ae`, `circleAvg_modulus_prob` | `Internal/CircleAvg/Modulus*.lean` |
| Lemma 2.4 | `lem_2_4` | `Internal/Sec2/Lem24.lean` |
| Thm 1.5, upper bound | `thm_1_5_upper` | `Internal/Sec2/Upper*.lean` |
| Lemmas 2.6, 2.7 | `lem26_ae`, `lem27` | `Internal/Sec2/Lem26.lean`, `Lem27.lean` |
| Lemma 3.1 | `lem_3_1`, `lem_3_1_internal` | `Internal/KPZ/Lem31.lean` |
| Thm 1.4, lower half; dim^γ X ≤ d_γ | `thm_1_4_lower`, `ae_forall_dimQ_le_dGamma` | `Internal/KPZ/` |
| Lemmas 4.1–4.3 (tilings) | `lem_4_1`, `lem_4_2`, `lem_4_3` | `Internal/Tiling/` |
| Thm 1.8 proof (worst case) | `thm_1_8_quantum_lt` and the Euclidean analogue | `Internal/WorstCase/` |
| (1.11) = [GHM15, Thm 4.1] lower bound, whole plane, α ∈ [−2, 2], every Borel A | `thick_lower_ae`, `thick_lower_ae_gffPlusCont` | `Internal/Thick/LowerAS.lean` |
| [HMP10, Lemmas 3.2, 3.3, A.3] (perfect points, one/two-point estimates, Brownian tube) | `perfectPts_subset_thick`, `perfEn_prob_ge`, `perfEn_pair_le`, `CtsBM.tube_lemma` | `Internal/Thick/` |
| Frostman's lemma for Borel sets (Davies), energy method | `exists_compact_hausdorffMeasure_ne_zero`, `frostman_compact`, `ofReal_le_dimH_of_energy_lt_top` | `Infrastructure/Frostman/`, `Infrastructure/Energy/` |
| Weyl-scaling / normalization reduction | `exists_normalized_ae_dimQ_eq`, `exists_normalized_version` | `Internal/Reduction/` |
| Final assembly (Thm 1.4 from Thm 1.5 at α*, Cor 1.6, Cor 1.7) | `*_of_lower` | `Internal/Final/` |

Code: 178 files, about 20,400 lines (Internal 16,400, Infrastructure 3,200, Frozen 760). Nothing is copied from the
dependency (`PROVENANCE.md`).

## 3. Deviations from the literal paper

All are author rulings (R) or orchestrator decisions logged in `ERRATA.md` (AUTO, retroactive veto).

1. **Whole plane only (R1).** U = ℂ: h is a whole-plane GFF plus a continuous function (`IsGFFPlusCont`, base), D is
   any strong γ-LQG metric (`IsStrongLQGMetric γ D`, base), γ ∈ (0, 2).
2. **Random sets (R2).** "X random, independent of h" is formalized on a product space: `X : Ω' → Set ℂ` Borel for each
   ω', conclusion "for P'-a.e. ω', P-a.s.". These `*_indep` anchors follow from the deterministic ones pointwise in ω'.
3. **γ = √(8/3) statements are conditional (R3).** `cor_1_10_sqrt83_of_dGamma` assumes `dGamma (√(8/3)) = 4`;
   `cor_1_11_of_dGamma` also assumes that the quantum dimension of each complementary-component boundary is ≤ 2 (the
   paper cites [MS15, LG19, Bet15] for these facts, which are not formalized).
4. **Thm 1.3 is a re-export (R6).** `thm_1_3` restates the base `theorem12_proved` for the base's `IsStrongLQGMetric`,
   whose Axiom IV has positive dilations and translations only (no rotations) and whose locality axiom is in
   measurability form. Every KPZ anchor takes this predicate as a hypothesis, which only strengthens it.
5. **Cor 1.11 uses the closed ball (R7)** `{w : D_h(z, w) ≤ s}`; components of `{s < D_h(z, ·)}`, boundary `frontier`.
6. **Thick points are defined from a continuous version of the circle-average process (AUTO-3).** The anchors
   quantify over every `H` with `DFGPS.IsCircleAvgVersion h P H` (jointly continuous for every ω, a.s. equal to the
   circle average at each (ε, z)); `exists_circleAvgVersion` shows one exists.
7. **Dimensions** use Mathlib `dimH` (proved equal to the paper's ball-content definition, AUTO-2, AUTO-19);
   thresholds in Thm 1.8 are `ℝ≥0∞` comparisons (AUTO-5); Cor 1.10 is stated for D_h-rectifiable paths and for
   geodesics (AUTO-6); Remark 1.9's (1.16) is an anchor (AUTO-4).
8. **(1.11)** is proved only as the lower bound that the paper uses, directly for the whole-plane field and for
   α ∈ [−2, 2], with an `∀ᵐ` conclusion and no measurability claim on the dimension event (AUTO-17, AUTO-22).
9. **Errors in the source repaired** (no statement changes): `review/source-audit/S1.md`, `S2.md`, `S3.md` §6 list every
   finding with its repair (AUTO-7, AUTO-8–13, AUTO-16, AUTO-18, AUTO-23). The substantive ones:
   - S1-F1/F2: the independence used in (2.12) fails for centres outside the unit disc under h_1(0) = 0; repaired by
     splitting the circle average at radius 1 (as in Lemma 3.1).
   - S1-P1/P2, S2-P2 (AUTO-11): the ranges of ℓ (`[0, d_γ]` and `(dim, d_γ]`) are empty in the extremal case
     X = ℂ, α = γ needed for Cor 1.7; replaced by `(0, 4d_γ/γ²)` and `(dim, ∞)`.
   - S3-F1 (AUTO-16): the union bound in [GHM15, Lemma 3.15] is false for r > 1/3; a pair-free route is used.
   - S2-F1/F1′ (AUTO-8): worst-case steps in the proof of Thm 1.8.
   - Typos: the sign in (2.26) (`+ζ`), `1 − O(r^p)` in Lemma 2.7, the factor 2 in Lemma 2.6, and others.
10. **Proof re-routes keeping the statements** (AUTO-24–26): [GHM15, Lemma 3.13] via the Kolmogorov–Čentsov moment
    bound of the dependency; Lemma 2.3 by a pair-free variant; Prop 2.5 without (2.21) and without [DFG+19, Thm 1.7].

## 4. Reproducing

Verified 2026-12-09 at tag `verified-full-build`: a fresh clone rebuilt all 178 project modules from scratch
(`Build completed successfully (12503 jobs)`) and `tools/check.sh` passed there (`ABI OK (20 anchors)`,
`EXTERNALS OK (18 sealed theorems)`, `ALL CHECKS PASSED`).

```bash
export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"
lake build
tools/check.sh
```

`tools/check.sh` builds every tracked module, checks joint importability, file sizes, the frozen-anchor manifest
(bytes, elaborated ABI hashes, states, external-dependency closure) and forbidden constructs (`sorry`, `admit`,
custom axioms, heartbeat overrides). Axioms of each anchor:
`python3 -I tools/leanprobe.py axioms LQGMetricKPZ.Frozen.Anchors.<name> LQGMetricKPZ.<name>`.
