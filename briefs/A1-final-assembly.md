# Packet A1: final assembly — Thm 1.5, Thm 1.4, Cor 1.6, Cor 1.7 (seven providers), conditional on (1.11)

Project `~/lqg-metric-kpz` (read `CLAUDE.md`, `briefs/_hard_rules.md`). Source: paper Thm 1.4, Thm 1.5, Cor 1.6,
Cor 1.7 and their proofs (`source/paper.txt` L320–L420 and §2.4 "Proof of Theorem 1.4 and Corollaries"; TeX
L365–L440, L790–L800, L1004ff.), `review/source-audit/S1.md` §3 (closed forms, D-items, G12, G14), §4 and §5.7.
Rulings `ERRATA.md` R2 (random X independent of h: the `*_indep` anchors quantify `∀ᵐ ω' ∂P', ∀ᵐ ω ∂P` and follow
from the deterministic ones pointwise in ω'), R1, R5, AUTO-3. Graph nodes `thm:1.4*`, `thm:1.5*`, `cor:1.6*`,
`cor:1.7*` in `DEPGRAPH.md`.

## Frozen targets (read-only; DRAFT_SORRY — do not import them) and providers (empty stubs you own)
`thm_1_5_det`, `thm_1_5_indep`, `thm_1_4_det`, `thm_1_4_indep`, `cor_1_6_det`, `cor_1_6_indep`, `cor_1_7`:
`LQGMetricKPZ/Frozen/Anchors/<name>.lean` → `LQGMetricKPZ/Internal/Anchors/<name>.lean`.

## The one missing input, and how to handle it
(1.11) (= GHM Thm 4.1 lower bound) is being proved **right now** by another packet as
`LQGMetricKPZ.Internal.thick_lower_ae` with an `IsGFFPlusCont` corollary of the form
`∀ᵐ ω ∂P, ENNReal.ofReal ((dimH A).toReal - α ^ 2 / 2) ≤ dimH (A ∩ thickPts (fun ε z => H ε z ω) α)`
(for `IsGFFPlusCont h P`, version `H`, measurable `A`, `α ∈ [−2, 2]`). You cannot import it yet. Therefore:
1. Write every piece of the assembly as **conditional internal lemmas with distinct names**, taking exactly this
   statement as an explicit hypothesis for the specific `(A, α)` used, e.g. `thm_1_5_det_of_lower` with
   `(h11 : ∀ᵐ ω ∂P, ENNReal.ofReal ((dimH X).toReal - α ^ 2 / 2) ≤ dimH (X ∩ thickPts (fun ε z => H ε z ω) α))`,
   and similarly `thm_1_4_det_of_lower`, `cor_1_6_det_of_lower`, `cor_1_7_of_lower` (for Thm 1.4 you need a version:
   take one from the sealed anchor `LQGMetricKPZ.exists_circleAvgVersion`, `Frozen/Anchors/exists_circleAvgVersion`,
   and state the hypothesis as "for every version `H`" or for the chosen one — your choice, make it dischargeable by
   the corollary above). Put them in `LQGMetricKPZ/Internal/Final/*.lean`.
2. Leave the seven provider stubs **untouched** (header only). The orchestrator fills them, once (1.11) lands, with
   one-line applications of your conditional lemmas. Make that last step trivial: the hypotheses of your lemmas must
   be exactly the binders of the frozen anchor plus `h11`.
3. The `*_indep` versions: prove `*_indep_of_det` style lemmas taking the deterministic statement as a hypothesis
   for every `ω'` (`∀ ω', ∀ᵐ ω ∂P, …` ⇒ `∀ᵐ ω' ∂P', ∀ᵐ ω ∂P, …`), or directly from the `_of_lower` lemmas.

## Landed inputs (sorry-free)
- Upper bound of Thm 1.5: `LQGMetricKPZ.Internal.thm_1_5_upper` (`Internal/Sec2/Upper.lean`).
- Prop 2.5 (sealed, audited): `LQGMetricKPZ.prop_2_5` (`Frozen/Anchors/prop_2_5.lean`) — import the frozen anchor.
- Thm 1.4 lower half: `Internal.thm_1_4_lower` (`Internal/KPZ/Thm14Lower.lean`: a.s. `dimQ X ≤ ofReal d_γ` and
  `ξQ s − ξ²s²/2 ≤ (dimH X).toReal`), `Internal.ae_forall_dimQ_le_dGamma`, `dimQ_univ_le_dGamma` (`DimUniv.lean`).
- Real arithmetic: `Internal/KPZ/LowerReal.lean` (`kpzF`, `dGamma_lt_four_div`, `dimH_le_two`), `Internal/Cor/Params.lean`
  (`two_lt_dGamma`, `xiGamma_mul_Q_lt_two`, ...), base `DG.xiGamma_pos`, `Q_gt_two`, the base definitions of `xiGamma`,
  `dGamma`, `Q` (find `ξ = γ / d_γ`, `Q = 2/γ + γ/2` in the base or prove them; S1 §3 has the closed forms).

## Route (paper §2.4; check every step)
- **Thm 1.5 det.** `≤` from `thm_1_5_upper`; `≥`: Prop 2.5 gives `dimH(X∩T^α)/ξ(Q−α) ≤ dimQ(X∩T^α)` and `h11` gives
  `dimH(X∩T^α) ≥ dimH X − α²/2`; with `ξ(Q−α) > 0` this is the equality, and `≠ ⊤` follows from the finite upper bound.
- **Thm 1.4 det.** `s := dimQ X ≤ d_γ < ∞` (K1). With `d := (dimH X).toReal ∈ [0, 2]`, `r := √(Q² − 2d) > 0`,
  `α* := Q − r ∈ [0, γ] ⊆ [−2, 2]` (at `d = 2`, `r = 2/γ − γ/2`, `α* = γ`): Thm 1.5 at `α*` gives
  `s ≥ dimQ(X ∩ T^{α*}) = (d − α*²/2)/(ξ r) = α*/ξ =: s*`, where `F(s*) = d` for `F(s) = ξQs − ξ²s²/2`. K1 gives
  `F(s) ≤ d = F(s*)`; `F` is strictly increasing on `[0, Q/ξ]` and `s ≤ d_γ < Q/ξ`, so `s = s*` and `F(s) = d`.
- **Cor 1.6 det.** `α* = Q − √(Q² − 2 dimH X)` exactly as in the frozen statement; `⊇` by monotonicity of `dimQ`,
  `⊆` by Thm 1.5 at `α*` and Thm 1.4: `dimQ(X ∩ T^{α*}) = α*/ξ = dimQ X` (equalities in `ℝ≥0∞`; mind `≠ ⊤`).
- **Cor 1.7.** `dimQ univ`: `≤ d_γ` from K1, `= d_γ` from Thm 1.4 at `X = univ` (`dimH univ = 2`, `s* = γ/ξ = d_γ`);
  `dimQ(T^γ) = d_γ` from Thm 1.5 at `X = univ`, `α = γ`: `(2 − γ²/2)/(ξ(Q − γ)) = d_γ`.

## Rules specific to this packet
- Budget ~500–1,000 lines; split files at 1,500. New files only under `LQGMetricKPZ/Internal/Final/`. Do not edit
  any existing file (including the seven provider stubs).

## Checks
`export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"; cd ~/lqg-metric-kpz && lake build LQGMetricKPZ.Internal.Final.<Module>`
(no `lake clean`; `df -h ~` first). `#print axioms` for every public theorem via a probe in `.lake/probes/A1/` (delete
each probe by explicit name). New names checked with `python3 -I tools/name_clash.py`.

## Hard rules (verbatim)
See `briefs/_hard_rules.md` — they all apply (no sorry/admit/axiom in any file under `LQGMetricKPZ/` **at any time** —
drafts with `sorry` live only in `.lake/probes/A1/`, never even for a few seconds in a tracked directory; no heartbeat
overrides; no commits; no subagents; namespace `LQGMetricKPZ`; no name clashes; base theorems only if unconditional;
conditional helpers only under distinct names, rule 3). Another worker is writing `LQGMetricKPZ/Internal/Thick/`: do
not touch it.

## Stop condition and handoff
Stop when every `_of_lower` / `_indep` lemma compiles sorry-free with standard axioms, or when blocked. Handoff:
files; exact statements of each conditional lemma (so the orchestrator can apply them); approach; exact commands and
outputs; axioms; anything unproved or uncertain.
