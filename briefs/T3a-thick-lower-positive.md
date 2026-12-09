# Packet T3a: GHM Thm 4.1 lower bound with positive probability (ν_n moments, perfect ⊂ thick, assembly)

Project `~/lqg-metric-kpz` (read `CLAUDE.md`, `briefs/_hard_rules.md`). Source: [GHM15] §4 (`source/secondary/`
`brownian_motion_kpz.tex`, Thm 4.1 lower bound, G:L1340–L1420) and [HMP10] §3 (Lemmas 3.2, 3.3). **Read in full**
`review/source-audit/S3.md` §3.4 (steps 3, 6, 7, 8), §3.6 rows G-A6, G-A7, G-A8, G-A9, §5, and findings **P4**
(half-open squares for ν_n, closed ones in 𝒫), **P7** (only z_{n_k} → z is used), **P10**, **P13** (energy exponent
d′ < d), **Q3** (use a compact K, not a Borel set), **T2**. ERRATA AUTO-3 (thick points of a version), AUTO-24/25.
Graph nodes: `ghm15:thm4.1.lower#frostman-energy`, `#moments`, `#energy-dim`, `#positive-prob` and the perfect-point nodes they cite, in `DEPGRAPH.md`.

## Landed inputs (sorry-free; all in namespace `LQGMetricKPZ.Internal` / `LQGMetricKPZ`)
- `Internal/Thick/Defs.lean`: `perfEps`, `perfE`, `perfF`, `perfEn`, `perfSqC` (closed), `perfSqH` (half-open),
  `perfGrid`, `perfD`, `perfDstar`, `perfectPts`.
- `Internal/Thick/OnePoint.lean` `perfEn_prob_ge` and `TwoPoint.lean` `perfEn_pair_le` (uniform in α ∈ [0,2]; whole-plane
  GFF and any version `H`). **Note:** `perfEn_pair_le` covers only `‖z − w‖ < δ`. For the far pairs you need
  `P(E^n(z) ∩ E^n(w)) ≤ C_δ P(E^n(z)) P(E^n(w))` for `‖z − w‖ ≥ δ`; derive it from the product laws in
  `Internal/Thick/PerfKeys.lean` (`perfEvs_pair_prob_eq`, cross-separation) and the dropped-event lower bounds exactly as
  `TwoPoint.lean` does, in a **new** file (do not edit T1b's files).
- `Infrastructure/Energy/`: `energy`, `rieszKernel`, `energy_lt_top_of_frostman` (Basic), `measurable_energy`,
  `ofReal_le_dimH_of_energy_lt_top` (Method), `paley_zygmund`, `exists_event_weak_limit` (WeakLimit),
  `exists_weakLimit_measure_energy` (Limit).
- `Infrastructure/Frostman/Compact.lean`: `frostman_compact`, `frostman_compact_of_lt_dimH`.
- `DFGPS.IsCircleAvgVersion` (fields `cont`, `ae_eq`), `LQGMetricKPZ.thickPts` (`Frozen/Defs/ThickPts.lean`, sealed).

## Targets (new files under `LQGMetricKPZ/Internal/Thick/`, e.g. `Perfect.lean`, `FarPair.lean`, `Nu.lean`,
## `NuMoments.lean`, `LowerPos.lean`)
1. **Weak limit with random closed sets.** `exists_event_weak_limit` takes a fixed `F : ℕ → Set ℂ`; the perfect-point
   sets `F_j(ω) := closure ⋃_{n ≥ j} ⋃_{z ∈ 𝒟*_n(ω)} S_n(z)` depend on ω. You may edit
   `LQGMetricKPZ/Infrastructure/Energy/WeakLimit.lean` (no consumers yet) to generalize it to `F : ℕ → Ω → Set ℂ` with
   `∀ j ω, IsClosed (F j ω)` (the proof is pointwise in ω at the end), keeping the name.
2. **G-A8, perfect ⊂ thick (pathwise, every ω).** For closed `A` and every α: `perfectPts H α A ω ⊆ A ∩ thickPts (fun ε z
   => H ε z ω) α` (HMP Lemma 3.2; the o(t_m) summation Σ_{k ≤ m} √log(k+1) = o(log m!); continuity of `H` in z for fixed
   ε, P7). Also `perfectPts ⊆ closed unit square`.
3. **G-A6b, the measures ν_n.** For a Frostman probability measure `μ` on compact `K ⊆` the unit square
   (μ(B(x,r)) ≤ C r^d): `ν_n ω := Σ_{z ∈ perfD K n} 1{ω ∈ E^n(z)} / P(E^n(z)) • μ.restrict (perfSqH n z)` (P4: half-open
   squares partition `[0,1)²`; handle the edges of the closed square, e.g. by `K ⊆ [0,1)²` after a translation, or
   another clean device — your choice, document it). Prove: measurability in ω, finiteness, `ν_n ω Kᶜ = 0`,
   `ν_n ω (F_j ω)ᶜ = 0` for `j ≤ n`, `E ν_n(univ) = 1`, `E ν_n(univ)² ≤ M` and `E I_b(ν_n) ≤ M` for
   `0 < b < d′ − α²/2 − η`, `d′ < d` (P13), using one-point, two-point, far-pair bounds, `energy_split`
   (S3 §8: ‖x−y‖ ≤ (1+√2)‖z−w‖ off the diagonal) and the finite energy of μ at d′.
4. **Assembly (positive probability).** For `IsWholePlaneGFF h P`, a version `H`, compact `K ⊆` unit square with
   `0 < d`, `μH[d] K ≠ 0` (or a Frostman measure), `α ∈ (0, 2]`, `0 < b < d − α²/2`:
   `∃ G, MeasurableSet G ∧ 0 < P G ∧ ∀ ω ∈ G, ENNReal.ofReal b ≤ dimH (K ∩ thickPts (fun ε z => H ε z ω) α)`.
   State it so that the implication on `G` is **deterministic** in the path (S3 §3.5 (c): `G` is a limsup of events of the
   form `{1/2 < ν_n(univ) < L, I_b(ν_n) < M L}`), since packet T3b will saturate `G` under Cameron–Martin shifts for the
   0–1 law. Put the key definitions (ν_n, G) in public, documented declarations T3b can reuse.

Out of scope (packet T3b): the 0–1 law, the reductions G-A1 (Borel A → compact unit-square piece, translation, α < 0
via −h, α = 0), the almost-sure statement.

## Rules specific to this packet
- Budget ~1,500–2,500 lines; split files at 1,500. New files only under `LQGMetricKPZ/Internal/Thick/`, plus the
  permitted edit of `Infrastructure/Energy/WeakLimit.lean`. Do not edit any other existing file.
- If an estimate fails as written in S3, stop that piece and report the exact failing inequality; land finished lemmas.

## Checks
`export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"; cd ~/lqg-metric-kpz && lake build LQGMetricKPZ.Internal.Thick.<Module>`
(no `lake clean`; `df -h ~` first). `#print axioms` for every public theorem via a probe in `.lake/probes/T3a/` (delete
each probe by explicit name). New names checked with `python3 -I tools/name_clash.py`.

## Hard rules (verbatim)
See `briefs/_hard_rules.md` — they all apply (no sorry/admit/axiom in any file under `LQGMetricKPZ/` **at any time** —
drafts with `sorry` live only in `.lake/probes/T3a/`, never even for a few seconds in a tracked directory; no heartbeat
overrides; no commits; no subagents; namespace `LQGMetricKPZ`; no name clashes; base theorems only if unconditional).
Another worker is writing `LQGMetricKPZ/Internal/Sec2/`, `Internal/Reduction/Thick.lean` and
`Internal/Anchors/prop_2_5.lean`: do not touch them.

## Stop condition and handoff
Stop when target 4 compiles sorry-free with standard axioms, or when blocked. Handoff: files; approach; exact commands and
outputs; axioms; exact statements of targets 2–4; anything unproved or uncertain.
