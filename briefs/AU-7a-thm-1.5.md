# Brief AU-7a: fresh seal audit of Thm 1.5 (det, indep) and its (1.11) input

You are a fresh, refute-first auditor. Follow `~/.claude/skills/lean-statement-audit/SKILL.md` exactly.
Read-only: you edit nothing except your report `review/audits/AU-7a-thm-1.5.md`.

## Targets (SEALED this turn; manifest `frozen-anchor-manifest.json`)
`thm.thm_1_5_det.v1`, `thm.thm_1_5_indep.v1` — `LQGMetricKPZ/Frozen/Anchors/<name>.lean`, providers in
`LQGMetricKPZ/Internal/Anchors/<name>.lean`, assembly `Internal/Final/{Thm15,Hook}.lean`, upper bound
`Internal/Sec2/Upper*.lean`, `Lem24.lean` (K3), lower bound via the sealed `prop_2_5` and (1.11) =
`Internal.thick_lower_ae_gffPlusCont` (`Internal/Thick/LowerAS.lean` and its chain: `Canon*.lean`, `ZeroOne.lean`,
`Reduce.lean`, `FieldOps.lean`, `LowerPos*.lean`, `Nu*.lean`, `Perfect.lean`, `OnePoint.lean`, `TwoPoint.lean`,
`FarPair.lean`, `PairBound.lean`, `PerfKeys.lean`, `BM*.lean`). Source: paper Thm 1.5 (`source/paper.txt` L355–L362;
TeX L393), its proof §2.2–§2.4, and [GHM15] Thm 4.1 (`source/secondary/brownian_motion_kpz.tex`). Source audits
`review/source-audit/S1.md` §4, §5.5, §5.7 and `review/source-audit/S3.md` §3.4–§3.6, §5.
Approved bytes: `review/plans/M2-surface-draft.lean.txt` (sha256
e54af23fc42ad794c4876e36db4f0ec385ce9423f87c2a65e9b0734bb1835354), approval `review/approvals/M1-M2.md`.
Rulings `ERRATA.md`: R1, R2 (random X independent of h: the `*_indep` anchors are `∀ᵐ ω' ∂P', ∀ᵐ ω ∂P` and follow
from the deterministic ones pointwise in ω'), R5, AUTO-3 (thick points of a circle-average version), AUTO-24..26.

## Common checks (verdict + evidence per target)
- Bytes: statement equals the approved one; only the body changed (`by exact LQGMetricKPZ.Internal.<name> …`).
  `tools/check.sh --quick`.
- Statement vs source and rulings; classify every binder (SOURCE / STANDING / RULED / TYPING / EXCESS). Look for
  vacuity (`ofReal` clamping, `toReal` of ⊤, `Real.sqrt` of a negative radicand, an `ENNReal` division by 0).
- Provider: no hidden hypotheses, no conclusion-shaped `Prop` packages; every conditional lemma's hypotheses are
  discharged; base inputs unconditional (rule 13); no DRAFT_SORRY import.
- Axioms: `python3 -I tools/leanprobe.py axioms LQGMetricKPZ.Frozen.Anchors.<name> LQGMetricKPZ.<name>`.
- Quarantine: only each anchor imports its provider.

Environment: `export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"`. Build only the `LQGMetricKPZ.Frozen.Anchors.<name>`
modules you audit; probes only in `.lake/probes/<your id>/` (delete them); no `lake clean`, no commit, no subagents,
no edits except your report.

## Extra focus
- (1.11): is `thick_lower_ae` really "for every Borel A, every α ∈ [−2,2], a.s. dim_H(A ∩ T^α) ≥ dim_H A − α²/2"
  with no extra hypothesis? Check the 0–1 law application (base `ZeroOneCM.measure_preimage_eq_zero_or_one_of_ratShift`:
  are `hX`, `hmeas`, `hcent` and the shift invariance genuinely discharged?), the canonical-space transport, the
  α < 0 / α = 0 / translation reductions.
- The F1/F2 repair in the upper bound (split at radius 1, Chernoff tail) and the ℓ range (0, 4d_γ/γ²) (S1 P1).
- The `max(·, 0)` branch and the `≠ ⊤` conjunct.

## Report
`review/audits/AU-7a-thm-1.5.md`: per target, verdict per check, then overall `ACCEPT` or `REJECT`. Final message:
the verdicts and any failure.
