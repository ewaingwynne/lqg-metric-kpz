# Brief AU-7b: fresh seal audit of Thm 1.4 (det, indep), Cor 1.6 (det, indep), Cor 1.7

You are a fresh, refute-first auditor. Follow `~/.claude/skills/lean-statement-audit/SKILL.md` exactly.
Read-only: you edit nothing except your report `review/audits/AU-7b-thm-1.4-cor-1.6-1.7.md`.

## Targets (SEALED this turn; manifest `frozen-anchor-manifest.json`)
`thm.thm_1_4_det.v1`, `thm.thm_1_4_indep.v1`, `thm.cor_1_6_det.v1`, `thm.cor_1_6_indep.v1`, `thm.cor_1_7.v1` —
`LQGMetricKPZ/Frozen/Anchors/<name>.lean`, providers `LQGMetricKPZ/Internal/Anchors/<name>.lean`, assembly
`Internal/Final/{Real,Thm14,Cor,Hook}.lean`, lower half of Thm 1.4 `Internal/KPZ/Thm14Lower.lean` (K1),
`Internal/KPZ/DimUniv.lean`, and the Thm 1.5 lemma `Internal/Final/Thm15.lean` (`thm_1_5_det_of_lower`). The (1.11)
input `Internal.thick_lower_ae_gffPlusCont` is audited separately (AU-7a): here check only that its use matches its
statement. Source: paper Thm 1.4 (`source/paper.txt` L320–L330; TeX L369), Cor 1.6, Cor 1.7 (L365–L420) and the
proofs in §2.4/§3. Source audit `review/source-audit/S1.md` §3 (closed forms), §4, G12, G14, and
`review/source-audit/S2.md` §2 (Lemma 3.1, the Thm 1.4 lower half, P2).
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
- Thm 1.4: `toReal` of `dimQ` with the `≠ ⊤` conjunct; the α* = Q − √(Q² − 2 dim_H X) argument (α* ∈ [0, γ],
  `kpzF(α*/ξ) = dim_H X`, strict monotonicity of `kpzF` up to Q/ξ, `dimQ X ≤ d_γ < Q/ξ`).
- Cor 1.6: the frozen exponent `Q − √(Q² − 2 dim_H X)` vs the paper; equality in `ℝ≥0∞`.
- Cor 1.7: `dim_H ℂ = 2`, α* = γ, `γ/ξ = d_γ`, `(2 − γ²/2)/(ξ(Q − γ)) = d_γ`; `ofReal (dGamma γ)`.
- The `*_indep` forms: is `∀ᵐ ω' ∂P', ∀ᵐ ω ∂P` from `Eventually.of_forall` a faithful reading of R2?

## Report
`review/audits/AU-7b-thm-1.4-cor-1.6-1.7.md`: per target, verdict per check, then overall `ACCEPT` or `REJECT`.
Final message: the verdicts and any failure.
