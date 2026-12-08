# KPZ formulas for the LQG metric — Lean formalization

Formalization of Gwynne–Pfeffer, *KPZ formulas for the Liouville quantum gravity metric*
(arXiv:1905.11790v2, 28 pp.). Workflow: LeanAutoformalizationSkills (`lean-orchestrator`,
`build-proof-dependency-graph`, `lean-statement-audit`) in `~/.claude/skills/`. Plan: `PLAN.md`.
Status ledger: `STATUS.md`. Author rulings and errata: `ERRATA.md`. Copied code: `PROVENANCE.md`.

## Source of truth

- `source/arxiv-src/metric-kpz-final.tex` (arXiv TeX; authoritative for formulas; cite `tex:Lx`),
  `source/kpz.pdf` (result numbers follow the PDF: Thm 1.3 … Lemma 4.3) and its transcript
  `source/paper.txt` (`pdftotext -layout`; cite `paper.txt:Lx-Ly`). Hashes: `source/SHA256SUMS`.
- Cited inputs, pinned in `source/secondary/`: [DFG+19] = DFGPS arXiv:1905.00380v2
  (`lqg-metric-estimates-final.tex`), [GHM15] arXiv:1512.01223v5 (`brownian_motion_kpz.tex`),
  [HMP10] arXiv:0902.3842v3.
- Toolchain and Mathlib pins (`lean-toolchain`, `lake-manifest.json`) are frozen.

## Dependency (read-only)

- `.lake/packages/lean-formalizations` = `leobon12/lean-formalizations` @ `d9e0f7d` (public, no
  licence file; used unmodified, R4). Its `LQGMetric` library formalizes Gwynne–Miller
  1905.00383 and its supporting papers (DFGPS, DDDF, DG, DZZ, LM, CONF, MQ). Reuse its statement
  layer (`LQGMetric/Statement/*`: `DistC`, `circleAvg`, `IsWholePlaneGFF`, `IsNormalizedWPGFF`,
  `IsGFFPlusCont`, `ContMetric`, `IsStrongLQGMetric`, `xiGamma`, `dGamma`, `Q`) and its proved
  theorems. Never redefine an object it already defines. Prefer narrow imports; measure a new
  import's closure with `python3 -I tools/closure/clos.py <Module>` before relying on it.
- Never edit `.lake/packages/`. Do not copy base code into this repository without asking the
  orchestrator (it must be logged in `PROVENANCE.md`).

## Environment

```bash
export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"
```

`lake`/`lean` print harmless `getpwuid_r` and `could not canonicalize path` warnings.

- Compile one file: `lake env lean LQGMetricKPZ/Path/To/File.lean`
- Build one module: `lake build LQGMetricKPZ.Path.To.File`
- Full gate (orchestrator): `tools/check.sh` (`--quick` skips the build)
- Probes: `python3 -I tools/leanprobe.py axioms MODULE DECL` / `abi MODULE DECL`
- Disk is shared: check `df -h ~` before any large build.

## Layout

- `LQGMetricKPZ/Frozen/` — author-approved anchors, **one public declaration per file**, bound by
  `frozen-anchor-manifest.json`. **Read-only for everyone except the orchestrator, and only after an
  author ruling.**
- `LQGMetricKPZ/Internal/` — providers (implementation modules) below the anchors.
- `LQGMetricKPZ/Infrastructure/` — reusable, source-independent mathematics (Frostman's lemma,
  Hausdorff content, dyadic squares, Borel–Cantelli packaging, real-analysis lemmas).
- No root aggregator module (it would import draft anchors). `lake build` builds every module under
  `LQGMetricKPZ/` via a glob.
- **Not a Lean module project** (AUTO-1: the base is not modular). Files use plain `import`.
- Namespace `LQGMetricKPZ` (the base already uses `LQGMetric`).

## Approvals

Milestones roll over automatically. The orchestrator AUTO-approves obvious decisions (literal
transcriptions or convention choices with two fresh ACCEPT reviews, choices that follow earlier rulings
or base-formalization conventions, local errata with one unambiguous fix, conjunct splits without shared
witness, mechanical companions, re-routes that keep the statement), logging `AUTO-n` in ERRATA.md. All
remaining decisions go into **one packet per phase** (`review/approvals/<phase>.md`), asked as one
clickable question set. Never ask the author one item at a time; never ask "start the next milestone?".
AUTO never applies to anything weaker than the literal source. Push to the private repo after every
milestone commit; never make it public without asking.

## Agents

At most two subagents at once (Fable counts). Writers, extractors, auditors: Sonnet. Fable only for an
especially hard packet (normally one a Sonnet attempt failed on), never two at once. Audits always by a
fresh agent. Workers never spawn subagents of their own. Commit with explicit paths
(`git commit -- <paths>`); never `git add -A` / `git commit -a` while workers run.

## Hard rules (repeat verbatim in every worker brief; copy in `briefs/_hard_rules.md`)

1. Never edit a file under `LQGMetricKPZ/Frozen/`, `frozen-anchor-manifest.json`, `DEPGRAPH*.md`,
   `STATUS.md`, `ERRATA.md`, `PLAN.md`, `CLAUDE.md`, `PROVENANCE.md`, `lakefile.lean`, `lean-toolchain`,
   `lake-manifest.json`, or anything under `.lake/packages/`. If a frozen declaration looks wrong, stop
   and report.
2. No `sorry`, `admit`, `axiom`, `opaque` placeholders, `native_decide`, `implemented_by`, `@[extern]`,
   `unsafe`, or `set_option maxHeartbeats` (or any other heartbeat / recursion / debug override) anywhere
   in tracked files — never, not even for one command in a tracked file. Draft with `sorry` only in
   `.lake/probes/`. Unfinished work stays out of `LQGMetricKPZ/` or is reported as unfinished.
3. Never add a hypothesis to a source-facing statement to make a proof go through. A needed intermediate
   result is proved, not assumed. Conditional helpers get distinct names. A `Prop` package you define
   must come with a satisfiability (non-vacuity) lemma for the real objects.
4. Never import a frozen anchor that is in state `DRAFT_SORRY`, nor its provider module (see the
   manifest). Consume only sealed anchors, your own files, the base dependency, and Mathlib.
5. Plain Lean files (no `module` header). Start with imports, then a module docstring `/-! … -/`.
   `autoImplicit` and `relaxedAutoImplicit` are off project-wide.
6. At most 1500 lines per file. Split larger files.
7. Do not run `lake clean`, delete anything under `.lake/` except your own probes, or modify Mathlib or
   the dependency.
8. Do not commit; the orchestrator commits. Do not touch files you were not given.
9. Scratch and probe files go in `.lake/probes/` and are deleted after use.
10. Report exactly: files changed, approach, the exact commands run and their output, `#print axioms`
    for every new public theorem, and anything unproved or uncertain.
11. Do not spawn subagents.
12. Before defining a new global name, check it is not already used in this project or the imported
    dependency modules (duplicate names across modules block joint imports). Put new declarations in
    the `LQGMetricKPZ` namespace.
13. Objects defined in the base statement layer (`LQGMetric/Statement/`) are reused, never redefined.
    Base theorems may be used only if they are unconditional (no `Prop`-node hypotheses left open) or
    their open hypotheses are discharged by named base theorems; report which.

Gate note: no line of a tracked file may begin with the lowercase word `axiom`, `unsafe` or `opaque`,
even inside a docstring — `tools/check.sh` greps `^[[:space:]]*(axiom|unsafe|opaque)[[:space:]]`.
