# Extraction brief (slice workers)

You are a source-topology extraction worker for slice `<S>` of the proof dependency graph for Gwynne–Pfeffer,
*KPZ formulas for the Liouville quantum gravity metric* (arXiv:1905.11790). Follow
`~/.claude/skills/build-proof-dependency-graph/references/agent-packets.md` §1 (Extraction packet) exactly, together
with `graph/EXTRACTION_SPEC.md`. The spec is binding on: roots, corpus, conventions, rulings, external IDs, step
threshold, exclusions, the frozen-anchor table, slice ownership, canonical cross-slice IDs, and field rules. The node
schema is `~/.claude/skills/build-proof-dependency-graph/assets/DEPGRAPH.template.md`; the coverage schema is
`…/assets/DEPGRAPH_COVERAGE.template.md`. All paths are relative to `P = ~/lqg-metric-kpz`.

## What to read

- **The source** `source/paper.txt` (your slice in full; other ranges read-only as needed for statements you
  reference). Read formulas in the TeX `source/arxiv-src/metric-kpz-final.tex` (the transcript garbles them). Read the
  secondary TeX passages that the spec assigns to your slice (slice E: GHM15 §3.4 and §4, HMP10, DFG+19 Thm 1.7 and
  Prop 3.18; other slices: only to identify cited items).
- `ERRATA.md` and `graph/EXTRACTION_SPEC.md`.
- `graph/INVENTORY.md`, for your slice's items.
- The source audits `review/source-audit/S1–S3.md` covering your range, for `SOURCE_GAP` and repair notes.
- **Only to copy identity fields and source statements:** `graph/anchor-table.md`, and the frozen declaration files of the
  anchors your slice owns (`LQGMetricKPZ/Frozen/**`; read the statement only).

## What not to read

Do **not** read `LQGMetricKPZ/Internal/`, `LQGMetricKPZ/Infrastructure/`, `.lake/`, `review/plans/`, `review/approvals/`, `tools/ref/`, proof bodies,
Lean status, axioms, or `STATUS.md`. Do not seek Lean evidence.

## Output

Write exactly one file, `graph/packets/slice-<S>.md`, with three sections:
- `## Nodes`: node blocks in the template schema, with every field in template order, for every node you own. This
  includes the frozen anchors your slice owns according to `graph/anchor-table.md` (column "slice") and the external
  nodes first cited in your slice.
- `## Coverage`: one `ITEM:` record for **every** inventory item of your slice in `graph/INVENTORY.md`, using the
  coverage schema (ITEM, KIND, SOURCE, DISPOSITION, REASON, COVERAGE_STATUS: PROPOSED, EXTRACTOR, REVIEWER: -). Add
  items for unlabeled substantive claims and proof paragraphs, with ID form `inv:Lnnn:slug`.
- `## Report`: source ranges read; node and edge counts; coverage mapped/excluded counts; cross-slice edges (to
  canonical IDs you do not own); alternate routes; `SOURCE_GAP` nodes; new `ext:` IDs; an uncertainty list; confirmation
  that no Lean evidence was sought, no anchor ABI was edited or inferred, and no other file was changed.

## Rules

- Use `EXTRACTOR: extractor-<S>/sonnet`.
- Every DEPS/ROUTES entry has exactly one `EDGE:` line, citing the consumer's use site.
- Do not edit any other file, do not commit, do not run Lean, and do not spawn subagents.

Your final message: the `## Report` section verbatim.
