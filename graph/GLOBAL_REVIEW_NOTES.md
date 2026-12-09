# Global review notes (orchestrator)

Records that no fresh agent has reviewed in their final form. All slice reviews (A, B, C, E) have been applied
with `tools/apply_review.py` (no fix skipped). Records whose status is `PROPOSED` are listed by the linter; this
file lists the **orchestrator changes made after the slice reviews**, which the global reviewer must check.

## O1. Deleted records (slice E review F1, F8)
- `ghm15:version-unique` deleted as a duplicate of `aux:version-unique` (slice A). Its four consumers
  (`ghm15:lem3.13`, `ghm15:thm4.1.lower#reduce`, `ghm15:lem4.2#cm-shift`, `ghm15:lem4.2`) and
  `inv:ghm15:modification-convention` were re-pointed by reviewer-E's fixes F9, F19, F22, F23, F30.
- `ext:standard-kolmogorov-centsov` deleted (no consumer after F1), with its coverage item
  `inv:orch:ext:standard-kolmogorov-centsov`.

## O2. Cross-slice edits requested in slice E review §4
- `thm:1.5#proof-lower` (slice B): added DEP `red:normalize` with an EDGE at L856-L857 ((1.11) is for the
  normalized pure GFF and deterministic bounded X). `aux:version-unique` was *not* added: it is already a DEP of
  `thm:1.5.det` / `thm:1.5.indep`. Check this is sufficient.
- `lem:2.6#circleavg-continuity` (slice B): removed DEP/EDGE `hmp10:prop2.1` (the paper's "which itself follows
  from [HMP10, Prop 2.1]" at L905 explains GHM Lemma 3.13; the proof consumes only `ghm15:lem3.13`).
- **Not applied (decide):** E §4.3 asks to add `red:normalize` to `lem:2.3`. The orchestrator did not, because
  paper §2.1 (L574) fixes h as a whole-plane GFF with h_1(0) = 0, so Lemma 2.3 is a statement about the
  normalized pure GFF. Check that `lem:2.3`'s SOURCE_HYPOTHESES say this (and do not cite the GFF-plus-continuous
  `asm:setting` as its carrier), and that every consumer chain from a GFF-plus-continuous anchor passes through
  `red:normalize`.
- **Not applied (decide):** E §4.5 suggests `rem:1.9#exponents-countable` list the global-constant child of
  `dfg19:thm1.7.holder` directly.

## O3. Mechanical edits
- `thm:1.8.euclid#cover-to-dimension`: EDGE rationale `sum |S|^x` rewritten `sum abs(S)^x` (the `|` broke the
  EDGE field format). No semantic change.
- Coverage items added by reviewer-A (`inv:L557:footnote-5`, `inv:L553:notation`, `inv:L295:constant-choice`):
  KIND changed from the invalid `footnote`/`paragraph` to `claim`/`definition`/`claim`.
- Two coverage items added for reviewer-E's new externals: `inv:orch:ext:ds08-circleavg-cov-zero-boundary`,
  `inv:orch:ext:standard-bm-slln`.

## O4. Substantive reviewer changes to an adopted re-route (please check the mathematics)
- AUTO-16 pair-free route for GHM Lemma 3.15 (`ghm15:lem3.15#pairfree-*`, `#route-pairfree`, `#route-paper`,
  `#interpolate`): reviewer-E changed the discrete-good threshold to the paper's 2√(10r) (S3 §4.4 used 3√(10r),
  which leaves no slack for the additive C·o(1) of the interpolation), the first-term threshold to (1/2)√(10r)
  with variance ≤ 8, and made both routes conclude only the discrete-good event (the lemma then follows via
  `#interpolate` + `ghm15:lem3.13`). Verify the three thresholds add up and that `ghm15:lem3.15`'s DEPS make
  the interpolation step an AND-premise of the lemma, not part of a route.
- New `hmp10:lemA.3#alpha-zero` (α = 0 branch) and the zero-boundary covariance external
  `ext:ds08-circleavg-cov-zero-boundary`: check the consumers and that the α = 0 case is reached from `thm:1.5`.

## O5. Coverage records made by the orchestrator
- The 21 `inv:orch:*` items in `graph/packets/slice-X.md` (one per external/auxiliary node not named by any
  inventory item) are `PROPOSED`; review them like any other coverage item.
