# lqg-metric-kpz

Lean 4 formalization of E. Gwynne and J. Pfeffer, *KPZ formulas for the Liouville quantum gravity metric*,
arXiv:1905.11790 (Trans. AMS).

Built on the Lean formalization of Gwynne–Miller, *Existence and uniqueness of the Liouville quantum gravity metric
for γ ∈ (0,2)* (arXiv:1905.00383), and its supporting papers, in
[leobon12/lean-formalizations](https://github.com/leobon12/lean-formalizations) (`LQGMetric`), used as an unmodified
Lake dependency.

**Status: complete.** All results of the paper (Theorems 1.3, 1.4, 1.5, 1.8, Corollaries 1.6, 1.7, 1.10, 1.11,
Remark 1.9, Proposition 2.5; 18 frozen theorems) are proved with no `sorry` and the standard axioms only, and each
was checked by an independent statement audit. See `RESULTS.md` for the paper → Lean map and the deviations from the
literal statements (whole-plane setting; random sets on a product space; conditional γ = √(8/3) statements).

- `LQGMetricKPZ/Frozen/` — the author-approved statements (one declaration per file, `frozen-anchor-manifest.json`).
- `LQGMetricKPZ/Internal/` — the proofs; `LQGMetricKPZ/Infrastructure/` — source-independent mathematics (Frostman's
  lemma for Borel sets, Riesz energies, Hausdorff content).
- `DEPGRAPH.md` — source dependency graph; `ERRATA.md` — rulings and repairs; `review/` — source and seal audits.

Build: `lake build` (Lean `v4.34.0-rc2`, Mathlib `a4c8ef0a`); full gate `tools/check.sh`.
