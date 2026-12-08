# M0 survey S-B: Mathlib and sibling libraries for Hausdorff dimension, Frostman and probability tools

Scope: brief `briefs/M0-S-B-mathlib-hausdorff.md`. Read-only survey; no tracked file touched.
Mathlib `a4c8ef0a` (`.lake/packages/mathlib`), sibling `.lake/packages/lean-formalizations` @ `d9e0f7d`
(source read only, never built).

Legend. **[P]** = signature printed by `#check` against the built Mathlib (probe, deleted). **[R]** = read
in source only (sibling files, or Mathlib lines read but not elaborated). **FOUND / PARTIAL / MISSING**
as in the brief. Mathlib names are fully qualified where the namespace is not obvious. All Mathlib
files here use the `module` header; plain (non-module) project files can import them without change.

Every sibling name below lives in the base's own namespaces (`InteractingSLE.Dimension`,
`QuantumZipper...`, `ReflectedGMS`). None of them clashes with `LQGMetricKPZ.*`. Note that
`IsFrostman` is defined 4 times in the sibling (`QuantumZipper`, `QuantumZipper.TwoPoint`, ...), so
**do not import those modules just for the name**; define `LQGMetricKPZ.IsFrostman` ourselves.

---------------------------------------------------------------------------------------------------

## 0. Verdict table

| # | Item | Status | Where |
|---|------|--------|-------|
| 1a | `dimH` def, `dimH_mono`, countable stability, `dimH_le*`, `μH` link | FOUND [P] | Mathlib `Topology/MetricSpace/HausdorffDimension.lean` |
| 1b | Hölder / Lipschitz / bi-Lipschitz image bounds, local versions | FOUND [P] | same file |
| 1c | `dimH ℂ = 2`, open sets have dim 2, finite dimension of everything in ℂ | FOUND [P] | `Real.dimH_*` |
| 1d | Hausdorff content (δ = ∞) as a named object, `content = 0 ↔ μH = 0`, ball covers | PARTIAL | `OuterMeasure.mkMetric'.pre m ⊤` is the content; link lemmas MISSING (≈ 100 lines) |
| 1e | Paper's ball-content dimension = `dimH` (AUTO-2 lemma) | MISSING | ≈ 120 lines |
| 1f | Transport along `ContMetric.pt : ℂ → D.Space` | PARTIAL | Hölder direction FOUND; inverse direction needs `SecondCountableTopology D.Space` (MISSING, ≈ 40 lines) |
| 2a | Mass distribution principle | FOUND [P] (as `Measure.le_hausdorffMeasure`); ball form proved in a probe in ≈ 50 lines | Mathlib |
| 2b | Frostman, any form | MISSING (Mathlib and all of the sibling; only `IsFrostman` as a *hypothesis predicate*) | |
| 2c | Dyadic nets, net content, increasing sets lemma, Davies, energy/capacity dimension | MISSING (sibling has dyadic squares and box counting only: `dimH ≤` direction) | |
| 2d | Choquet capacitability | MISSING; the Suslin-scheme half is FOUND as reusable lemmas in the sibling | `QuantumZipper/Proofs/Thm18/G4CMeasLusin.lean` |
| 2e | `AnalyticSet`, Lusin–Souslin, Borel ⇒ analytic, inner regularity | FOUND [P] | Mathlib |
| 2f | Compactness of finite measures on a compact space, Portmanteau | FOUND [P] | Mathlib `Measure/Prokhorov.lean`, `Portmanteau.lean` |
| 3 | Thick points, perfect thick points, GHM Thm 4.1, HMP Thm 1.2 | MISSING everywhere (only HMP Prop 2.1 log-growth of the *free-boundary/wedge* circle averages) | |
| 4 | Probability toolkit | FOUND except a ready-made Gaussian tail lemma (≈ 12 lines, probed) | Mathlib |
| 5 | Real-analysis helpers | FOUND | Mathlib |

**Recommended Frostman route for Borel `A ⊂ ℂ`: see §2.7. Size ≈ 2,500–3,500 lines in
`LQGMetricKPZ/Infrastructure/`, about 1,000 of them low-risk (compact Frostman), the rest dominated by
one classical but technical lemma (increasing sets lemma for net content), which is the single
high-risk item.**

---------------------------------------------------------------------------------------------------

## 1. Hausdorff dimension

All of these are in `Mathlib/Topology/MetricSpace/HausdorffDimension.lean` (namespace
`MeasureTheory` for `dimH`, root for the lemmas) with `X Y` `EMetricSpace` unless stated.

### 1.1 Definition and basic properties [P]

- `MeasureTheory.dimH {X} [EMetricSpace X] (s : Set X) : ℝ≥0∞` (defined through `μH[d]` after `borelize`; no
  `MeasurableSpace` instance is needed to state it).
- `dimH_def : [MeasurableSpace X] [BorelSpace X] → dimH s = ⨆ (d : ℝ≥0) (_ : μH[↑d] s = ∞), ↑d`.
- `dimH_eq_iInf : dimH s = ⨅ (d : ℝ≥0) (_ : μH[↑d] s = 0), ↑d`.
- `dimH_mono : s ⊆ t → dimH s ≤ dimH t`.
- Countable stability: `dimH_iUnion {ι : Sort*} [Countable ι] (s : ι → Set X) : dimH (⋃ i, s i) = ⨆ i, dimH (s i)`;
  also `dimH_bUnion (hs : s.Countable) (t)`, `dimH_sUnion`, `dimH_union : dimH (s ∪ t) = max ..`,
  `dimH_countable`, `dimH_finite`, `dimH_singleton`, `dimH_empty`, `dimH_subsingleton`.
- Threshold lemmas (all `[MeasurableSpace X] [BorelSpace X]`):
  - `dimH_le {d : ℝ≥0∞} (H : ∀ d' : ℝ≥0, μH[d'] s = ∞ → ↑d' ≤ d) : dimH s ≤ d`
  - `dimH_le_of_hausdorffMeasure_ne_top {d : ℝ≥0} : μH[↑d] s ≠ ∞ → dimH s ≤ ↑d`
  - `le_dimH_of_hausdorffMeasure_eq_top : μH[↑d] s = ∞ → ↑d ≤ dimH s`
  - `le_dimH_of_hausdorffMeasure_ne_zero {d : ℝ≥0} : μH[↑d] s ≠ 0 → ↑d ≤ dimH s`
  - `hausdorffMeasure_of_lt_dimH : ↑d < dimH s → μH[↑d] s = ∞`
  - `hausdorffMeasure_of_dimH_lt : dimH s < ↑d → μH[↑d] s = 0`
  - `dimH_of_hausdorffMeasure_ne_zero_ne_top`, `measure_zero_of_dimH_lt (h : μ ≪ μH[d])`
- Local behaviour: `exists_mem_nhdsWithin_lt_dimH_of_lt_dimH`, `bsupr_limsup_dimH`, `iSup_limsup_dimH`.

### 1.2 Images under Hölder / Lipschitz maps [P]

- `HolderOnWith.dimH_image_le {C r : ℝ≥0} {f : X → Y} {s} (h : HolderOnWith C r f s) (hr : 0 < r) :
  dimH (f '' s) ≤ dimH s / ↑r`; global `HolderWith.dimH_image_le`, `HolderWith.dimH_range_le`.
- `dimH_image_le_of_locally_holder_on [SecondCountableTopology X] {r : ℝ≥0} {f : X → Y} (hr : 0 < r)
  {s : Set X} (hf : ∀ x ∈ s, ∃ C : ℝ≥0, ∃ t ∈ 𝓝[s] x, HolderOnWith C r f t) : dimH (f '' s) ≤ dimH s / ↑r`;
  `dimH_range_le_of_locally_holder_on`.
- Lipschitz: `LipschitzOnWith.dimH_image_le`, `LipschitzWith.dimH_image_le`,
  `dimH_image_le_of_locally_lipschitzOn`, `dimH_range_le_of_locally_lipschitzOn`.
- Anti-Lipschitz / isometry / continuous linear equivalence: `AntilipschitzWith.dimH_preimage_le`,
  `AntilipschitzWith.le_dimH_image`, `Isometry.dimH_image`, `Isometry.dimH_preimage`,
  `IsometryEquiv.dimH_image / dimH_preimage / dimH_univ`, `ContinuousLinearEquiv.dimH_image / dimH_preimage`.
- Measure level: `HolderOnWith.hausdorffMeasure_image_le (h) (hr : 0 < r) {d} (hd : 0 ≤ d) :
  μH[d] (f '' s) ≤ C ^ d * μH[r * d] s` (Hausdorff.lean), `hausdorffMeasure_smul₀` (scaling, [P]:
  `μH[d] (r • s) = ‖r‖₊ ^ d • μH[d] s`).

### 1.3 `ℂ = ℝ²` [P]

- `Real.dimH_univ_eq_finrank (E) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
  dimH (univ : Set E) = ↑(Module.finrank ℝ E)`; with `Complex.finrank_real_complex : finrank ℝ ℂ = 2`.
  Probe: `example : dimH (univ : Set ℂ) = 2 := by rw [Real.dimH_univ_eq_finrank]; simp` compiles.
- `Real.dimH_of_mem_nhds`, `Real.dimH_of_nonempty_interior : (interior s).Nonempty → dimH s = ↑(finrank ℝ E)`
  (this is "open sets have dimension 2"), `Real.dimH_lt_top s`, `Real.dimH_ne_top s : dimH s ≠ ⊤`
  (so `dimH s ≤ 2` after `Real.dimH_univ_eq_finrank` and `dimH_mono`; no separate "≤ 2" lemma).
- `MeasureTheory.hausdorffMeasure_prod_real : μH[2] = volume` on `ℝ × ℝ` [P], `hausdorffMeasure_pi_real`,
  `isAddHaarMeasure_hausdorffMeasure` [P]. (On `ℂ` with the Euclidean norm, `μH[2]` is a Haar measure,
  hence a constant multiple of `volume`; the sibling does this for `Plane` in
  `ReflectedGMS/MeasureTheory/HausdorffPlane.lean`, `volume_eq_zero_of_hausdorffMeasure_one` [R]. Not
  needed for KPZ.)

### 1.4 Covers, content, "Σ rᵢ^d small ⇒ μH = 0" [P]/[R]

- `MeasureTheory.Measure.hausdorffMeasure_apply (d) (s) : μH[d] s = ⨆ r, ⨆ (_ : 0 < r), ⨅ t, ⨅ (_ : s ⊆ ⋃ n, t n),
  ⨅ (_ : ∀ n, ediam (t n) ≤ r), ∑' n, ⨆ (_ : (t n).Nonempty), ediam (t n) ^ d` [P].
- **The upper-bound tool**: `Measure.hausdorffMeasure_le_liminf_tsum (d) (s) {l : Filter β} (r : β → ℝ≥0∞)
  (hr : Tendsto r l (𝓝 0)) (t : (n : β) → ι n → Set X) (ht : ∀ᶠ n in l, ∀ i, ediam (t n i) ≤ r n)
  (hst : ∀ᶠ n in l, s ⊆ ⋃ i, t n i) : μH[d] s ≤ liminf (fun n => ∑' i, ediam (t n i) ^ d) l` [P], and the
  `..._sum` (finite index) version. This is exactly "covers with Σ small ⇒ `μH = 0` ⇒ `dimH ≤ d`" and is
  used by the sibling for box counting (§2.4). Together with `dimH_le_of_hausdorffMeasure_ne_top` or
  `hausdorffMeasure_of_dimH_lt` it gives the covering arguments of Thm 1.5 upper bound / (1.11).
- Content: **no `hausdorffContent` in Mathlib** (`grep` over all of Mathlib: no hit) and none in the sibling. But
  the content *is* definable from the Mathlib constructor: `MeasureTheory.OuterMeasure.mkMetric'.pre
  (m : Set X → ℝ≥0∞) (r : ℝ≥0∞) : OuterMeasure X` with `r = ⊤`, `m := fun s => ediam s ^ d`
  (API: `mkMetric'.le_pre`, `pre_le`, `mono_pre`, `tendsto_pre`) [P]. Missing glue:
  - (a) `μH[d] s = 0 ↔ pre (ediam · ^ d) ⊤ s = 0` (⇒ by `hausdorffMeasure_apply`; ⇐ by the cover lemma),
    ≈ 80–100 lines;
  - (b) the same for covers by **balls with centres in s**, see §1.5.

### 1.5 The paper's ball-content dimension equals `dimH` (AUTO-2 lemma) — MISSING, ≈ 100–150 lines

The paper (`paper.txt:L303–309`): `C^Δ(X,D) = inf{Σ rⱼ^Δ : cover of X by D-balls of radii rⱼ}`, `dim = inf{Δ : C^Δ = 0}`,
for the metric space `(X, D|_X)`. Route: for `X ⊆ Y` metric, (i) a ball in `X` of radius `r` has `ediam ≤ 2r`
(`hausdorffMeasure_le_liminf_tsum`); (ii) a set `S ⊆ X` with `ediam S = e` lies in the ball `B_X(x, (1+η) e)` for any
`x ∈ S`, `η > 0` (handle `ediam = 0` by a tiny positive radius `ε 2^{-j}`). Then `C^Δ(X) = 0 ⇔ μH[Δ] X = 0`, so
the two dimensions agree. Use the subtype isometry `isometry_subtype_coe.dimH_image` (as used inside Mathlib
for `Convex.dimH_eq_finrank_vectorSpan`) to pass between "dimension of the metric space `(X, D)`" and
"`dimH X` inside `D.Space`".

### 1.6 Transport across `ContMetric.Space D` (type synonym `ℂ` with metric `D`)

Base facts [R] (`LQGMetric/Statement/Metric.lean:73–82`): `def ContMetric.Space (_D) : Type := ℂ`,
`def ContMetric.pt (D) : ℂ → D.Space := id`, `instance (D) : MetricSpace D.Space` with `dist x y := D.1 (x, y)`.
So Mathlib's `dimH` applies directly to `D.Space` (every `MetricSpace` is an `EMetricSpace`), and
`dimH (D.pt '' X)` is the paper's quantum dimension. Recipe:

1. **Euclidean → quantum**, `D.pt : ℂ → D.Space` locally Hölder (DFGPS Thm 1.7 / Remark 1.9):
   `dimH_image_le_of_locally_holder_on (hr : 0 < r) (hf : ∀ x ∈ s, ∃ C, ∃ t ∈ 𝓝[s] x, HolderOnWith C r D.pt t)`
   needs `SecondCountableTopology ℂ` only (instance exists). `HolderOnWith C r f t` is the pointwise
   `∀ x ∈ t, ∀ y ∈ t, edist (f x) (f y) ≤ C * edist x y ^ (r : ℝ)`. Result: `dimH (D.pt '' s) ≤ dimH s / r`.
2. **Quantum → Euclidean**, the map `(D.pt)⁻¹ : D.Space → ℂ` (same underlying function `id`): the
   Mathlib lemma needs `[SecondCountableTopology D.Space]`, which is **not provided** by the base's
   instance. MISSING, ≈ 40 lines: show `D.Space ≃ₜ ℂ` from `IsContinuousMetric` (`d` continuous gives
   "D-balls are Euclidean-open", `euclidean_of_small` gives the converse; both fields exist in
   `IsContinuousMetric`) then `Homeomorph.secondCountableTopology`. (Mathlib's metric-space
   `TopologicalSpace` on `D.Space` is the one induced by `dist`; it is *not* syntactically the Euclidean one,
   so an explicit homeomorphism is needed. This is S-A territory; flagged here because the Hölder transfer
   depends on it.) Alternatively use the global version `HolderWith.dimH_image_le`, which has no
   second-countability hypothesis, on compact pieces made by `dimH_iUnion` over `closedBall 0 n`, via
   restricting to subtypes with `isometry_subtype_coe`; the locally Hölder lemma is shorter.
3. Mathlib has no "bi-Hölder ⇒ dimension ratio" lemma, only the two one-sided image bounds; the paper's
   (1.13) is therefore used twice.

---------------------------------------------------------------------------------------------------

## 2. Frostman, mass distribution, capacities, analytic sets

### 2.1 Mass distribution principle — FOUND [P]

`MeasureTheory.Measure.le_hausdorffMeasure {X} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] (d : ℝ)
(μ : Measure X) (ε : ℝ≥0∞) (h₀ : 0 < ε) (h : ∀ s : Set X, ediam s ≤ ε → μ s ≤ ediam s ^ d) : μ ≤ μH[d]`.
This *is* the mass distribution principle (Mathlib's `mkMetric` maximality). Probe (compiled, no `sorry`, deleted):

```
theorem mdp (μ : Measure ℂ) {d : ℝ} (hd : 0 < d) {C : ℝ≥0∞} (hC : C ≠ ⊤) (hC0 : C ≠ 0)
  (h : ∀ x : ℂ, ∀ r : ℝ, 0 < r → r ≤ 1 → μ (closedBall x r) ≤ C * ENNReal.ofReal r ^ d) : μ ≤ C • μH[d]
theorem le_dimH_of_frostman (μ : Measure ℂ) {d : ℝ≥0} (hd : 0 < d) {C} (hC : C ≠ ⊤) (hC0 : C ≠ 0)
  (h : ∀ x r, 0 < r → r ≤ 1 → μ (closedBall x r) ≤ C * ENNReal.ofReal r ^ (d:ℝ)) {A} (hA : μ A ≠ 0) :
  (d : ℝ≥0∞) ≤ dimH A
```

Proof shape (≈ 50 lines): any `s` with `ediam s ≤ 1` lies in `closedBall x (ediam s).toReal` for `x ∈ s`;
the case `ediam s = 0` uses `μ s ≤ C * r^d → 0` as `r ↓ 0`; then scale by `C⁻¹` and apply
`le_hausdorffMeasure`; finish with `le_dimH_of_hausdorffMeasure_ne_zero`. So the **easy half of the use of a
Frostman measure** (a Frostman measure charging `A` bounds `dimH A` from below) costs nothing. The paper's
Thm 1.5 lower bound and (1.8) lower bound do not need this half, they need the *hard* half (existence).

### 2.2 Frostman's lemma (existence) — MISSING

- Mathlib: `grep -rniE "frostman|mass distribution|capacitab|Davies|increasing sets|Choquet"` over all of
  `Mathlib/` returns only a hit in `Geometry/Convex/ConvexSpace/Defs.lean` (unrelated). No Frostman,
  no energy dimension, no Riesz capacity.
- Sibling (`grep -rliE frostman`): 170 files. All of them use "Frostman" as a **hypothesis predicate**
  `IsFrostman ν α C := ∀ w r, 0 < r → (ν (closedBall w r)).toReal ≤ C * r ^ α` (QuantumZipper, SmallGammaGeodesics
  Variance) to bound potentials/energies of given measures (circle measures, occupation measures). None
  constructs a Frostman measure on a set of positive dimension. `QuantumZipper/Proofs/GFF/FrostmanReg.lean`
  (`ae_tendsto_integral_avgReg_frostman`, ...) is a *regularization theorem for the zero-boundary/free-boundary GFF
  evaluated on a Frostman measure*; it is not Hausdorff-dimension machinery, and its closure is large.
- Sibling `ReflectedGMS/GeomTop/ValidGeneralBorelHausdorff.lean` (245 lines, `H¹`-null closure ⇔ finite rational-ball
  covers; compact `H¹`-null sets have countable covers with `Σ diam < ε/4` and finite subcovers) and
  `ReflectedGMS/MeasureTheory/HausdorffPlane.lean` are specific to H¹ and `Plane` and not reusable for Frostman.
- No sibling file contains net measures, dyadic content, increasing sets lemma, Davies' theorem, Hausdorff content,
  capacity in the Choquet sense (`Capacity.lean` in `InteractingSLE/Foundations/Loewner` is half-plane capacity of
  hulls, unrelated), `Suslin`/`Souslin` (only Mathlib's `AnalyticSet`, `Lusin`).

### 2.3 What the sibling does provide (all `[R]`, import closure = Mathlib only unless stated)

| Item | File (import closure) | Content |
|------|----------------------|---------|
| dyadic squares, box counting | `InteractingSLE/Spec/Dimension/BoxCounting.lean` (254 lines; imports only Mathlib) | `InteractingSLE.Dimension.dyadicSquare (n) (k : ℤ × ℤ) : Set ℂ` (closed square `[k₁,k₁+1]×[k₂,k₂+1]·2⁻ⁿ`), `dyadicCenter`, `dyadicHits n A`, `dyadicCount n A`, `mem_dyadicSquare_floor`, `ediam_dyadicSquare_le`, `dyadicHits_finite (hA : IsBounded A)`, `subset_iUnion_dyadicHits`, `card_dyadicBox_le`, and **`dimH_le_of_eventually_dyadicCount_le {A} {d} (hd : 0 ≤ d) (h : ∀ᶠ n in atTop, (dyadicHits n A).Finite ∧ (dyadicCount n A : ℝ) ≤ ((2:ℝ)^n)^d) : dimH A ≤ ENNReal.ofReal d`**. Useful for dyadic-grid *upper* bounds. Closed squares and `ℤ×ℤ` indexing, so it is not a tree; for Frostman prefer a fresh half-open version in `LQGMetricKPZ`. |
| Suslin scheme on `ℕ → ℕ` (cylinders, boxes, compactness of `⋂ closure`) | `QuantumZipper/Proofs/Thm18/G4CMeasLusin.lean` (238 lines; imports `Mathlib.MeasureTheory.Constructions.Polish.Basic`, `Measure.WithDensityFinite`, `Analysis.SpecificLimits.Basic`, `Topology.Sequences` only; namespace `QuantumZipper.Thm18Asm.G4Core`) | `lusinCyl k m`, `lusinBox m`, `lusinBox_isCompact`, `lusinCyl_eq_iUnion`, `lusinCyl_mono_update`, `lusinCyl_antitone`, `lusinSeq`, `lusinLim`, `lusinSeq_agree`, **`lusin_iInter_closure_subset [T2Space X] [FirstCountableTopology X] {f : (ℕ→ℕ) → X} (hf : Continuous f) (m) : (⋂ k, closure (f '' lusinCyl k m)) ⊆ f '' lusinBox m`** (unconditional), `lusin_step`, `lusin_inner` (the measure-specific parts, using only: monotone continuity from below on arbitrary sets and from above on closed sets of finite measure), and `analyticSet_nullMeasurableSet`. This is the exact skeleton of the capacitability argument (Kechris 30.13) for an abstract capacity, see §2.7. |
| Lusin: analytic ⇒ null-measurable | same file; wrapper `InteractingSLE/Foundations/Measure/AnalyticUniversal.lean` (imports `LQGMetric.Meas.UM`, heavier) | not Choquet; **no capacitability** |
| `IsFrostman` as hypothesis | many (QuantumZipper) | irrelevant for construction |

Rule 13 note: `lusin_iInter_closure_subset` and the cylinder API are unconditional (no `Prop` node
hypotheses), so importing them is allowed (check `tools/closure/clos.py` first; expected cost ≈ none beyond
Mathlib, since the file imports only Mathlib). Copying the generalised `lusin_inner` would be logged in PROVENANCE.

### 2.4 Analytic sets, regularity, weak limits in Mathlib [P] (all FOUND)

- `MeasureTheory.AnalyticSet (s)` (`irreducible_def`: `s = ∅ ∨ ∃ f : (ℕ→ℕ) → α, Continuous f ∧ range f = s`),
  `analyticSet_iff_exists_polishSpace_range`, `AnalyticSet.image_of_continuous`, `AnalyticSet.iUnion`,
  `AnalyticSet.iInter`, `AnalyticSet.preimage`, `AnalyticSet.measurableSet_of_compl`, `AnalyticSet.measurablySeparable`
  (Lusin separation), `IsClosed.analyticSet`, **`MeasurableSet.analyticSet [PolishSpace α] [BorelSpace α] :
  MeasurableSet s → AnalyticSet s`** (Borel ⇒ analytic, so no Lusin–Souslin step is needed for A Borel in ℂ),
  `measurableSet_range_of_continuous_injective`, `MeasurableSet.image_of_continuousOn_injOn`. File
  `MeasureTheory/Constructions/Polish/Basic.lean`.
- Inner regularity: `MeasureTheory.Measure.InnerRegular`, `InnerRegularCompactLTTop`, `WeaklyRegular`, `Regular`
  (`Measure/Regular.lean`); `MeasurableSet.exists_isCompact_lt_add`, `exists_isCompact_not_null`. Finite Borel
  measures on `ℂ` (Polish) are inner regular by instance. (Therefore **no Choquet step is needed on the measure
  side**: for a fixed measure `μ` and Borel `A`, `μ(A) = sup_{K ⊆ A compact} μ(K)`.)
- Weak limits: `isCompact_setOfPred_finiteMeasure_le_of_compactSpace (E) [CompactSpace E] (C : ℝ≥0) :
  IsCompact {μ : FiniteMeasure E | μ.mass ≤ C}` (Banach–Alaoglu/Riesz–Markov, `Measure/Prokhorov.lean`),
  `isCompact_closure_of_isTightMeasureSet` (Prokhorov for `ProbabilityMeasure`, T2),
  `FiniteMeasure.limsup_measure_closed_le_of_tendsto`, `ProbabilityMeasure.le_liminf_measure_open_of_tendsto`,
  `ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto`, `tendsto_of_forall_isOpen_le_liminf`
  (`Measure/Portmanteau.lean`). Compactness is for *filters/ultrafilters* (no sequential extraction needed;
  the Portmanteau lemmas are stated for an arbitrary filter `L`).

### 2.5 Hausdorff-measure facts we still need and that are MISSING (small)

- `μH[d] K > 0` for compact `K` implies `H^d_∞` content `> 0` (contrapositive of §1.4a), ≈ 100 lines.
- Finite-open-cover form of Hausdorff content for compact sets (needed for upper continuity on decreasing
  compacts, §2.7), ≈ 150 lines.
- `dimH A > d ⇒ μH[d] A = ∞ ≠ 0` is `hausdorffMeasure_of_lt_dimH` [P].

### 2.6 What the paper needs (GHM15 §4, tex L1231–1451) and what the mathematics is

[GHM15 L1259] reduces to `A` closed by "[peres-fractal, Thm B.2.5]: for each `d < dim_H A` there is a closed
`A' ⊂ A` with `dim_H A' ≥ d`" (this is the Borel ⇒ compact step: Davies/Howroyd, here `A ⊂ B_R(0)`, so the
closed set is compact), and then [GHM15 L1406] uses Frostman [peres-bm, Thm 4.30] for closed sets: a Borel
probability measure `μ` on `A` with `μ(B) ≤ C diam(B)^d`. Target interface (statement we need):

```
theorem frostman_borel {A : Set ℂ} (hA : MeasurableSet A) {d : ℝ≥0} (hd0 : 0 < d) (hd : (d : ℝ≥0∞) < dimH A) :
  ∃ (μ : Measure ℂ) (K : Set ℂ), IsProbabilityMeasure μ ∧ IsCompact K ∧ K ⊆ A ∧ μ Kᶜ = 0 ∧
    ∃ C : ℝ≥0, ∀ x : ℂ, ∀ r : ℝ, 0 < r → μ (closedBall x r) ≤ C * ENNReal.ofReal r ^ (d : ℝ)
```
(`d ≥ 0` case: use `d = 0`-free statement by the author's convention of the cases `α²/2 = dim A`; the
degenerate `d = 0` needs only a Dirac mass.) The statement is *not* provable from Mathlib+sibling as is and,
by the mass distribution principle (§2.1), would give `dimH A ≥ d` in return.

### 2.7 Recommended route for Frostman on Borel `A ⊂ ℂ`

Two independent halves.

**S1. Compact Frostman (classical dyadic mass-distribution construction, Mattila Thm 8.8 / Mörters–Peres
Thm 4.27 in tree form). Risk low–medium, ≈ 900–1,200 lines.**

Statement: `K ⊂ ℂ` compact, `μH[d] K ≠ 0` (or `d < dimH K`) ⇒ ∃ nonzero finite measure `μ`, `μ Kᶜ = 0`,
`μ (closedBall x r) ≤ C r^d` for all `x`, `r ∈ (0, 1]`.

1. (≈ 100 lines) Reduce to `K ⊆ [0,1)²` by countable stability (`measure_iUnion_null`, unit lattice squares and
   `hausdorffMeasure` translation invariance `Measure.hausdorffMeasure_image`/isometry `x ↦ x - k`).
2. (≈ 350–450 lines) **Finite-level mass distribution.** Half-open dyadic squares `Q_n(k)`, children
   `k ↦ (2k + ε)`, `ε ∈ {0,1}²`, with level-`N` hit squares `H_N = {Q : Q ∩ K ≠ ∅}`. Define upward
   `w_N(Q) = |Q|^d` on `H_N`, `w_n(Q) = min(|Q|^d, Σ_{children} w_{n+1})` for `n < N`
   (`Nat.decreasingInduction`/downward recursion) and downward `m(Q₀) = w₀(Q₀)`,
   `m(child) = m(Q) · w(child) / Σ w(children)` (`0` if the sum is `0`). Properties: `m(Q) ≤ w(Q) ≤ |Q|^d` for
   all `n ≤ N`, `Σ_{level n} m = w₀(Q₀)`. Put `μ_N = Σ_{Q ∈ H_N} m(Q) · δ_{x_Q}` with `x_Q ∈ Q ∩ K`
   chosen: `μ_N(Q') = m(Q') ≤ |Q'|^d` for every half-open `Q'` of level `≤ N`, and `μ_N` lives on `K`.
   (No measure-theory beyond finite sums; the `min` recursion is the finite max-flow/min-cut duality, which
   is why no flow theorem is needed.)
3. (≈ 100–150 lines) **Mass lower bound**: `w₀(Q₀) = inf` over covers of `K` by dyadic squares of levels `≤ N` of
   `Σ side^d` (induction on levels), `≥ 2^{-d/2} · H^d_∞(K) > 0` from `μH[d] K ≠ 0` via §2.5/§1.4a, uniformly in `N`.
4. (≈ 200 lines) **Weak limit**: `μ_N` as `FiniteMeasure ↥K` with `mass ≤ 1`; cluster point along an ultrafilter
   through `isCompact_setOfPred_finiteMeasure_le_of_compactSpace ↥K 1`; mass is continuous
   (`FiniteMeasure.continuous_mass`, hence limit mass `≥ c > 0`); for open `U`:
   `μ(U) ≤ liminf μ_N(U)` via `FiniteMeasure.limsup_measure_closed_le_of_tendsto` applied to `Uᶜ` plus mass
   convergence (or normalise to `ProbabilityMeasure` and use `le_liminf_measure_open_of_tendsto` directly).
5. (≈ 150 lines) **Balls**: `ball(x, r)` with `2^{-n-1} < r ≤ 2^{-n}` is covered by at most 4 half-open squares of
   level `n` (or 9 of level `n+1`), so `μ(ball) ≤ 4 · 2^{-nd} ≤ 4 (2r)^d`; push forward `↥K → ℂ` by
   `Measure.map Subtype.val`; conclude `μ(closedBall x r) ≤ C r^d` with `C = 4 · 2^{d}` (use open ball of radius
   `2r` for the closed ball). The mass distribution principle of §2.1 gives the converse for free.

Reusable: `BoxCounting` only for upper bounds elsewhere; write the tree in the project (index type `ℤ × ℤ` with
`Nat`-level, or `Fin 2 × Fin 2` children).

**S2. Borel (analytic) ⇒ compact subset of positive content (Davies / Rogers / Howroyd). Risk HIGH.
≈ 1,500–2,300 lines, driven by one lemma.**

Goal: `A ⊆ [0,1)²` analytic with `μH[d] A ≠ 0` ⇒ ∃ compact `K ⊆ A` with `μH[d] K ≠ 0`.
Ingredients:

- **S2a. Suslin scheme (≈ 250–300 lines, low risk).** Write `A = range f`, `f : (ℕ → ℕ) → ℂ` continuous
  (`AnalyticSet`). Re-use the sibling's cylinder machinery verbatim (`lusinCyl`, `lusinBox`,
  `lusin_iInter_closure_subset`, `lusinSeq`), re-prove the abstract `lusin_step`/`lusin_inner` for a set function
  `c : Set ℂ → ℝ≥0∞` (the original proves them for a finite measure; they use only (I) monotone continuity from
  below along increasing unions of arbitrary sets and (D) continuity from above along decreasing closed sets).
- **S2b. Upper continuity (D) for the Hausdorff content on decreasing compacts (≈ 150 lines, low risk).**
  For `c = H^d_∞` with arbitrary covering sets: if `K_k ↓ K` compact and `Σ diamᵢ^d ≤ c(K) + ε` covers `K`,
  replace each set by an open neighbourhood of diameter `diamᵢ + ε2^{-i}`, take a finite subcover, then
  `K_k` lies inside it for large `k` (compactness). **Caveat found while checking**: for the dyadic *closed-cube*
  content exact (D) fails (an open neighbourhood of a dyadic cube is not covered by one cube of the same
  size, constant-factor loss), so use `H^d_∞` for (D).
- **S2c. Increasing sets lemma (I) (the hard part, ≈ 700–1,500 lines, unknown).** For the **dyadic net content**
  `M^d(E) = inf{Σ |Q_i|^d : E ⊆ ⋃ Q_i, Q_i half-open dyadic squares}`, any increasing
  `E_k ↑ E` of *arbitrary* sets satisfies `M^d(E) = sup_k M^d(E_k)` (Davies 1952; Rogers, *Hausdorff measures*,
  Thm 52; Howroyd 1995 for complete separable metric spaces; Mattila, *Geometry of Sets and Measures*, §8
  (Frostman for Borel sets and the increasing-sets lemma). Theorem numbers quoted from memory, to be
  pinned in the M1 source audit.) Pitfalls checked while preparing this survey:
  - It does **not** follow from finite-level continuity: the truncated contents `M_m(E)` (covers by squares of
    level `≤ m`; they depend only on the level-`m` squares met by `E`, so are exactly continuous along
    increasing and decreasing-compact sequences, by finiteness) satisfy
    `lim_m M_m(E) = ` content of the *closure*, e.g. `E = ℚ²∩[0,1)²` has `M(E) = 0` but `lim_m M_m(E) = 1`.
    So exchanging `lim_k` and `lim_m` is exactly the content of the lemma.
  - A naive "pass to a limit of ε-optimal covers" argument fails because points may be covered by cubes whose
    levels tend to infinity along the sequence; the published proofs handle this by a careful tree/stopping
    argument that I did not reconstruct. This is the item where a design spike should reproduce the proof in
    prose first, then plan the Lean (it is the PLAN's "Borel Frostman / Davies step", Fable candidate).
  - Only **positivity** is needed downstream, not the sharp constant; comparability `H^d_∞ ≤ M^d ≤ 2^{?} H^d_∞`
    (a set of diameter `e` lies in ≤ 4 dyadic squares of side `≤ e` ... of side in `[e, 2e)`) is cheap (≈ 100 lines) and
    lets (I) for `M^d` and (D) for `H^d_∞` be combined: the compact `K = f(box m)` obtained in S2a satisfies
    `H^d_∞(K) = lim_k H^d_∞(closure f(cyl_k)) ≥ lim_k M^d(closure f(cyl_k)) / C ≥ M^d(A)/C - δ > 0`
    (use `M^d(closure B) ≥ M^d(B)` and the choice of bounds from (I) at each Suslin step).
- **S2d. Glue (≈ 100–150 lines).** `MeasurableSet.analyticSet`, `dimH A > d ⇒ μH[d] A = ∞ ≠ 0`
  (`hausdorffMeasure_of_lt_dimH`), then `μH[d] K ≠ 0 ⇒ H_∞ > 0` (§2.5) and S1.

**Size estimate.** S1 ≈ 900–1,200; S2a–b, d ≈ 500–600; S2c 700–1,500; content/ball-dimension glue (§1.4–1.5)
≈ 250. Total ≈ 2,400–3,600 lines, central estimate 3,000, in 5–7 files of ≤ 600 lines, all in
`LQGMetricKPZ/Infrastructure/` (Frostman, Content, DyadicTree, NetContent, IncreasingSets, Suslin).

**Recommended plan.** (1) Sonnet writes S1 and the §1.4–1.5/§2.5 glue now (self-contained, standard). (2) One M1
design spike (Fable candidate) writes the prose proof of S2c from Rogers/Howroyd/Mattila with an explicit
Lean-friendly induction (probing the finite-level statement first). (3) S2a/S2b/S2d by Sonnet in parallel with S2c.
Dependency order: S1 is independent of S2 until the final glue. Fallback if S2c stalls: none within the author's
rulings (restriction to closed or σ-compact `X` is weaker than the literal Borel statements of Thm 1.4/1.5/Cor 1.6
and would need an author ruling; AUTO does not apply).

---------------------------------------------------------------------------------------------------

## 3. Thick points — MISSING everywhere

`grep -rliE "thick point|Hu.Miller.Peres|1512\.01223|0902\.3842|Gwynne.Holden.Miller|KPZ"` over the sibling (21,310
Lean files; `vendor/` is licence text only) finds only HMP *citations*, all in `QuantumZipper` (Quantum Zipper /
free-boundary GFF), none a thick-point set, thick-point dimension or GHM Thm 4.1. Relevant but not directly reusable
(different field type `FieldSample`, half-plane/wedge, heavy imports):

- `QuantumZipper/Proofs/Thm18/RTHmpMain.lean` (`freeCircLogGrowthStmt_holds`, `circAvgLogGrowthStmt_holds`),
  `RTHmpFree.lean`, `RTHmpBC.lean`, `RTHmpRed.lean`: HMP Prop 2.1 / Lemma 3.1 log growth `sup_{|z| ≤ R} |h_ε(z)| = O(log 1/ε)` for the
  *free-boundary* GFF (via Dudley chaining + Borell–TIS union bound, `hmp_box_bound`, `hmp_family_ae`, `hmpV`).
  Not the whole-plane/zero-boundary circle averages we need; S-A should decide W1 from `LQGMetric/Field/CircleAvg*`.
- `QuantumZipper/Proofs/Zipper/RegCont*.lean`, `RegContEnergy.lean`: Kolmogorov-continuity input of HMP for regularised pairings.
- `BrownianMotion/Continuity/KolmogorovChentsov.lean` (1,214 lines, `module`, Degenne's package, ruling R20): the
  Kolmogorov–Chentsov theorem for `IsKolmogorovProcess` (`exists_modification_holder_iSup`, `holderModification_eq`,
  `modification_holderModification`) [R]; relevant to the W1 continuous modification of `(z, r) ↦ h_r(z)`. Mathlib
  itself only has the *definition* `IsKolmogorovProcess` (`Probability/Process/Kolmogorov.lean`).
- No LQG-dimension (KPZ) library content: `LQGDimension/` formalizes LFPP exponents (`IsLFPPExponent`, `lfppDistance`,
  `Sanity.lean`), unrelated to Hausdorff dimension; `MatedCRTHarmonic/GMS4*` "Thick" means thickened sets
  (`thickOpen`), not thick points; `LQGMetric/Papers/DZZ/S5L53*` use `dimH` or `μH` only as a bound inside a DZZ lemma.
- Thus (1.8) (= GHM15 Thm 4.1): upper bound (first-moment covering, `hausdorffMeasure_le_liminf_tsum` + Gaussian tail §4.3), lower bound (S1/S2
  plus perfect points, `ν_n` moments, weak limit, Hewitt–Savage 0–1 law [GHM Lemma 4.2]) must be built in-project.
  The Hewitt–Savage 0–1 law is **not** in Mathlib (`grep -i hewitt|savage|exchangeable` over Mathlib: no hit).
  Mathlib has Kolmogorov's 0–1 law (`ProbabilityTheory.measure_zero_or_one_of_measurableSet_limsup_atTop`,
  `..._limsup_atBot`, and `measure_eq_zero_or_one_of_indepSet_self`, `measure_zero_or_one_of_indep_self` in
  `Probability/Independence/ZeroOne.lean`) [R, names read, not elaborated]. GHM's Lemma 4.2 only permutes
  finitely many Gaussian coefficients, so it is likely reducible to Kolmogorov's tail law (the events are
  invariant under changing finitely many coefficients, i.e. tail events of the independent sequence); flagged for the S4 audit.

---------------------------------------------------------------------------------------------------

## 4. Probability toolkit in Mathlib [P] unless marked

| Need | Name, signature |
|------|-----------------|
| Borel–Cantelli (first) | `MeasureTheory.measure_limsup_atTop_eq_zero {μ} {s : ℕ → Set α} : ∑' i, μ (s i) ≠ ∞ → μ (limsup s atTop) = 0`; `MeasureTheory.ae_eventually_notMem : ∑' i, μ (s i) ≠ ∞ → ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∉ s n`; `MeasureTheory.measure_setOfPred_frequently_eq_zero` (`measure_setOf_frequently_eq_zero` is deprecated) |
| Borel–Cantelli (second) | `ProbabilityTheory.measure_limsup_eq_one {s : ℕ → Set Ω} (hms : ∀ n, MeasurableSet (s n)) (hi : iIndepSet s μ) (hs : ∑' n, μ (s n) = ∞) : μ (limsup s atTop) = 1` |
| Markov | `MeasureTheory.mul_meas_ge_le_lintegral {f : α → ℝ≥0∞} (hf : Measurable f) (ε) : ε * μ {x \| ε ≤ f x} ≤ ∫⁻ f ∂μ`; `mul_meas_ge_le_lintegral₀` (AEMeasurable); `meas_ge_le_lintegral_div` |
| Chebyshev | `ProbabilityTheory.meas_ge_le_variance_div_sq (hX : MemLp X 2 μ) (hc : 0 < c) : μ {ω \| c ≤ \|X ω - ∫ X\|} ≤ ofReal (Var[X; μ] / c ^ 2)` |
| Chernoff | `ProbabilityTheory.measure_ge_le_exp_mul_mgf (ε) (ht : 0 ≤ t) (h : Integrable (fun ω => exp (t * X ω)) μ) : μ.real {ω \| ε ≤ X ω} ≤ exp (-t * ε) * mgf X μ t`, and `measure_le_le_exp_mul_mgf` |
| Hölder (lintegral) | `ENNReal.lintegral_mul_le_Lp_mul_Lq (μ) (hpq : p.HolderConjugate q) (hf : AEMeasurable f μ) (hg) : ∫⁻ (f * g) ≤ (∫⁻ f ^ p) ^ (1/p) * (∫⁻ g ^ q) ^ (1/q)` (file `Integral/MeanInequalities.lean`, namespace `ENNReal`; the unqualified name is not valid) |
| Hölder (Bochner) | `MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (hpq) (hf : 0 ≤ᵐ f) (hg) (hf' : MemLp f (ofReal p) μ) (hg') : ∫ f * g ≤ (∫ f ^ p) ^ (1/p) * (∫ g ^ q) ^ (1/q)` |
| Gaussian law | `ProbabilityTheory.gaussianReal (μ : ℝ) (v : ℝ≥0) : Measure ℝ`, `gaussianReal_apply`, `gaussianPDFReal`, `integral_id_gaussianReal`, `variance_id_gaussianReal`, `gaussianReal_map_const_add`, `gaussianReal_map_const_mul`, `gaussianReal_const_add/add_const/const_mul (hX : HasLaw X (gaussianReal μ v) P)`, `gaussianReal_add_gaussianReal_of_indepFun (hind : X ⟂ᵢ[P] Y) : Measure.map (X + Y) P = gaussianReal (m₁ + m₂) (v₁ + v₂)` |
| mgf | `ProbabilityTheory.mgf_gaussianReal (hX : HasLaw X (gaussianReal μ v) p) (t) : mgf X p t = exp (μ * t + v * t ^ 2 / 2)`; `integrable_exp_mul_gaussianReal`; `cgf_gaussianReal`, `charFun_gaussianReal`; `IndepFun.mgf_add`, `iIndepFun.mgf_sum`; `IsGaussian`, `IsGaussian.map_eq_gaussianReal`, Gaussian processes under `Probability/Distributions/Gaussian/IsGaussianProcess/` |
| Gaussian tail | **no direct lemma** `gaussianReal`-tail. `HasSubgaussianMGF.measure_ge_le (h : HasSubgaussianMGF X c μ) (hε : 0 ≤ ε) : μ.real {ω \| ε ≤ X ω} ≤ exp (-ε ^ 2 / (2 * c))` exists but there is no constructor from `gaussianReal`. Probed (compiles, ≈ 12 lines): `P.real {ω \| ε ≤ X ω} ≤ exp (-ε ^ 2 / (2 * v))` for `HasLaw X (gaussianReal 0 v) P`, `0 ≤ ε`, `v ≠ 0`: `measure_ge_le_exp_mul_mgf` with `t = ε / v`, `integrable_exp_mul_gaussianReal`, `HasLaw.integrable_comp`, `mgf_gaussianReal`, then `Real.exp_add` and `field_simp` |
| Independence | `ProbabilityTheory.IndepFun`, `iIndepFun`, `iIndepSet`, `IndepFun.integral_mul_eq_mul_integral (hXY) (hX : AEStronglyMeasurable X μ) (hY) : μ[X * Y] = μ[X] * μ[Y]` (the old name `IndepFun.integral_mul` does not exist), `iIndepFun.indepFun_finset (S T) (hST : Disjoint S T) (hf) (hf_meas)`, `indepFun_iff_map_prod_eq_prod_map_map` |
| Product measures / Fubini for `∀ᵐ` | `MeasureTheory.Measure.ae_ae_of_ae_prod {p : α × β → Prop} (h : ∀ᵐ z ∂μ.prod ν, p z) : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, p (x, y)` (`[SFinite ν]`); `ae_prod_mem_iff_ae_ae_mem (hs : MeasurableSet s)`, `ae_prod_iff_ae_ae (hp : MeasurableSet {x \| p x})`, `measure_prod_null`. Note that the `∀ᵐ`-Fubini converse needs measurability (our random-`X` formulation takes the iterated `∀ᵐ`, so only `ae_ae_of_ae_prod` at most) |
| Weak convergence / Prokhorov | `MeasureTheory.ProbabilityMeasure`, `ProbabilityMeasure.tendsto_iff_forall_integral_tendsto`, `isCompact_closure_of_isTightMeasureSet` (this is the real name, not `MeasureTheory.isCompact_closure_of_isTightMeasureSet` of the brief: it is stated at root namespace in `Measure/Prokhorov.lean`) `{S : Set (ProbabilityMeasure E)} (hS : IsTightMeasureSet {μ.toMeasure \| μ ∈ S}) : IsCompact (closure S)`, `isTightMeasureSet_of_isCompact_closure`, `isCompact_setOfPred_finiteMeasure_le_of_compactSpace` |
| Portmanteau | `FiniteMeasure.limsup_measure_closed_le_of_tendsto`, `ProbabilityMeasure.limsup_measure_closed_le_of_tendsto`, `ProbabilityMeasure.le_liminf_measure_open_of_tendsto`, `ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto`, `tendsto_of_forall_isOpen_le_liminf`, `tendsto_of_forall_isClosed_limsup_le`, `tendsto_of_forall_isCompact_of_isTightMeasureSet` (all `Measure/Portmanteau.lean`) |

(`MeasureTheory.measure_limsup_eq_zero` and `ProbabilityTheory.measure_limsup_atTop_eq_one` from my first guess
do not exist; use the names above.)

---------------------------------------------------------------------------------------------------

## 5. Real-analysis helpers [P]

- `Real.sqrt_le_sqrt {x y : ℝ} (h : x ≤ y) : √x ≤ √y` (plain `≤`, no `NNReal` coercion).
- Quadratic inversion: `quadratic_eq_zero_iff {a b c} (ha : a ≠ 0) {s} (h : discrim a b c = s * s) (x) :
  a * (x * x) + b * x + c = 0 ↔ x = (-b + s) / (2 * a) ∨ x = (-b - s) / (2 * a)`, `discrim`.
- Logs: `Real.tendsto_log_atTop`, `Real.tendsto_log_nhdsGT_zero : Tendsto log (𝓝[>] 0) atBot`,
  `Real.log_div_log : log x / log b = logb b x`, `Real.isLittleO_log_id_atTop`,
  `Real.tendsto_pow_log_div_mul_add_atTop (a b) (n) (ha : a ≠ 0) : Tendsto (fun x => log x ^ n / (a * x + b)) atTop (𝓝 0)`.
- Geometric series: `tsum_geometric_of_lt_one (h0 : 0 ≤ r) (h1 : r < 1) : ∑' n, r ^ n = (1 - r)⁻¹`, `tsum_geometric_two`,
  `ENNReal.tsum_geometric (r) : ∑' n, r ^ n = (1 - r)⁻¹` (also `hasSum_geometric_of_lt_one`, `summable_geometric_of_lt_one`).
- Box-counting arithmetic: `InteractingSLE.Dimension.tendsto_two_pow_rpow_mul_rpow {d d'} (h : d < d') : Tendsto (fun n => ((2:ℝ)^n)^d * (2 / 2^n)^d') atTop (𝓝 0)` [R].
- `ENNReal.exists_pos_sum_of_countable`, `ENNReal.tendsto_ofReal`, `ENNReal.continuous_rpow_const`, `ENNReal.Tendsto.const_mul`
  were used in the §2.1 probe.

---------------------------------------------------------------------------------------------------

## 6. Cross-cutting recommendations for the plan

1. **No named Hausdorff content in Mathlib**: define `LQGMetricKPZ.hausdorffContent d s := OuterMeasure.mkMetric'.pre
   (fun t => ediam t ^ d) ⊤ s` (or directly by covers of arbitrary sets) and prove (a) `μH[d] s = 0 ↔ content = 0`,
   (b) ball-cover agreement (§1.5), (c) closure/finite-open-subcover for compacts, (d) dyadic comparability. One file, ≈ 400 lines in all.
2. **Use `dimH` with the §1.6 recipe; add** `SecondCountableTopology D.Space` (via `Homeomorph ℂ D.Space`) as a tiny
   lemma file (S-A to confirm the topology identification).
3. **Frostman**: do S1 immediately (low risk). Schedule S2c as the first M1 design spike; reuse the sibling's Suslin-cylinder lemmas
   (import `QuantumZipper.Proofs.Thm18.G4CMeasLusin` after `tools/closure/clos.py` check; import closure is Mathlib only).
4. Mathlib already has the half of Frostman used for lower bounds (MDP) and the probability toolkit; the only
   missing probability fact is the Hewitt–Savage 0–1 law (§3; Kolmogorov's tail 0–1 law is present).
5. Names to avoid redefining: `dyadicSquare`, `dyadicHits`, `dyadicCount`, `IsFrostman` (sibling, various namespaces; harmless under
   `LQGMetricKPZ`), `lusinCyl`/`lusinBox` (reuse, don't redefine).

Probes: `.lake/probes/S-B/` created, used for items 1, 2.1, 4, 5 (`#check`s, `dimH ℂ = 2`, MDP, Gaussian tail), and deleted. No `lake build` was run.
