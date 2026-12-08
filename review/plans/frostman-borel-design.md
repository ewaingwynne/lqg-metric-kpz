# Design: Frostman's lemma for Borel subsets of ℂ (orchestrator, 2026-12-08)

Target (front T, needed by (1.8) = [GHM15 Thm 4.1] lower bound, [GHM15] tex L1259 + L1406):

```lean
theorem frostman_borel {A : Set ℂ} (hA : MeasurableSet A) {d : ℝ} (hd : 0 < d)
    (hlt : ENNReal.ofReal d < dimH A) :
    ∃ μ : Measure ℂ, IsFiniteMeasure μ ∧ μ Aᶜ = 0 ∧ μ A ≠ 0 ∧
      ∃ C : ℝ≥0, ∀ (x : ℂ) (r : ℝ), 0 < r → μ (closedBall x r) ≤ C * ENNReal.ofReal r ^ d
```

Route: `frostman_compact` (packet FR-C) applied to a compact K ⊆ A with μH[d] K ≠ 0. The new part is
**Davies' theorem in the form we need**: Borel A ⊆ ℂ, μH[d] A ≠ 0 ⇒ ∃ compact K ⊆ A, μH[d] K ≠ 0.
(dimH A > d ⇒ μH[d] A = ∞ by `hausdorffMeasure_of_lt_dimH`.) Reduce first to A ⊆ some unit square
[k, k+1) × [l, l+1) by countable stability (μH[d] A ≠ 0 ⇒ some piece has μH[d] ≠ 0).

## 1. Two contents

- **Net content** `M d E := OuterMeasure.ofFunction m E`, where `m Q = side(Q)^d` if `Q` is a half-open
  dyadic square of level n ≥ 0 (side 2⁻ⁿ, `[a2⁻ⁿ,(a+1)2⁻ⁿ) × [b2⁻ⁿ,(b+1)2⁻ⁿ)`, a, b ∈ ℤ), `m ∅ = 0`, and
  `m Q = ⊤` otherwise. Mathlib gives monotonicity and countable subadditivity, and
  `M E = ⨅` over countable covers by dyadic squares of `Σ side^d` (`OuterMeasure.ofFunction_apply`).
  Key combinatorial fact: two half-open dyadic squares are nested or disjoint.
- **Hausdorff content** `H d E := ⨅` over countable covers `E ⊆ ⋃ Uᵢ` of `Σ ediam(Uᵢ)^d`
  (= `OuterMeasure.ofFunction (fun s => ediam s ^ d)` up to the value at ∅; or `mkMetric'.pre … ⊤`).
- Comparisons (constant factors only; only positivity matters):
  (a) `H E ≤ 2^{d/2} · M E` (diam of a square = √2 · side);
  (b) for E inside a unit square, `M E ≤ C_d · H E` (a set of diameter e ≤ 1 lies in ≤ 4 dyadic
  squares of side 2⁻ⁿ with 2⁻ⁿ⁻¹ < e ≤ 2⁻ⁿ; a set of diameter > 1 meeting the unit square lies in ≤ a
  fixed number of level-0 squares … simplest: restrict covers to sets meeting the unit square and handle
  e > 1 by covering E ∩ unit square with the unit square itself, cost 1 ≤ e^d);
  (c) `H E ≤ μH[d] E` (`μH[d]` = sup over δ of the δ-restricted contents, each ≥ the unrestricted one),
  and `H E = 0 ⇒ μH[d] E = 0` (a cover with Σ diam^d < ε has every diam < ε^{1/d}).
  So for E in a unit square: μH[d] E ≠ 0 ⇔ H E ≠ 0 ⇔ M E ≠ 0.

## 2. Increasing sets lemma for M (the formerly high-risk step; elementary proof)

**Lemma.** `E₀ ⊆ E₁ ⊆ …` arbitrary sets, `E = ⋃ Eᵢ`. Then `M E = ⨆ᵢ M Eᵢ`.

Proof. "≥" is monotonicity. For "≤" let `L = ⨆ M Eᵢ < ⊤` and ε > 0, ηᵢ := ε(1 − 2⁻ⁱ⁻¹).
1. *Disjoint covers.* Every countable dyadic cover can be replaced by the family of its maximal
   squares: pairwise disjoint, same union, smaller cost. (Maximal elements exist: levels are ≥ 0, so a
   square has finitely many ancestors.) So M E = inf over *disjoint* dyadic families.
2. *Inductive coarsening.* Choose disjoint dyadic families 𝒞ᵢ covering Eᵢ with
   `Σ_{𝒞ᵢ} side^d ≤ M Eᵢ + ε2⁻ⁱ⁻¹`. Define 𝒟₀ = 𝒞₀ and 𝒟ᵢ₊₁ = maximal squares of 𝒟ᵢ ∪ 𝒞ᵢ₊₁.
   Invariants: 𝒟ᵢ is disjoint, covers Eᵢ, every square of 𝒟ᵢ lies inside a square of 𝒟ᵢ₊₁, and
   `Σ_{𝒟ᵢ} side^d ≤ M Eᵢ + ηᵢ`.
   Cost step. Let 𝒬 = squares of 𝒟ᵢ not contained in any square of 𝒞ᵢ₊₁ (these are the 𝒟ᵢ-squares that
   survive). For Q ∈ 𝒬, every 𝒞ᵢ₊₁-square meeting Q lies inside Q (nested-or-disjoint, and none contains
   Q), and they cover Eᵢ ∩ Q (Eᵢ ⊆ Eᵢ₊₁ ⊆ ⋃𝒞ᵢ₊₁). Hence `Σ_{C∈𝒞ᵢ₊₁, C⊆Q} side(C)^d ≥ M(Eᵢ ∩ Q)`. Then
   `Σ_{𝒟ᵢ₊₁} = Σ_{𝒞ᵢ₊₁} + Σ_{Q∈𝒬} (side(Q)^d − Σ_{C⊆Q} side(C)^d)
             ≤ Σ_{𝒞ᵢ₊₁} + Σ_{Q∈𝒟ᵢ} (side(Q)^d − M(Eᵢ∩Q))`
   and, by countable subadditivity `M Eᵢ ≤ Σ_{Q∈𝒟ᵢ} M(Eᵢ ∩ Q)`, the last sum is
   `≤ Σ_{𝒟ᵢ} side^d − M Eᵢ ≤ ηᵢ`. So `Σ_{𝒟ᵢ₊₁} ≤ M Eᵢ₊₁ + ε2⁻ⁱ⁻² + ηᵢ = M Eᵢ₊₁ + ηᵢ₊₁`.
   (Work in ℝ≥0∞ with L < ⊤; to avoid truncated subtraction, prove the equivalent additive inequality
   `Σ_{𝒟ᵢ₊₁} + Σ_{Q∈𝒬} Σ_{C⊆Q} side^d ≤ Σ_{𝒞ᵢ₊₁} + Σ_{Q∈𝒬} side(Q)^d` as an equality of tsums over a
   partition of 𝒞ᵢ₊₁, and `Σ_{Q∈𝒟ᵢ} M(Eᵢ ∩ Q) + Σ_{Q∈𝒟ᵢ}(side^d − …)` similarly.)
3. *Limit.* For each point x ∈ E, x ∈ Eᵢ for some i, and for j ≥ i the 𝒟ⱼ-square containing x is unique
   and its level is non-increasing in j, so it is eventually constant: call it Q(x). Let
   𝒟 = {Q : Q ∈ 𝒟ⱼ for all large j}. Then 𝒟 covers E, and any finite subfamily of 𝒟 lies in some
   𝒟ⱼ, so `Σ_{𝒟} side^d ≤ ⨆ⱼ Σ_{𝒟ⱼ} ≤ L + ε`. Hence `M E ≤ L + ε`. ∎

Finite families: it may be simpler to index everything by the countable type of dyadic squares
`DyadicSq := ℕ × ℤ × ℤ` (level, a, b) and represent a family as a `Set DyadicSq`; tsums over subsets
of a countable type are `∑' Q : 𝒟, …`. Lean size estimate: 500–800 lines.

## 3. Upper continuity of H on decreasing compacts

**Lemma.** Kₖ compact, decreasing, K = ⋂ Kₖ. Then `⨅ₖ H Kₖ ≤ H K` (so `= ` by monotonicity).
Proof: given a cover of K by Uᵢ with `Σ ediam(Uᵢ)^d < H K + ε`, replace Uᵢ by the open
`thickening δᵢ Uᵢ` with `(ediam Uᵢ + 2δᵢ)^d ≤ ediam(Uᵢ)^d + ε2⁻ⁱ` (continuity of t ↦ t^d; if Uᵢ is
unbounded its term is ⊤ and the claim is trivial). The open union contains K, hence (compactness,
`IsCompact.elim_finite_subcover` for the decreasing intersection, or `IsCompact.inter_iInter_nonempty`
applied to Kₖ \ union) it contains Kₖ for large k. Size: ~150 lines.

## 4. Capacitability (Suslin scheme) — Davies in the form we need

**Lemma.** A ⊆ unit square, A analytic (Borel ⇒ analytic: `MeasurableSet.analyticSet`), M A > 0.
Then there is a compact K ⊆ A with H K > 0.
Proof (Kechris 30.13 / sibling `QuantumZipper/Proofs/Thm18/G4CMeasLusin.lean` skeleton, which proves
the same for a finite measure): A = range f, f : (ℕ → ℕ) → ℂ continuous (A ≠ ∅). Cylinders
cyl_k(m) = {σ : σ j ≤ m j for j < k}. Choose m inductively with
`M (f '' cyl_{k+1}(m)) > M A − δ` (increasing union over the k-th coordinate bound; §2 increasing-sets
lemma). Put K = f '' box(m) (box(m) = {σ ≤ m}, compact; K compact ⊆ A). The sibling's
`lusin_iInter_closure_subset` gives ⋂ₖ closure(f '' cyl_k(m)) ⊆ K. The sets
Kₖ := closure(f '' cyl_k(m)) are compact (closed and bounded, A ⊆ unit square), decreasing, with
H Kₖ ≥ H(f '' cyl_k m) ≥ M(f '' cyl_k m)/C_d ≥ (M A − δ)/C_d. By §3, H(⋂ₖ Kₖ) ≥ (M A − δ)/C_d > 0, so
H K > 0. Take δ = M A / 2. Size: ~300–400 lines (reuse or copy the sibling's cylinder lemmas with a
PROVENANCE entry; check its closure first).

## 5. Assembly

`frostman_borel`: reduce to a unit square; μH[d] A ≠ 0 ⇒ M A ≠ 0 (§1 (a),(c)); §4 ⇒ compact K ⊆ A,
H K > 0 ⇒ μH[d] K ≠ 0 (§1 (c)); FR-C `frostman_compact` on K. ~100 lines.

## Packets

- FR-N (net content, §1–§2): `LQGMetricKPZ/Infrastructure/Frostman/NetContent.lean`, `IncreasingSets.lean`.
- FR-H (Hausdorff content, §1 comparisons, §3): `Content.lean` is FR-C's; FR-H adds `ContentCompact.lean`.
- FR-S (Suslin/capacitability §4 + assembly §5): after FR-N, FR-H, FR-C.

Total ≈ 1,200–1,700 lines on top of FR-C. Risk now medium (it was high only because the
increasing-sets proof was not reconstructed).
