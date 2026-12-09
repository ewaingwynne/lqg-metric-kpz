/-
KPZ formulas for the Liouville quantum gravity metric (Gwynne–Pfeffer, arXiv:1905.11790):
a Lean formalization.
-/

import LQGMetric.Statement.LQGMetric
import LQGMetric.Papers.DFGPS.L2_3Tail
import Mathlib.Topology.MetricSpace.HausdorffDimension
import LQGMetricKPZ.Frozen.Defs.DimQ
import LQGMetricKPZ.Internal.WorstCase.ReduceE

/-!
# Provider for `LQGMetricKPZ.thm_1_8_euclid`

Implementation module for the frozen anchor `LQGMetricKPZ/Frozen/Anchors/thm_1_8_euclid.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.

Route (b): normalization, reduction to `X ⊆ [0,1]²` by lattice translations, Step 1 of
Lemma 4.3 (Borel–Cantelli) and the deterministic worst-case bound (`WorstCase/Euclid*.lean`).
-/

noncomputable section

open MeasureTheory Filter Topology Set LQGMetric
open scoped ENNReal

namespace LQGMetricKPZ.Internal

/-- **Theorem 1.8**, PDF (1.15): upper bound for the Euclidean dimension (provider). -/
theorem thm_1_8_euclid {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsGFFPlusCont h P) :
    ∀ᵐ ω ∂P, ∀ X : Set ℂ, MeasurableSet X →
      (dimQ (D (h ω)) X < ENNReal.ofReal (2 / (xiGamma γ * Q γ)) →
        dimH X ≤ ENNReal.ofReal (xiGamma γ * (dimQ (D (h ω)) X).toReal *
          (Q γ - xiGamma γ * (dimQ (D (h ω)) X).toReal + Real.sqrt (4
            - 2 * Q γ * xiGamma γ * (dimQ (D (h ω)) X).toReal
            + xiGamma γ ^ 2 * (dimQ (D (h ω)) X).toReal ^ 2)))) ∧
      (ENNReal.ofReal (2 / (xiGamma γ * Q γ)) ≤ dimQ (D (h ω)) X → dimH X ≤ 2) := by
  obtain ⟨g, hg, hdim⟩ := exists_normalized_ae_dimQ_eq hD hh
  filter_upwards [hdim, WC.euclid_normalized hγ0 hγ2 hD P hg] with ω hω1 hω2 X _
  rw [hω1 X]
  exact hω2 X

end LQGMetricKPZ.Internal

end
