/-
KPZ formulas for the Liouville quantum gravity metric (Gwynne–Pfeffer, arXiv:1905.11790):
a Lean formalization.
-/
import LQGMetric.Statement.LQGMetric
import LQGMetric.Papers.DFGPS.L2_3Tail
import Mathlib.Topology.MetricSpace.HausdorffDimension
import LQGMetricKPZ.Frozen.Defs.DimQ
import LQGMetricKPZ.Internal.Holder.Dimension
import LQGMetricKPZ.Internal.Reduction.Normalize

/-!
# Provider for `LQGMetricKPZ.remark_1_9`

Implementation module for the frozen anchor `LQGMetricKPZ/Frozen/Anchors/remark_1_9.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.

Proof: the normalized case is `LQGMetricKPZ.holder_dim_bounds_ae`; the quantum dimension of every
set is unchanged by passing from `h` (a whole-plane GFF plus a continuous function) to the
normalized field (`LQGMetricKPZ.Internal.exists_normalized_ae_dimQ_eq`).
-/

noncomputable section

open MeasureTheory Filter Topology Set LQGMetric
open scoped ENNReal

namespace LQGMetricKPZ.Internal

/-- **Remark 1.9**, PDF (1.16) (paper.txt:L471-L480; tex:L487-L495; AUTO-4). -/
theorem remark_1_9 {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsGFFPlusCont h P) :
    ∀ᵐ ω ∂P, ∀ X : Set ℂ, MeasurableSet X →
      dimH X / ENNReal.ofReal (xiGamma γ * (Q γ + 2)) ≤ dimQ (D (h ω)) X ∧
      dimQ (D (h ω)) X ≤ dimH X / ENNReal.ofReal (xiGamma γ * (Q γ - 2)) := by
  obtain ⟨g, hg, hdim⟩ := exists_normalized_ae_dimQ_eq hD hh
  filter_upwards [holder_dim_bounds_ae hγ0 hγ2 hD P hg, hdim] with ω h1 h2 X _
  rw [h2 X]
  exact h1 X

end LQGMetricKPZ.Internal

end
