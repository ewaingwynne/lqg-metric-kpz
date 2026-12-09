/-
KPZ formulas for the Liouville quantum gravity metric (Gwynne–Pfeffer, arXiv:1905.11790):
a Lean formalization.
-/
import LQGMetric.Statement.LQGMetric
import LQGMetric.Papers.DFGPS.L2_3Tail
import Mathlib.Topology.MetricSpace.HausdorffDimension
import LQGMetricKPZ.Frozen.Defs.DimQ
import LQGMetricKPZ.Frozen.Defs.ThickPts
import LQGMetricKPZ.Internal.Sec2.Prop25
import LQGMetricKPZ.Internal.Reduction.Thick

/-!
# Provider for `LQGMetricKPZ.prop_2_5`

Implementation module for the frozen anchor `LQGMetricKPZ/Frozen/Anchors/prop_2_5.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.

Route: `exists_normalized_version` reduces the GFF plus a continuous function `h` and its
circle-average version `H` to a normalized whole-plane GFF `g` with version `H_g` (same thick
points, same quantum dimensions); `prop25_normalized` proves the inequality for `g`, for all sets
at once, and the `ENNReal` division form follows.
-/

noncomputable section

open MeasureTheory Filter Topology Set LQGMetric
open scoped ENNReal

namespace LQGMetricKPZ.Internal

/-- **Proposition 2.5** (provider of `LQGMetricKPZ.prop_2_5`). -/
theorem prop_2_5 {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsGFFPlusCont h P)
    {H : ℝ → ℂ → Ω → ℝ} (hH : DFGPS.IsCircleAvgVersion h P H) {α : ℝ} (hα : α ∈ Icc (-2 : ℝ) 2) :
    ∀ᵐ ω ∂P, ∀ X : Set ℂ, MeasurableSet X →
      dimH (X ∩ thickPts (fun ε z => H ε z ω) α) / ENNReal.ofReal (xiGamma γ * (Q γ - α)) ≤
        dimQ (D (h ω)) (X ∩ thickPts (fun ε z => H ε z ω) α) := by
  obtain ⟨g, Hg, hg, hHg, hdim, hthick⟩ := exists_normalized_version hD hh hH
  filter_upwards [prop25_normalized hγ0 hγ2 hD P hg hHg hα.2, hdim] with ω h1 h2 X _
  rw [hthick ω α, h2]
  exact ENNReal.div_le_of_le_mul (by rw [mul_comm]; exact h1 X)

end LQGMetricKPZ.Internal

end
