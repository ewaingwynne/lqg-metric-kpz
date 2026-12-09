/-
KPZ formulas for the Liouville quantum gravity metric (Gwynne–Pfeffer, arXiv:1905.11790):
a Lean formalization.
-/

import LQGMetricKPZ.Internal.Final.Hook

/-!
# Provider for `LQGMetricKPZ.thm_1_4_det`

Implementation module for the frozen anchor `LQGMetricKPZ/Frozen/Anchors/thm_1_4_det.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.
-/

noncomputable section

open MeasureTheory Filter Topology Set LQGMetric
open scoped ENNReal

namespace LQGMetricKPZ.Internal

/-- Provider for `LQGMetricKPZ.thm_1_4_det`. -/
theorem thm_1_4_det {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsGFFPlusCont h P) {X : Set ℂ}
    (hX : MeasurableSet X) :
    ∀ᵐ ω ∂P, dimQ (D (h ω)) X ≠ ⊤ ∧
      (dimH X).toReal = xiGamma γ * Q γ * (dimQ (D (h ω)) X).toReal
        - xiGamma γ ^ 2 / 2 * (dimQ (D (h ω)) X).toReal ^ 2 :=
  Final.thm_1_4_det_of_lower hγ0 hγ2 hD P hh hX
    fun _ hH => thick_lower_ae_gffPlusCont hh hH hX (Final.alphaStar_dimH_mem hγ0 hγ2 X)

end LQGMetricKPZ.Internal

end
