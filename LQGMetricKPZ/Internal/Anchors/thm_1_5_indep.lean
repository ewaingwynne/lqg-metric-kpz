/-
KPZ formulas for the Liouville quantum gravity metric (Gwynne–Pfeffer, arXiv:1905.11790):
a Lean formalization.
-/

import LQGMetricKPZ.Internal.Final.Hook

/-!
# Provider for `LQGMetricKPZ.thm_1_5_indep`

Implementation module for the frozen anchor `LQGMetricKPZ/Frozen/Anchors/thm_1_5_indep.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.
-/

noncomputable section

open MeasureTheory Filter Topology Set LQGMetric
open scoped ENNReal

namespace LQGMetricKPZ.Internal

/-- Provider for `LQGMetricKPZ.thm_1_5_indep`. -/
theorem thm_1_5_indep {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsGFFPlusCont h P)
    {H : ℝ → ℂ → Ω → ℝ} (hH : DFGPS.IsCircleAvgVersion h P H)
    {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    {X : Ω' → Set ℂ} (hX : ∀ ω', MeasurableSet (X ω')) {α : ℝ} (hα : α ∈ Icc (-2 : ℝ) 2) :
    ∀ᵐ ω' ∂P', ∀ᵐ ω ∂P, dimQ (D (h ω)) (X ω' ∩ thickPts (fun ε z => H ε z ω) α) ≠ ⊤ ∧
      (dimQ (D (h ω)) (X ω' ∩ thickPts (fun ε z => H ε z ω) α)).toReal =
        (xiGamma γ * (Q γ - α))⁻¹ * max ((dimH (X ω')).toReal - α ^ 2 / 2) 0 :=
  Final.thm_1_5_indep_of_lower hγ0 hγ2 hD P hh hH P' hX hα
    fun ω' => thick_lower_ae_gffPlusCont hh hH (hX ω') hα

end LQGMetricKPZ.Internal

end
