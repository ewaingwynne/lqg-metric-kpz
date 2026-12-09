/-
KPZ formulas for the Liouville quantum gravity metric (Gwynne–Pfeffer, arXiv:1905.11790):
a Lean formalization.
-/

import LQGMetricKPZ.Internal.Final.Hook

/-!
# Provider for `LQGMetricKPZ.cor_1_6_indep`

Implementation module for the frozen anchor `LQGMetricKPZ/Frozen/Anchors/cor_1_6_indep.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.
-/

noncomputable section

open MeasureTheory Filter Topology Set LQGMetric
open scoped ENNReal

namespace LQGMetricKPZ.Internal

/-- Provider for `LQGMetricKPZ.cor_1_6_indep`. -/
theorem cor_1_6_indep {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsGFFPlusCont h P)
    {H : ℝ → ℂ → Ω → ℝ} (hH : DFGPS.IsCircleAvgVersion h P H)
    {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    {X : Ω' → Set ℂ} (hX : ∀ ω', MeasurableSet (X ω')) :
    ∀ᵐ ω' ∂P', ∀ᵐ ω ∂P, dimQ (D (h ω)) (X ω') = dimQ (D (h ω)) (X ω' ∩ thickPts
      (fun ε z => H ε z ω) (Q γ - Real.sqrt (Q γ ^ 2 - 2 * (dimH (X ω')).toReal))) :=
  Final.cor_1_6_indep_of_lower hγ0 hγ2 hD P hh hH P' hX
    fun ω' => thick_lower_ae_gffPlusCont hh hH (hX ω') (Final.alphaStar_dimH_mem hγ0 hγ2 (X ω'))

end LQGMetricKPZ.Internal

end
