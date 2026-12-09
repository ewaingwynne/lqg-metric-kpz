/-
KPZ formulas for the Liouville quantum gravity metric (Gwynne–Pfeffer, arXiv:1905.11790):
a Lean formalization.
-/

import LQGMetricKPZ.Internal.Final.Hook

/-!
# Provider for `LQGMetricKPZ.thm_1_4_indep`

Implementation module for the frozen anchor `LQGMetricKPZ/Frozen/Anchors/thm_1_4_indep.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.
-/

noncomputable section

open MeasureTheory Filter Topology Set LQGMetric
open scoped ENNReal

namespace LQGMetricKPZ.Internal

/-- Provider for `LQGMetricKPZ.thm_1_4_indep`. -/
theorem thm_1_4_indep {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsGFFPlusCont h P)
    {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    {X : Ω' → Set ℂ} (hX : ∀ ω', MeasurableSet (X ω')) :
    ∀ᵐ ω' ∂P', ∀ᵐ ω ∂P, dimQ (D (h ω)) (X ω') ≠ ⊤ ∧
      (dimH (X ω')).toReal = xiGamma γ * Q γ * (dimQ (D (h ω)) (X ω')).toReal
        - xiGamma γ ^ 2 / 2 * (dimQ (D (h ω)) (X ω')).toReal ^ 2 :=
  Final.thm_1_4_indep_of_lower hγ0 hγ2 hD P hh P' hX
    fun ω' _ hH => thick_lower_ae_gffPlusCont hh hH (hX ω') (Final.alphaStar_dimH_mem hγ0 hγ2 (X ω'))

end LQGMetricKPZ.Internal

end
