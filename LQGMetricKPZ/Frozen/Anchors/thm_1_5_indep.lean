/-
KPZ formulas for the Liouville quantum gravity metric (Gwynne–Pfeffer, arXiv:1905.11790):
a Lean formalization.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
import LQGMetric.Statement.LQGMetric
import LQGMetric.Papers.DFGPS.L2_3Tail
import Mathlib.Topology.MetricSpace.HausdorffDimension
import LQGMetricKPZ.Frozen.Defs.DimQ
import LQGMetricKPZ.Frozen.Defs.ThickPts
import LQGMetricKPZ.Internal.Anchors.thm_1_5_indep

/-!
# Theorem 1.5, random Borel set independent of the field (R2)
-/

noncomputable section

open MeasureTheory Filter Topology Set LQGMetric
open scoped ENNReal

namespace LQGMetricKPZ

/-- **Theorem 1.5** (paper.txt:L355-L362, PDF (1.12); tex:L393-L400), random Borel `X` independent from `h`
(R2: product space). -/
theorem thm_1_5_indep {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsGFFPlusCont h P)
    {H : ℝ → ℂ → Ω → ℝ} (hH : DFGPS.IsCircleAvgVersion h P H)
    {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    {X : Ω' → Set ℂ} (hX : ∀ ω', MeasurableSet (X ω')) {α : ℝ} (hα : α ∈ Icc (-2 : ℝ) 2) :
    ∀ᵐ ω' ∂P', ∀ᵐ ω ∂P, dimQ (D (h ω)) (X ω' ∩ thickPts (fun ε z => H ε z ω) α) ≠ ⊤ ∧
      (dimQ (D (h ω)) (X ω' ∩ thickPts (fun ε z => H ε z ω) α)).toReal =
        (xiGamma γ * (Q γ - α))⁻¹ * max ((dimH (X ω')).toReal - α ^ 2 / 2) 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact LQGMetricKPZ.Internal.thm_1_5_indep hγ0 hγ2 hD P hh hH P' hX hα
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LQGMetricKPZ

end
-- FROZEN_ANCHOR_SUFFIX_END
