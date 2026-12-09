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
import LQGMetricKPZ.Internal.Anchors.cor_1_6_indep

/-!
# Corollary 1.6, random Borel set independent of the field (R2)
-/

noncomputable section

open MeasureTheory Filter Topology Set LQGMetric
open scoped ENNReal

namespace LQGMetricKPZ

/-- **Corollary 1.6** (paper.txt:L367-L370, PDF (1.13); tex:L404-L410), random Borel `X` independent from `h`
(R2: product space). -/
theorem cor_1_6_indep {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsGFFPlusCont h P)
    {H : ℝ → ℂ → Ω → ℝ} (hH : DFGPS.IsCircleAvgVersion h P H)
    {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    {X : Ω' → Set ℂ} (hX : ∀ ω', MeasurableSet (X ω')) :
    ∀ᵐ ω' ∂P', ∀ᵐ ω ∂P, dimQ (D (h ω)) (X ω') = dimQ (D (h ω)) (X ω' ∩ thickPts
      (fun ε z => H ε z ω) (Q γ - Real.sqrt (Q γ ^ 2 - 2 * (dimH (X ω')).toReal))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact LQGMetricKPZ.Internal.cor_1_6_indep hγ0 hγ2 hD P hh hH P' hX
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LQGMetricKPZ

end
-- FROZEN_ANCHOR_SUFFIX_END
