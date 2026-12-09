/-
KPZ formulas for the Liouville quantum gravity metric (Gwynne–Pfeffer, arXiv:1905.11790):
a Lean formalization.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
import LQGMetric.Statement.LQGMetric
import LQGMetric.Papers.DFGPS.L2_3Tail
import Mathlib.Topology.MetricSpace.HausdorffDimension
import LQGMetricKPZ.Frozen.Defs.DimQ
import LQGMetricKPZ.Internal.Anchors.thm_1_4_indep

/-!
# Theorem 1.4 (KPZ formula), random Borel set independent of the field (R2)
-/

noncomputable section

open MeasureTheory Filter Topology Set LQGMetric
open scoped ENNReal

namespace LQGMetricKPZ

/-- **Theorem 1.4** (paper.txt:L322-L326, PDF (1.9); tex:L369-L378), random Borel `X` independent from `h`
(R2: product space). -/
theorem thm_1_4_indep {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsGFFPlusCont h P)
    {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    {X : Ω' → Set ℂ} (hX : ∀ ω', MeasurableSet (X ω')) :
    ∀ᵐ ω' ∂P', ∀ᵐ ω ∂P, dimQ (D (h ω)) (X ω') ≠ ⊤ ∧
      (dimH (X ω')).toReal = xiGamma γ * Q γ * (dimQ (D (h ω)) (X ω')).toReal
        - xiGamma γ ^ 2 / 2 * (dimQ (D (h ω)) (X ω')).toReal ^ 2 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact LQGMetricKPZ.Internal.thm_1_4_indep hγ0 hγ2 hD P hh P' hX
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LQGMetricKPZ

end
-- FROZEN_ANCHOR_SUFFIX_END
