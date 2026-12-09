/-
KPZ formulas for the Liouville quantum gravity metric (Gwynne–Pfeffer, arXiv:1905.11790):
a Lean formalization.
-/
import LQGMetric.Assembly.MainFinal
import LQGMetric.Papers.DFGPS.L2_3Tail
import LQGMetric.Papers.GM.S1.Subseq

/-!
# Provider for `LQGMetricKPZ.hypotheses_satisfiable`

Implementation module for the frozen anchor `LQGMetricKPZ/Frozen/Anchors/hypotheses_satisfiable.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.

The witnesses are the base's: a strong γ-LQG metric (`theorem12_proved`), a whole-plane GFF on a
probability space (`main_result`), which is a GFF plus a continuous function
(`GM.isGFFPlusCont_of_isWholePlaneGFF`), and its continuous circle-average version
(`DFGPS.exists_isCircleAvgVersion`).
-/

noncomputable section

open MeasureTheory LQGMetric

namespace LQGMetricKPZ.Internal

/-- Provider of `LQGMetricKPZ.hypotheses_satisfiable`: the hypotheses of the anchors are jointly
satisfiable for every `γ ∈ (0,2)`. -/
theorem hypotheses_satisfiable (γ : ℝ) (hγ0 : 0 < γ) (hγ2 : γ < 2) :
    ∃ D : DistC → ContMetric, IsStrongLQGMetric γ D ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (h : Ω → DistC), IsGFFPlusCont h P ∧ ∃ H : ℝ → ℂ → Ω → ℝ, DFGPS.IsCircleAvgVersion h P H := by
  obtain ⟨⟨D, hD, -⟩, -⟩ := theorem12_proved γ hγ0 hγ2
  obtain ⟨Ω, mΩ, P, hP, h, hh⟩ := main_result.2.2
  exact ⟨D, hD, Ω, mΩ, P, hP, h, GM.isGFFPlusCont_of_isWholePlaneGFF hh.1,
    DFGPS.exists_isCircleAvgVersion hh.1⟩

end LQGMetricKPZ.Internal

end
