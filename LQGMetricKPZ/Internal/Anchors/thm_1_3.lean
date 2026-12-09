/-
KPZ formulas for the Liouville quantum gravity metric (Gwynne–Pfeffer, arXiv:1905.11790):
a Lean formalization.
-/
import LQGMetric.Assembly.MainFinal

/-!
# Provider for `LQGMetricKPZ.thm_1_3`

Implementation module for the frozen anchor `LQGMetricKPZ/Frozen/Anchors/thm_1_3.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.

Theorem 1.3 is a re-export (ruling R6) of the base theorem `theorem12_proved` (Gwynne–Miller,
existence and uniqueness of the γ-LQG metric), dropping its LFPP-convergence clause.
-/

noncomputable section

open MeasureTheory LQGMetric

namespace LQGMetricKPZ.Internal

/-- Provider of `LQGMetricKPZ.thm_1_3`: existence and uniqueness up to a deterministic constant of a
strong γ-LQG metric, from the base `theorem12_proved`. -/
theorem thm_1_3 (γ : ℝ) (hγ0 : 0 < γ) (hγ2 : γ < 2) :
    (∃ D : DistC → ContMetric, IsStrongLQGMetric γ D) ∧
    ∀ D D' : DistC → ContMetric, IsStrongLQGMetric γ D → IsStrongLQGMetric γ D' →
      ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistC), IsGFFPlusCont h P →
          ∀ᵐ ω ∂P, ∀ u v : ℂ, (D (h ω)).1 (u, v) = C * (D' (h ω)).1 (u, v) := by
  obtain ⟨⟨D, hD, -⟩, hU⟩ := theorem12_proved γ hγ0 hγ2
  exact ⟨⟨D, hD⟩, hU⟩

end LQGMetricKPZ.Internal

end
