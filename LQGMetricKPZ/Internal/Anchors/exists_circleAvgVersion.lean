/-
KPZ formulas for the Liouville quantum gravity metric (Gwynne–Pfeffer, arXiv:1905.11790):
a Lean formalization.
-/
import LQGMetric.Papers.DFGPS.L2_3Tail
import LQGMetric.Field.CircleAvgCont
import LQGMetric.Field.CircleAvgRate

/-!
# Provider for `LQGMetricKPZ.exists_circleAvgVersion`

Implementation module for the frozen anchor `LQGMetricKPZ/Frozen/Anchors/exists_circleAvgVersion.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.

For `h = g + f` with `g` a whole-plane GFF and `f` a (random) continuous function, the version is
`H r z ω = H_g r z ω + (classical circle average of f ω over ∂B_r(z))`, where `H_g` is the base's
continuous version for `g` (`DFGPS.exists_isCircleAvgVersion`). The classical circle average of a
continuous function is jointly continuous in `(r, z)`, and a.s. `h_r(z) = g_r(z) + avg f` at each fixed
`(r, z)` (`CircleAvg.circleAvg_eq_sub_ofCont_add`, using the a.s. convergence of the mollified averages of
`g`, `CircleAvg.ae_tendsto_mollAvg`).
-/

noncomputable section

open MeasureTheory Filter Topology Set LQGMetric

namespace LQGMetricKPZ.Internal

/-- The classical circle average of a continuous function is jointly continuous in (radius, centre). -/
theorem continuous_circleAverage_radius_centre (f : C(ℂ, ℝ)) :
    Continuous fun p : ℝ × ℂ => Real.circleAverage f p.2 p.1 := by
  have hc : Continuous fun q : (ℝ × ℂ) × ℝ => f (circleMap q.1.2 q.1.1 q.2) := by
    unfold circleMap
    fun_prop
  have := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun (p : ℝ × ℂ) (θ : ℝ) => f (circleMap p.2 p.1 θ)) hc 0 (2 * Real.pi)
  simp only [Real.circleAverage_def, smul_eq_mul]
  exact continuous_const.mul this

/-- Provider of `LQGMetricKPZ.exists_circleAvgVersion`. -/
theorem exists_circleAvgVersion {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {h : Ω → DistC} (hh : IsGFFPlusCont h P) :
    ∃ H : ℝ → ℂ → Ω → ℝ, DFGPS.IsCircleAvgVersion h P H := by
  obtain ⟨-, f, -, hg⟩ := hh
  obtain ⟨Hg, hHg⟩ := DFGPS.exists_isCircleAvgVersion hg
  refine ⟨fun r z ω => Hg r z ω + Real.circleAverage (f ω) z r,
    ⟨fun ω => (hHg.cont ω).add (continuous_circleAverage_radius_centre (f ω)).continuousOn,
      fun r hr z => ?_⟩⟩
  filter_upwards [hHg.ae_eq r hr z, CircleAvg.ae_tendsto_mollAvg hg z hr] with ω h1 ⟨a, ha⟩
  rw [(CircleAvg.circleAvg_eq_sub_ofCont_add ha).2, h1]

end LQGMetricKPZ.Internal

end
