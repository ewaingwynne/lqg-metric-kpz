import LQGMetricKPZ.Infrastructure.Frostman.Capacitability
import LQGMetricKPZ.Infrastructure.Frostman.Compact

/-!
# Frostman's lemma for analytic and Borel subsets of `ℂ`

Assembly: inner regularity of `μH[d]` on analytic sets
(`exists_compact_hausdorffMeasure_ne_zero`) reduces to the compact case `frostman_compact`.
-/

namespace LQGMetricKPZ

open MeasureTheory Metric
open scoped ENNReal NNReal

/-- **Frostman's lemma for analytic sets.** -/
theorem frostman_analytic {d : ℝ} (hd : 0 < d) {A : Set ℂ} (hA : MeasureTheory.AnalyticSet A)
    (h : μH[d] A ≠ 0) :
    ∃ μ : Measure ℂ, IsFiniteMeasure μ ∧ μ Aᶜ = 0 ∧ μ A ≠ 0 ∧
      ∃ C : ℝ≥0, ∀ (x : ℂ) (r : ℝ), 0 < r → μ (closedBall x r) ≤ C * ENNReal.ofReal r ^ d := by
  obtain ⟨K, hKA, hKc, hK⟩ := exists_compact_hausdorffMeasure_ne_zero hd hA h
  obtain ⟨μ, hμ, hμK, hμK0, C, hC⟩ := frostman_compact hKc hd hK
  refine ⟨μ, hμ, ?_, ?_, C, hC⟩
  · exact measure_mono_null (Set.compl_subset_compl.2 hKA) hμK
  · intro h0
    exact hμK0 (measure_mono_null hKA h0)

/-- **Frostman's lemma for Borel sets.** -/
theorem frostman_borel {d : ℝ} (hd : 0 < d) {A : Set ℂ} (hA : MeasurableSet A)
    (h : μH[d] A ≠ 0) :
    ∃ μ : Measure ℂ, IsFiniteMeasure μ ∧ μ Aᶜ = 0 ∧ μ A ≠ 0 ∧
      ∃ C : ℝ≥0, ∀ (x : ℂ) (r : ℝ), 0 < r → μ (closedBall x r) ≤ C * ENNReal.ofReal r ^ d :=
  frostman_analytic hd hA.analyticSet h

/-- **Frostman's lemma for Borel sets**, stated with `d < dimH A`. -/
theorem frostman_borel_of_lt_dimH {d : ℝ} (hd : 0 < d) {A : Set ℂ} (hA : MeasurableSet A)
    (hlt : ENNReal.ofReal d < dimH A) :
    ∃ μ : Measure ℂ, IsFiniteMeasure μ ∧ μ Aᶜ = 0 ∧ μ A ≠ 0 ∧
      ∃ C : ℝ≥0, ∀ (x : ℂ) (r : ℝ), 0 < r → μ (closedBall x r) ≤ C * ENNReal.ofReal r ^ d := by
  refine frostman_borel hd hA ?_
  have h : ((d.toNNReal : ℝ≥0) : ℝ≥0∞) < dimH A := by rwa [← ENNReal.ofReal.eq_1]
  have := hausdorffMeasure_of_lt_dimH h
  rw [Real.coe_toNNReal d hd.le] at this
  rw [this]
  exact ENNReal.top_ne_zero

end LQGMetricKPZ
