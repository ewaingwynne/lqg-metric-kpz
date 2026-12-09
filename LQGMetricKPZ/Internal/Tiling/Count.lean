import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Markov's inequality for counts of (possibly non-measurable) events

`measure_count_gt_le`: for events `E i` (`i ∈ s`, arbitrary sets; `P` acts as an outer measure),
`P {ω | T < #{i ∈ s | ω ∈ E i}} ≤ T⁻¹ ∑_{i∈s} P (E i)` (S2 G6a: measurable hulls).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal

open MeasureTheory Set
open scoped ENNReal

open Classical in
theorem measure_count_gt_le {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) (s : Finset ι)
    (E : ι → Set Ω) {T : ℝ} (hT : 0 < T) :
    P {ω | T < (({i ∈ s | ω ∈ E i}.card : ℕ) : ℝ)} ≤
      (ENNReal.ofReal T)⁻¹ * ∑ i ∈ s, P (E i) := by
  classical
  set F : Ω → ℝ≥0∞ := fun ω => ∑ i ∈ s, (toMeasurable P (E i)).indicator 1 ω with hF
  have hFm : Measurable F :=
    Finset.measurable_sum _ fun i _ => measurable_one.indicator (measurableSet_toMeasurable _ _)
  have hsub : {ω | T < (({i ∈ s | ω ∈ E i}.card : ℕ) : ℝ)} ⊆ {ω | ENNReal.ofReal T ≤ F ω} := by
    intro ω hω
    have h1 : ENNReal.ofReal T ≤ (({i ∈ s | ω ∈ E i}.card : ℕ) : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hω.le
    refine h1.trans ?_
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : ω ∈ E i
    · simp [h, subset_toMeasurable P (E i) h]
    · simp [h]
  have hmark := mul_meas_ge_le_lintegral hFm (ENNReal.ofReal T) (μ := P)
  have hint : ∫⁻ ω, F ω ∂P = ∑ i ∈ s, P (E i) := by
    rw [hF, lintegral_finsetSum _ fun i _ => measurable_one.indicator (measurableSet_toMeasurable _ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lintegral_indicator_one (measurableSet_toMeasurable _ _), measure_toMeasurable]
  rw [hint] at hmark
  have hT' : ENNReal.ofReal T ≠ 0 := by simpa using hT
  calc P _ ≤ P {ω | ENNReal.ofReal T ≤ F ω} := measure_mono hsub
    _ ≤ _ := by
      calc P {ω | ENNReal.ofReal T ≤ F ω}
          = (ENNReal.ofReal T)⁻¹ * (ENNReal.ofReal T * P {ω | ENNReal.ofReal T ≤ F ω}) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hT' ENNReal.ofReal_ne_top, one_mul]
        _ ≤ _ := by gcongr

end LQGMetricKPZ.Internal
