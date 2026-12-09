import LQGMetric.Field.CircleAvgProc
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Lemma 4.3: Gaussian tail of `h_r(z) - h_1(0)` (`lem:4.3#direct-gaussian-tail`, S2 G2, G6)

For a normalized whole-plane GFF `h` on a probability space, `‖z‖ ≤ 2` and `0 < r ≤ 1`:
`Var(h_r(z) - h_1(0)) ≤ -log r + 2 log 3` (`var_cInc_le`) and the lower tail
`P[h_r(z) ≤ -x] ≤ exp(-x² / (2 (-log r + 2 log 3)))` for `x ≥ 0` (`circleAvg_lower_tail`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal

open LQGMetric LQGMetric.CircleAvg MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal

lemma posLog_le_log_three {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 3) : Real.posLog y ≤ Real.log 3 := by
  rw [Real.posLog_apply]
  refine max_le (Real.log_nonneg (by norm_num)) ?_
  rcases hy0.eq_or_lt with h | h
  · rw [← h, Real.log_zero]; exact Real.log_nonneg (by norm_num)
  · exact Real.log_le_log h hy

/-- `Var(h_r(z) - h_1(0))` is at most `-log r + 2 log 3` for `‖z‖ ≤ 2`, `0 < r ≤ 1`. -/
lemma incCov_le {z : ℂ} (hz : ‖z‖ ≤ 2) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    incCov z r 0 1 z r 0 1 ≤ -Real.log r + 2 * Real.log 3 := by
  have h1 : circCov z r z r = Real.log r := by
    rw [circCov_center z hr0 r hr0, inv_mul_cancel₀ hr0.ne']; simp
  have h2 : circCov 0 1 0 1 = 0 := by
    rw [circCov_center 0 one_pos 1 one_pos]; simp
  have h3 : circCov z r 0 1 ≤ Real.log 3 := by
    unfold circCov
    refine Real.circleAverage_mono_on_of_le_circle
      ((continuous_circLog one_ne_zero 0).continuousOn.circleIntegrable') fun x hx => ?_
    rw [circLog_eq one_ne_zero, Real.log_one, zero_add, inv_one, one_mul, zero_sub, norm_neg]
    refine posLog_le_log_three (norm_nonneg _) ?_
    rw [mem_sphere_iff_norm, abs_of_pos hr0] at hx
    calc ‖x‖ = ‖(x - z) + z‖ := by ring_nf
      _ ≤ ‖x - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ 3 := by linarith
  have h4 : circCov 0 1 z r ≤ Real.log 3 := by
    unfold circCov
    refine Real.circleAverage_mono_on_of_le_circle
      ((continuous_circLog hr0.ne' z).continuousOn.circleIntegrable') fun x hx => ?_
    rw [circLog_eq hr0.ne']
    rw [mem_sphere_iff_norm, abs_of_pos one_pos, sub_zero] at hx
    have hzx : ‖z - x‖ ≤ 3 := by
      calc ‖z - x‖ ≤ ‖z‖ + ‖x‖ := norm_sub_le _ _
        _ ≤ 3 := by linarith
    have hge : 1 ≤ r⁻¹ * 3 := by
      rw [← div_eq_inv_mul, le_div_iff₀ hr0]; linarith
    have h5 : Real.posLog (r⁻¹ * ‖z - x‖) ≤ Real.posLog (r⁻¹ * 3) :=
      Real.posLog_le_posLog (by
        have := mul_nonneg (inv_nonneg.2 hr0.le) (norm_nonneg (z - x)); linarith)
        (mul_le_mul_of_nonneg_left hzx (inv_nonneg.2 hr0.le))
    have e : Real.posLog (r⁻¹ * 3) = Real.log 3 - Real.log r := by
      rw [Real.posLog_eq_log (by rw [abs_of_nonneg (by positivity)]; exact hge),
        Real.log_mul (inv_ne_zero hr0.ne') (by norm_num), Real.log_inv]
      ring
    linarith
  unfold incCov
  rw [h1, h2]
  linarith

/-- **Gaussian lower tail** of `h_r(z)` for a normalized whole-plane GFF. -/
theorem circleAvg_lower_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) {z : ℂ} (hz : ‖z‖ ≤ 2)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) {x : ℝ} (hx : 0 ≤ x) :
    P {ω | circleAvg (h ω) r z ≤ -x} ≤
      ENNReal.ofReal (Real.exp (-(x ^ 2) / (2 * (-Real.log r + 2 * Real.log 3)))) := by
  set V : ℝ := -Real.log r + 2 * Real.log 3 with hV
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlogr : Real.log r ≤ 0 := Real.log_nonpos hr0.le hr1
  have hV0 : 0 < V := by rw [hV]; linarith
  obtain ⟨hmap, -⟩ := map_cInc hh.1 hr0 one_pos z 0
  set v := incCov z r 0 1 z r 0 1 with hv
  have hvV : v ≤ V := incCov_le hz hr0 hr1
  set Z := cInc h r z 1 0 with hZ
  have hlaw : HasLaw Z (gaussianReal 0 v.toNNReal) P :=
    ⟨(measurable_cInc hh.1 r z 1 0).aemeasurable, hmap⟩
  set t : ℝ := -x / V with ht
  have ht0 : t ≤ 0 := by rw [ht]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hV0.le
  have hm := mgf_gaussianReal hlaw t
  have hint : Integrable (fun ω => Real.exp (t * Z ω)) P := by
    rw [← mgf_pos_iff, hm]; exact Real.exp_pos _
  have hch := measure_le_le_exp_mul_mgf (μ := P) (X := Z) (-x) ht0 hint
  rw [hm] at hch
  have hv' : ((v.toNNReal : NNReal) : ℝ) ≤ V := by
    rw [Real.coe_toNNReal']; exact max_le hvV hV0.le
  have hbound : P.real {ω | Z ω ≤ -x} ≤ Real.exp (-(x ^ 2) / (2 * V)) := by
    refine hch.trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : ((v.toNNReal : NNReal) : ℝ) * t ^ 2 / 2 ≤ V * t ^ 2 / 2 := by
      have := sq_nonneg t; nlinarith
    have e : -t * -x = -(x ^ 2 / V) := by rw [ht]; field_simp
    have e2 : V * t ^ 2 / 2 = x ^ 2 / (2 * V) := by rw [ht]; field_simp
    have e3 : -(x ^ 2) / (2 * V) = -(x ^ 2 / V) + x ^ 2 / (2 * V) := by field_simp; ring
    rw [e, e3]
    linarith
  have hN : P {ω | ¬ circleAvg (h ω) 1 0 = 0} = 0 := ae_iff.1 hh.2
  calc P {ω | circleAvg (h ω) r z ≤ -x} ≤ P ({ω | Z ω ≤ -x} ∪ {ω | ¬ circleAvg (h ω) 1 0 = 0}) := by
        refine measure_mono fun ω hω => ?_
        by_cases h0 : circleAvg (h ω) 1 0 = 0
        · left; simp only [mem_ofPred_eq, hZ, cInc, h0, sub_zero] at hω ⊢; exact hω
        · right; exact h0
    _ ≤ P {ω | Z ω ≤ -x} + 0 := (measure_union_le _ _).trans (by rw [hN])
    _ = ENNReal.ofReal (P.real {ω | Z ω ≤ -x}) := by
        rw [add_zero, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hbound

end LQGMetricKPZ.Internal
