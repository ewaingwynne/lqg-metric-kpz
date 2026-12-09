import LQGMetricKPZ.Internal.KPZ.Moment

/-!
# Gaussian exponential moment of a unit-circle average

For a normalized whole-plane GFF, `h_1(z) = h_1(z) - h_1(0)` a.s. is centered Gaussian with variance
at most `2‖z‖` (base `CircleAvg.incCov_self_le`), so `E[e^{t h_1(z)}] ≤ e^{‖z‖ t²}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal

open LQGMetric MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- `E[e^{t h_1(z)}] ≤ e^{‖z‖ t²}` for a normalized whole-plane GFF. -/
theorem lintegral_exp_circleAvg_one_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) (z : ℂ) (t : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (t * circleAvg (h ω) 1 z)) ∂P ≤
      ENNReal.ofReal (Real.exp (‖z‖ * t ^ 2)) := by
  have hae : ∀ᵐ ω ∂P, circleAvg (h ω) 1 z = CircleAvg.cInc h 1 z 1 0 ω := by
    filter_upwards [hh.2] with ω hω
    simp [CircleAvg.cInc, hω]
  rw [lintegral_congr_ae (by
    filter_upwards [hae] with ω hω
    rw [hω])]
  obtain ⟨hmap, hvar⟩ := CircleAvg.map_cInc hh.1 one_pos one_pos z 0
  have hXm : Measurable (CircleAvg.cInc h 1 z 1 0) := CircleAvg.measurable_cInc hh.1 1 z 1 0
  rw [DFGPS.L319.lintegral_exp_of_map hXm hmap]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.2
  have hb : (CircleAvg.incCov z 1 0 1 z 1 0 1) ≤ 2 * ‖z‖ := by
    have := CircleAvg.incCov_self_le (z := z) (w := 0) one_pos one_pos
    simpa using this
  have hv : (((CircleAvg.incCov z 1 0 1 z 1 0 1).toNNReal : NNReal) : ℝ) ≤ 2 * ‖z‖ := by
    rw [Real.coe_toNNReal']
    exact max_le hb (by positivity)
  nlinarith [sq_nonneg t]

/-- Pure real lemma: a constant is absorbed by a small power loss. -/
theorem exists_pow_absorb {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ a r : ℝ, 0 < r → r < r₁ → M * r ^ a ≤ r ^ (a - δ) := by
  refine ⟨min 1 ((M + 1) ^ (-(1 / δ))), lt_min one_pos (Real.rpow_pos_of_pos (by linarith) _), ?_⟩
  intro a r hr hr1
  have hrlt : r < (M + 1) ^ (-(1 / δ)) := lt_of_lt_of_le hr1 (min_le_right _ _)
  have h1 : r ^ δ < (M + 1)⁻¹ := by
    calc r ^ δ < ((M + 1) ^ (-(1 / δ))) ^ δ :=
          Real.rpow_lt_rpow hr.le hrlt hδ
      _ = (M + 1)⁻¹ := by
          rw [← Real.rpow_mul (by linarith)]
          rw [show -(1 / δ) * δ = -1 by field_simp, Real.rpow_neg_one]
  have h2 : M * r ^ δ ≤ 1 := by
    have : M * r ^ δ ≤ M * (M + 1)⁻¹ := by gcongr
    calc M * r ^ δ ≤ M * (M + 1)⁻¹ := this
      _ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith
  have h3 : r ^ (a - δ) = r ^ a / r ^ δ := Real.rpow_sub hr a δ
  rw [h3, le_div_iff₀ (Real.rpow_pos_of_pos hr δ)]
  calc M * r ^ a * r ^ δ = r ^ a * (M * r ^ δ) := by ring
    _ ≤ r ^ a * 1 := by gcongr
    _ = r ^ a := mul_one _

end LQGMetricKPZ.Internal
