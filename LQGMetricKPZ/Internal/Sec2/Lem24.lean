import LQGMetricKPZ.Internal.KPZ.Moment

/-!
# Lemma 2.4 (`lem:2.4`): moment of the rescaled local diameter

Gwynne–Pfeffer, Lemma 2.4 (tex:L662): for `p ∈ (0, 4 d_γ/γ²)` there is a constant `C`, depending
only on `γ, D, p`, such that for every normalized whole-plane GFF, every `r > 0` and every centre
`z`,
`E[(e^{-ξ h_{2r}(z)} D_h(B_r(z); B_{2r}(z)))^p] ≤ C r^{ξQp}`.
This is the base moment bound `L319.moment_eps` with the reference radius equal to `ρ = 2r`
(S1 P7: the instantiation is at the circle average `h_{2r}`, not `h_r`), and `𝔠_ρ = ρ^{ξQ}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal

open LQGMetric LQGMetric.Blueprint MeasureTheory
open scoped ENNReal

/-- **Lemma 2.4.** -/
theorem lem_2_4 {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {p : ℝ} (hp0 : 0 < p) (hp : p < 4 * dGamma γ / γ ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (h : Ω → DistC), IsNormalizedWPGFF h P →
      ∀ r : ℝ, 0 < r → ∀ z : ℂ,
        AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (-(xiGamma γ * circleAvg (h ω) (2 * r) z))) *
          internalDiam (D (h ω)) (Metric.ball z r) (Metric.ball z (2 * r))) P ∧
        ∫⁻ ω, (ENNReal.ofReal (Real.exp (-(xiGamma γ * circleAvg (h ω) (2 * r) z))) *
          internalDiam (D (h ω)) (Metric.ball z r) (Metric.ball z (2 * r))) ^ p ∂P ≤
        ENNReal.ofReal (r ^ (xiGamma γ * Q γ * p) * C) := by
  obtain ⟨C, hC⟩ := DFGPS.L319.moment_eps Base.prop3_9 hγ0 hγ2 (GM.gm_eq1_15 hγ0 hD) hp0.le hp
  refine ⟨max C 0 * 2 ^ (xiGamma γ * Q γ * p), by positivity, ?_⟩
  intro Ω _ P _ h hh r hr z
  have hρ : 0 < 2 * r := by positivity
  obtain ⟨hm, hI⟩ := hC P h hh (2 * r) (2 * r) hρ le_rfl z
  set ξ := xiGamma γ with hξ
  set c : ℝ → ℝ := fun r => r ^ (ξ * Q γ) with hc
  have e2 : 2 * r / 2 = r := by ring
  rw [e2] at hm hI
  have hsf : ∀ ω, 0 < scaleFac ξ c (h ω) (2 * r) z := fun ω =>
    mul_pos (Real.rpow_pos_of_pos hρ _) (Real.exp_pos _)
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (-(ξ * circleAvg (h ω) (2 * r) z))) *
      internalDiam (D (h ω)) (Metric.ball z r) (Metric.ball z (2 * r)) =
      ENNReal.ofReal (c (2 * r)) *
        (ENNReal.ofReal (scaleFac ξ c (h ω) (2 * r) z)⁻¹ *
          internalDiam (D (h ω)) (Metric.ball z r) (Metric.ball z (2 * r))) := by
    intro ω
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hρ _).le]
    congr 2
    rw [scaleFac, mul_inv, ← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hρ _).ne', one_mul,
      Real.exp_neg]
  set u : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (scaleFac ξ c (h ω) (2 * r) z)⁻¹ *
    internalDiam (D (h ω)) (Metric.ball z r) (Metric.ball z (2 * r)) with hu
  have hpt' : ∀ ω, ENNReal.ofReal (Real.exp (-(ξ * circleAvg (h ω) (2 * r) z))) *
      internalDiam (D (h ω)) (Metric.ball z r) (Metric.ball z (2 * r)) =
      ENNReal.ofReal (c (2 * r)) * u ω := hpt
  simp only [hpt']
  refine ⟨measurable_const.aemeasurable.mul hm, ?_⟩
  have hfun : ∀ ω, (ENNReal.ofReal (c (2 * r)) * u ω) ^ p =
      ENNReal.ofReal (c (2 * r)) ^ p * u ω ^ p := fun ω =>
    ENNReal.mul_rpow_of_nonneg _ _ hp0.le
  simp_rw [hfun]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)]
  refine le_trans (mul_le_mul' le_rfl hI) ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_pos_of_pos hρ _).le hp0.le, ← ENNReal.ofReal_mul
    (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have e3 : c (2 * r) ^ p = (2 * r) ^ (ξ * Q γ * p) := by
    rw [hc]; simp only; rw [← Real.rpow_mul hρ.le]
  rw [e3, div_self (Real.rpow_pos_of_pos hρ _).ne', Real.one_rpow, sub_self, zero_mul,
    zero_div, Real.exp_zero, one_mul, one_mul, Real.mul_rpow (by norm_num) hr.le]
  have h1 := mul_le_mul_of_nonneg_left (le_max_left C 0)
    (mul_nonneg (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) (ξ * Q γ * p))
      (Real.rpow_nonneg hr.le (ξ * Q γ * p)))
  linarith

end LQGMetricKPZ.Internal
