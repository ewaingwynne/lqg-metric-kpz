import LQGMetricKPZ.Internal.BaseInputs
import LQGMetric.Papers.DFGPS.L3_19Fin

/-!
# The unit-scale diameter moment (DFGPS (3.31), specialised to a strong metric)

Specialisation of the base lemma `LQGMetric.DFGPS.L319.moment_eps` to a strong LQG metric (so that
`𝔠_r = r^{ξQ}`), the reference radius `r = 1`, and with the unconditional input `Prop3_9`
discharged.

* `LQGMetricKPZ.Base.prop3_9`: DFGPS Proposition 3.9, unconditionally.
* `LQGMetricKPZ.Internal.moment_unit`: for `0 ≤ p < 4 d_γ/γ²` there is a constant `C ≥ 0`, uniform
  in the probability space, the radius `ρ ∈ (0,1]` and the centre `z`, with
  `E[(e^{-ξ h_1(z)} diam(B_{ρ/2}(z); B_ρ(z)))^p] ≤ ρ^{ξQp - ξ²p²/2} C`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Base

open LQGMetric LQGMetric.Blueprint

/-- **DFGPS Proposition 3.9**, unconditionally. -/
theorem prop3_9 : DFGPS.Prop3_9 :=
  DFGPS.prop3_9_of (DFGPS.prop3_1 LM.lmLem3_1a)
    (DFGPS.dfgpsScaling_of_lem3_6 LM.lmLem3_1a
      (DFGPS.L36.lem3_6_of_DG LQGMetricKPZ.Base.dgThm1_5KU LQGMetricKPZ.Base.dgProp3_21))

end LQGMetricKPZ.Base

namespace LQGMetricKPZ.Internal

open LQGMetric LQGMetric.Blueprint MeasureTheory
open scoped ENNReal

/-- **(3.31) at unit reference scale, strong metric.** -/
theorem moment_unit {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < 4 * dGamma γ / γ ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (h : Ω → DistC), IsNormalizedWPGFF h P →
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∀ z : ℂ,
        AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (-(xiGamma γ * circleAvg (h ω) 1 z))) *
          internalDiam (D (h ω)) (Metric.ball z (ρ / 2)) (Metric.ball z ρ)) P ∧
        ∫⁻ ω, (ENNReal.ofReal (Real.exp (-(xiGamma γ * circleAvg (h ω) 1 z))) *
          internalDiam (D (h ω)) (Metric.ball z (ρ / 2)) (Metric.ball z ρ)) ^ p ∂P ≤
        ENNReal.ofReal (ρ ^ (xiGamma γ * Q γ * p - xiGamma γ ^ 2 * p ^ 2 / 2) * C) := by
  obtain ⟨C, hC⟩ := DFGPS.L319.moment_eps Base.prop3_9 hγ0 hγ2 (GM.gm_eq1_15 hγ0 hD) hp0 hp
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro Ω _ P _ h hh ρ hρ hρ1 z
  obtain ⟨hm, hI⟩ := hC P h hh ρ 1 hρ hρ1 z
  have hfun : ∀ ω, ENNReal.ofReal (scaleFac (xiGamma γ) (fun r : ℝ => r ^ (xiGamma γ * Q γ))
      (h ω) 1 z)⁻¹ = ENNReal.ofReal (Real.exp (-(xiGamma γ * circleAvg (h ω) 1 z))) := by
    intro ω
    rw [scaleFac, Real.one_rpow, one_mul, Real.exp_neg]
  simp only [hfun] at hm hI
  refine ⟨hm, hI.trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  have e1 : (ρ ^ (xiGamma γ * Q γ) / (1 : ℝ) ^ (xiGamma γ * Q γ)) ^ p *
      Real.exp ((Real.log 1 - Real.log ρ) * (p * xiGamma γ) ^ 2 / 2) =
      ρ ^ (xiGamma γ * Q γ * p - xiGamma γ ^ 2 * p ^ 2 / 2) := by
    have e2 : Real.exp ((Real.log 1 - Real.log ρ) * (p * xiGamma γ) ^ 2 / 2) =
        ρ ^ (-((p * xiGamma γ) ^ 2 / 2)) := by
      rw [Real.rpow_def_of_pos hρ, Real.log_one]; congr 1; ring
    rw [Real.one_rpow, div_one, ← Real.rpow_mul hρ.le, e2, ← Real.rpow_add hρ]
    congr 1; ring
  rw [e1]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.rpow_nonneg hρ.le _)

end LQGMetricKPZ.Internal
