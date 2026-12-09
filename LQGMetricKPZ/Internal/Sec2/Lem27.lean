import LQGMetricKPZ.Internal.Tiling.Geom43
import LQGMetric.Papers.DFGPS.P4_1StepAnn
import LQGMetric.Papers.LM.L3_4M6
import LQGMetric.Papers.DFGPS.T1_5Asm
import LQGMetric.Papers.DFGPS.L2_3Tail
import LQGMetric.Papers.GM.S1.Eq115

/-!
# Lemma 2.7 (`lem:2.7`): the annulus distance bound with superpolynomially high probability

For a strong LQG metric, a normalized whole-plane GFF `h` with circle-average version `H`, every
`p > 0` and the scale function `c_r = r^{ξQ}`, there are `C, A₀` such that for all `A > A₀`, all
`s > 0` and all centres `z`,
`P[ A⁻¹ s^{ξQ} e^{ξ H(s,z)} > D_h(B̄_{3s/4}(z), ∂B_{3s/2}(z); B_{2s}(z)) ] ≤ C A^{-p}`.
This is DFGPS Proposition 3.1 for the pair of compact connected sets `B̄_{3/4}(0)` and `∂B_{3/2}(0)`
(`DFGPS.P41.ann_bound_general`; the strong metric is a weak metric with `c_r = r^{ξQ}` by
`GM.gm_eq1_15`), with the circle average replaced by its continuous version (a.s. equal at each
fixed `(s, z)`).  (The annulus `B̄_{3s/4} → ∂B_{3s/2}` of the base replaces the pair of circles
`∂B_{7r/8}, ∂B_{5r/8}` of the paper, which is an inessential change of the compact sets.)
Base chain: `DFGPS.P41.ann_bound_general (DFGPS.prop3_1 LM.lmLem3_1a)`, `GM.gm_eq1_15`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal

open LQGMetric LQGMetric.Blueprint Set Metric MeasureTheory
open scoped ENNReal

/-- **Lemma 2.7.** -/
theorem lem27 {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {p : ℝ} (hp : 0 < p) :
    ∃ C A₀ : ℝ, ∀ A : ℝ, A₀ < A →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistC), IsNormalizedWPGFF h P → ∀ {H : ℝ → ℂ → Ω → ℝ},
        DFGPS.IsCircleAvgVersion h P H → ∀ s : ℝ, 0 < s → ∀ z : ℂ,
      P {ω | ¬ (ENNReal.ofReal (A⁻¹ * (s ^ (xiGamma γ * Q γ) * Real.exp (xiGamma γ * H s z ω))) ≤
            DFGPS.setDistIn (D (h ω)) (closedBall z (3 / 4 * s)) (sphere z (3 / 2 * s))
              (ball z (2 * s)))} ≤ ENNReal.ofReal (C * A ^ (-p)) := by
  obtain ⟨C, A₀, H0⟩ := DFGPS.P41.ann_bound_general (DFGPS.prop3_1 LM.lmLem3_1a) hγ0 hγ2
    (GM.gm_eq1_15 hγ0 hD) p hp
  refine ⟨C, A₀, fun A hA Ω _ P _ h hh H hH s hs z => ?_⟩
  refine le_trans (measure_mono_ae ?_) (H0 A hA P h hh s hs z)
  filter_upwards [hH.ae_eq s hs z] with ω hω hbad hgood
  apply hbad
  have : scaleFac (xiGamma γ) (fun r => r ^ (xiGamma γ * Q γ)) (h ω) s z =
      s ^ (xiGamma γ * Q γ) * Real.exp (xiGamma γ * H s z ω) := by
    unfold scaleFac; rw [hω]
  simpa [this] using hgood

end LQGMetricKPZ.Internal
