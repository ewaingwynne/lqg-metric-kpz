import LQGMetric.Statement.LQGMetric
import Mathlib.Topology.MetricSpace.HausdorffDimension
import LQGMetricKPZ.Frozen.Defs.DimQ
import LQGMetricKPZ.Frozen.Anchors.thm_1_8_euclid
import LQGMetricKPZ.Internal.Cor.Params
import LQGMetricKPZ.Internal.Cor.Rect
import LQGMetricKPZ.Internal.Cor.Values

/-!
# Corollaries 1.10 and 1.11: shared deterministic assembly

From the almost-sure event of the sealed anchor `thm_1_8_euclid` (1.15): any Borel set `X` with
`dim^γ X ≤ t < 2/(ξQ)` has `dim_H X ≤ h(t)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace LQGMetricKPZ.Internal.Cor

open LQGMetric MeasureTheory Set Filter
open scoped ENNReal

theorem hfun_eq (ξ Q s : ℝ) :
    hfun ξ Q s = (ξ * s) * (Q - ξ * s + Real.sqrt (4 - 2 * Q * (ξ * s) + (ξ * s) ^ 2)) := by
  unfold hfun
  have : 4 - 2 * Q * ξ * s + ξ ^ 2 * s ^ 2 = 4 - 2 * Q * (ξ * s) + (ξ * s) ^ 2 := by ring
  rw [this]

theorem hfun_one (ξ Q : ℝ) :
    hfun ξ Q 1 = ξ * (Q - ξ + Real.sqrt (ξ ^ 2 - 2 * Q * ξ + 4)) := by
  unfold hfun
  have : 4 - 2 * Q * ξ * 1 + ξ ^ 2 * 1 ^ 2 = ξ ^ 2 - 2 * Q * ξ + 4 := by ring
  rw [this]; ring

/-- Monotonicity of `h` on `[0, 2/(ξQ)]`. -/
theorem hfun_mono {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ 2 / (xiGamma γ * Q γ)) :
    hfun (xiGamma γ) (Q γ) s ≤ hfun (xiGamma γ) (Q γ) t := by
  have hξ : 0 < xiGamma γ := DG.xiGamma_pos hγ0
  have hQ := WC.Q_gt_two hγ0 hγ2
  rw [hfun_eq, hfun_eq]
  apply hfun_u_mono hQ.le (mul_nonneg hξ.le hs) (mul_le_mul_of_nonneg_left hst hξ.le)
  rw [le_div_iff₀ (by linarith)]
  rw [le_div_iff₀ (mul_pos hξ (by linarith))] at ht
  nlinarith

/-- The deterministic step: the event of (1.15) for the set `X` and `dim^γ X ≤ t < 2/(ξQ)` give
`dim_H X ≤ h(t)`. -/
theorem dimH_le_hfun {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : ContMetric} {X : Set ℂ}
    (H : (dimQ D X < ENNReal.ofReal (2 / (xiGamma γ * Q γ)) →
        dimH X ≤ ENNReal.ofReal (xiGamma γ * (dimQ D X).toReal *
          (Q γ - xiGamma γ * (dimQ D X).toReal + Real.sqrt (4
            - 2 * Q γ * xiGamma γ * (dimQ D X).toReal
            + xiGamma γ ^ 2 * (dimQ D X).toReal ^ 2)))) ∧
      (ENNReal.ofReal (2 / (xiGamma γ * Q γ)) ≤ dimQ D X → dimH X ≤ 2))
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 2 / (xiGamma γ * Q γ))
    (hdim : dimQ D X ≤ ENNReal.ofReal t) :
    dimH X ≤ ENNReal.ofReal (hfun (xiGamma γ) (Q γ) t) := by
  have hlt : dimQ D X < ENNReal.ofReal (2 / (xiGamma γ * Q γ)) :=
    hdim.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 ht)
  refine (H.1 hlt).trans (ENNReal.ofReal_le_ofReal ?_)
  have hs : (dimQ D X).toReal ≤ t := ENNReal.toReal_le_of_le_ofReal ht0 hdim
  exact hfun_mono hγ0 hγ2 ENNReal.toReal_nonneg hs ht.le

/-- Corollary 1.10 core: every `D_h`-curve of finite length. -/
theorem cor_1_10_core {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsGFFPlusCont h P) :
    ∀ᵐ ω ∂P, ∀ (a b : ℝ) (η : ℝ → ℂ), a ≤ b → ContinuousOn ((D (h ω)).pt ∘ η) (Icc a b) →
      (D (h ω)).len η a b ≠ ⊤ →
      dimH (η '' Icc a b) ≤ ENNReal.ofReal (hfun (xiGamma γ) (Q γ) 1) := by
  filter_upwards [LQGMetricKPZ.thm_1_8_euclid hγ0 hγ2 hD P hh] with ω hω a b η hab hc hL
  refine dimH_le_hfun hγ0 hγ2 (hω _ (measurableSet_image_Icc hc)) zero_le_one
    (one_lt_two_div hγ0 hγ2) ?_
  simpa using dimQ_image_le_one hab hc hL

/-- Corollary 1.11 core: Borel sets of quantum dimension at most `2` at `γ = √(8/3)`, `d_γ = 4`. -/
theorem cor_1_11_core (hd : dGamma (Real.sqrt (8 / 3)) = 4)
    {D : DistC → ContMetric} (hD : IsStrongLQGMetric (Real.sqrt (8 / 3)) D) {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistC}
    (hh : IsGFFPlusCont h P) :
    ∀ᵐ ω ∂P, ∀ X : Set ℂ, MeasurableSet X → dimQ (D (h ω)) X ≤ 2 →
      dimH X ≤ ENNReal.ofReal ((3 + 2 * Real.sqrt 2) / 3) := by
  have hγ0 : 0 < Real.sqrt (8 / 3) := by positivity
  have hγ2 : Real.sqrt (8 / 3) < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  filter_upwards [LQGMetricKPZ.thm_1_8_euclid hγ0 hγ2 hD P hh] with ω hω X hX hq
  rw [← hfun_two_sqrt83 hd]
  refine dimH_le_hfun hγ0 hγ2 (hω X hX) (by norm_num) (two_lt_two_div_sqrt83 hd) ?_
  simpa using hq

end LQGMetricKPZ.Internal.Cor

end
