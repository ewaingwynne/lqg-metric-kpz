import LQGMetricKPZ.Internal.Tiling.Geom43
import LQGMetricKPZ.Internal.Tiling.Gauss43
import LQGMetricKPZ.Internal.Tiling.Lem41Geom
import LQGMetricKPZ.Internal.Reduction.Normalize

/-!
# Lemma 4.3: the per-square estimate (`lem:4.3#direct-combine`, route `lem:4.3#route-direct`)

For `S ∈ 𝒟_n`, `A > 1`, `A > A₀`: with `x = ((m - nξQ) log 2 - log A)/ξ ≥ 0`,
`P[S ∈ ℛ_m] ≤ C₀ A^{-p} + exp(-x²/(2(n log 2 + 2 log 3)))`.

Base chain: `DFGPS.P41.ann_bound_general (DFGPS.prop3_1 LM.lmLem3_1a)` (= DFGPS Proposition 3.1 for
the annulus `B̄_{3s/4}(z) → ∂B_{3s/2}(z)` in `B_{2s}(z)` at every centre, unconditional),
`GM.gm_eq1_15` (strong ⇒ weak, `c_r = r^{ξQ}`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal

open LQGMetric LQGMetric.Blueprint Set Metric Complex MeasureTheory
open scoped ENNReal

lemma DSq.norm_center_le {q : DSq} (hq : q.InUnit) : ‖q.center‖ ≤ 2 := by
  have h := mem_unitSq.1 (DSq.center_mem_unitSq hq)
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [abs_of_nonneg h.1, abs_of_nonneg h.2.2.1]; linarith [h.2.1, h.2.2.2]

lemma log_side (q : DSq) : Real.log q.side = -(q.n * Real.log 2) := by
  unfold DSq.side
  rw [Real.log_pow, Real.log_inv]; ring

theorem lem43_per_square {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {p : ℝ} (hp : 0 < p) :
    ∃ C₀ A₀ : ℝ, ∀ A : ℝ, A₀ < A → 1 < A →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistC), IsNormalizedWPGFF h P → ∀ (n m : ℕ) (q : DSq), q ∈ dyadicIdx n →
        ∀ x : ℝ, 0 ≤ x → x = (((m : ℝ) - n * (xiGamma γ * Q γ)) * Real.log 2 - Real.log A) /
            xiGamma γ →
          P {ω | q ∈ tilingOf (D (h ω)) m} ≤ ENNReal.ofReal (C₀ * A ^ (-p)) +
            ENNReal.ofReal (Real.exp (-(x ^ 2) /
              (2 * ((n : ℝ) * Real.log 2 + 2 * Real.log 3)))) := by
  have hξ := Base.xiGamma_pos hγ0
  have hweak := GM.gm_eq1_15 hγ0 hD
  obtain ⟨C₀, A₀, H⟩ := DFGPS.P41.ann_bound_general (DFGPS.prop3_1 LM.lmLem3_1a) hγ0 hγ2 hweak p hp
  refine ⟨C₀, A₀, fun A hA hA1 Ω _ P _ h hh n m q hq x hx0 hxdef => ?_⟩
  have hq' := mem_dyadicIdx.1 hq
  have hside1 : q.side ≤ 1 := q.side_le_one
  have hlen : ∀ᵐ ω ∂P, (D (h ω)).IsLength := hD.length P h (isGFFPlusCont_of_isWholePlaneGFF' hh.1)
  have hN : P {ω | ¬ (D (h ω)).IsLength} = 0 := ae_iff.1 hlen
  have hP1 := H A hA P h hh q.side q.side_pos q.center
  have hP2 := circleAvg_lower_tail P hh (DSq.norm_center_le hq'.2) q.side_pos hside1 hx0
  rw [log_side, neg_neg] at hP2
  rw [hq'.1] at hP2
  have hΛ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set G : Set Ω := {ω | ENNReal.ofReal (A⁻¹ * scaleFac (xiGamma γ) (fun r => r ^ (xiGamma γ * Q γ))
      (h ω) q.side q.center) ≤ DFGPS.setDistIn (D (h ω)) (closedBall q.center (3 / 4 * q.side))
        (sphere q.center (3 / 2 * q.side)) (ball q.center (2 * q.side))} with hG
  have hsub : {ω | q ∈ tilingOf (D (h ω)) m} ⊆
      (Gᶜ ∪ {ω | circleAvg (h ω) q.side q.center ≤ -x}) ∪ {ω | ¬ (D (h ω)).IsLength} := by
    intro ω hω
    by_cases hl : (D (h ω)).IsLength
    · by_cases hg : ω ∈ G
      · left; right
        have h1 : boundaryDist (D (h ω)) q.set q.side ≤ ENNReal.ofReal ((2⁻¹ : ℝ) ^ m) := hω.2.1
        have h2 := setDistIn_le_boundaryDist hl q
        have h3 : ENNReal.ofReal (A⁻¹ * scaleFac (xiGamma γ) (fun r => r ^ (xiGamma γ * Q γ))
            (h ω) q.side q.center) ≤ ENNReal.ofReal ((2⁻¹ : ℝ) ^ m) := hg.trans (h2.trans h1)
        rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
        have hApos : 0 < A := by linarith
        have hsf : 0 < scaleFac (xiGamma γ) (fun r => r ^ (xiGamma γ * Q γ))
            (h ω) q.side q.center := by
          unfold scaleFac
          exact mul_pos (Real.rpow_pos_of_pos q.side_pos _) (Real.exp_pos _)
        have hpos : 0 < A⁻¹ * scaleFac (xiGamma γ) (fun r => r ^ (xiGamma γ * Q γ))
            (h ω) q.side q.center := mul_pos (inv_pos.2 hApos) hsf
        have h4 := Real.log_le_log hpos h3
        rw [Real.log_mul (inv_ne_zero hApos.ne') hsf.ne', Real.log_inv] at h4
        unfold scaleFac at h4
        dsimp only at h4
        rw [Real.log_mul (Real.rpow_pos_of_pos q.side_pos _).ne' (Real.exp_pos _).ne',
          Real.log_rpow q.side_pos, Real.log_exp, log_side, Real.log_pow, Real.log_inv] at h4
        rw [hq'.1] at h4
        simp only [mem_ofPred_eq]
        have h5 : xiGamma γ * circleAvg (h ω) q.side q.center ≤ xiGamma γ * (-x) := by
          have : xiGamma γ * x = ((m : ℝ) - n * (xiGamma γ * Q γ)) * Real.log 2 - Real.log A := by
            rw [hxdef]; field_simp
          nlinarith
        exact le_of_mul_le_mul_left h5 hξ
      · left; left; exact hg
    · right; exact hl
  calc P {ω | q ∈ tilingOf (D (h ω)) m}
      ≤ P ((Gᶜ ∪ {ω | circleAvg (h ω) q.side q.center ≤ -x}) ∪ {ω | ¬ (D (h ω)).IsLength}) :=
        measure_mono hsub
    _ ≤ P (Gᶜ ∪ {ω | circleAvg (h ω) q.side q.center ≤ -x}) + 0 :=
        (measure_union_le _ _).trans (by rw [hN])
    _ ≤ P Gᶜ + P {ω | circleAvg (h ω) q.side q.center ≤ -x} := by
        rw [add_zero]; exact measure_union_le _ _
    _ ≤ _ := add_le_add hP1 hP2

end LQGMetricKPZ.Internal
