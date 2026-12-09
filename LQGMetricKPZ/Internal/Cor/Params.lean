import LQGMetric.Statement.LQGMetric
import LQGMetric.Papers.DG.BallMass
import LQGMetric.Papers.DG.XiQBound
import LQGMetricKPZ.Internal.BaseInputs
import LQGMetricKPZ.Internal.WorstCase.RealQ

/-!
# Parameter facts for Corollaries 1.10 and 1.11

* `2 < d_γ` for `γ ∈ (0,2)` (from `GMXiQBound` and `1 ≤ d_γ`), hence `ξ < 1` and `ξQ < 2`;
* the function `h(s) = ξ s (Q − ξ s + √(4 − 2Qξ s + ξ² s²))` of (1.15) is monotone on `[0, 2/(ξQ)]`
  (it equals `2 − (u − R(u))²/2` with `u = ξ s`, `R(u) = √(u² − 2Qu + 4)`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace LQGMetricKPZ.Internal.Cor

open LQGMetric

/-- `GMXiQBound`, unconditionally (Ding–Gwynne Thm 1.5 route). -/
theorem gmXiQBound' : Blueprint.GMXiQBound :=
  DG.gmXiQBound_of_dgThm1_5'
    (DG.wire_dgThm1_5_of DG.L37Q.dgLem3_7 (DG.dgProp3_16_of_lem37 DG.L37Q.dgLem3_7)
      Base.dzzInputsDGForm)

/-- **`2 < d_γ`** for `γ ∈ (0,2)`. -/
theorem two_lt_dGamma {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) : 2 < dGamma γ := by
  have hd1 : 1 ≤ dGamma γ := DG.one_le_dGamma DG.chiLeTwo hγ0 hγ2
  have hB := gmXiQBound' γ hγ0 hγ2
  have hd0 : 0 < dGamma γ := by linarith
  unfold xiGamma Q at hB
  generalize dGamma γ = d at hd1 hd0 hB ⊢
  by_contra hcon
  push Not at hcon
  have key : (γ / d * (2 / γ + γ / 2) - 1 - (γ / d) ^ 2 / 2) * (2 * d ^ 2) =
      -(2 * d ^ 2 - (4 + γ ^ 2) * d + γ ^ 2) := by
    field_simp; ring
  have hneg : (γ / d * (2 / γ + γ / 2) - 1 - (γ / d) ^ 2 / 2) * (2 * d ^ 2) < 0 :=
    mul_neg_of_neg_of_pos hB (by positivity)
  rw [key] at hneg
  nlinarith [mul_nonneg (sub_nonneg.2 hd1) (sub_nonneg.2 hcon), sq_nonneg γ,
    mul_nonneg (sub_nonneg.2 hd1) (sq_nonneg γ), mul_nonneg (sub_nonneg.2 hcon) (sq_nonneg γ)]

theorem xiGamma_lt_one' {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) : xiGamma γ < 1 := by
  have := two_lt_dGamma hγ0 hγ2
  unfold xiGamma
  rw [div_lt_one (by linarith)]
  linarith

/-- `ξ Q < 2`. -/
theorem xiGamma_mul_Q_lt_two {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) :
    xiGamma γ * Q γ < 2 := by
  have hB := gmXiQBound' γ hγ0 hγ2
  have h1 := xiGamma_lt_one' hγ0 hγ2
  have h0 : 0 < xiGamma γ := DG.xiGamma_pos hγ0
  nlinarith

/-- `1 < 2/(ξQ)`. -/
theorem one_lt_two_div {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) :
    1 < 2 / (xiGamma γ * Q γ) := by
  have h := xiGamma_mul_Q_lt_two hγ0 hγ2
  have h0 : 0 < xiGamma γ * Q γ := mul_pos (DG.xiGamma_pos hγ0) (by linarith [WC.Q_gt_two hγ0 hγ2])
  rw [lt_div_iff₀ h0]; linarith

/-- The function `h` of (1.15). -/
def hfun (ξ Q s : ℝ) : ℝ := ξ * s * (Q - ξ * s + Real.sqrt (4 - 2 * Q * ξ * s + ξ ^ 2 * s ^ 2))

/-- Monotonicity in the variable `u = ξ s ∈ [0, 2/Q]` (with `Q ≥ 2`). -/
theorem hfun_u_mono {Q : ℝ} (hQ : 2 ≤ Q) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 2 / Q) :
    u * (Q - u + Real.sqrt (4 - 2 * Q * u + u ^ 2)) ≤
      v * (Q - v + Real.sqrt (4 - 2 * Q * v + v ^ 2)) := by
  have hQ0 : 0 < Q := by linarith
  have hvQ : v * Q ≤ 2 := by rwa [le_div_iff₀ hQ0] at hv
  have hv2 : v ≤ 1 := by nlinarith
  have hR : ∀ w : ℝ, 0 ≤ 4 - 2 * Q * w + w ^ 2 → 0 ≤ w → w ≤ v →
      w * (Q - w + Real.sqrt (4 - 2 * Q * w + w ^ 2)) =
        2 - (w - Real.sqrt (4 - 2 * Q * w + w ^ 2)) ^ 2 / 2 := by
    intro w hw _ _
    have := Real.sq_sqrt hw
    nlinarith
  have hrad : ∀ w : ℝ, 0 ≤ w → w ≤ v → 0 ≤ 4 - 2 * Q * w + w ^ 2 := by
    intro w h0 h1
    nlinarith
  rw [hR u (hrad u hu (huv)) hu huv, hR v (hrad v (hu.trans huv) le_rfl) (hu.trans huv) le_rfl]
  set Ru := Real.sqrt (4 - 2 * Q * u + u ^ 2) with hRu
  set Rv := Real.sqrt (4 - 2 * Q * v + v ^ 2) with hRv
  have hRu0 : 0 ≤ Ru := Real.sqrt_nonneg _
  have hRv0 : 0 ≤ Rv := Real.sqrt_nonneg _
  have hRu2 : Ru ^ 2 = 4 - 2 * Q * u + u ^ 2 := Real.sq_sqrt (hrad u hu huv)
  have hRv2 : Rv ^ 2 = 4 - 2 * Q * v + v ^ 2 := Real.sq_sqrt (hrad v (hu.trans huv) le_rfl)
  -- `R v ≤ R u`
  have hRle : Rv ≤ Ru := by
    apply le_of_sq_le_sq _ hRu0
    · rw [hRu2, hRv2]
      nlinarith [mul_nonneg (sub_nonneg.2 huv) (by linarith : (0:ℝ) ≤ 2 * Q - u - v)]
  -- `v ≤ R v`
  have hvR : v ≤ Rv := by
    apply le_of_sq_le_sq _ hRv0
    rw [hRv2]; nlinarith
  have huR : u ≤ Ru := hvR.trans' huv |>.trans hRle
  nlinarith

end LQGMetricKPZ.Internal.Cor

end
