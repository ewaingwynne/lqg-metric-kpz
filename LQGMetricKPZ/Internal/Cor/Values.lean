import LQGMetricKPZ.Internal.Cor.Params

/-!
# Numerical values at `γ = √(8/3)`, `d_γ = 4`

Then `ξ = 1/√6`, `Q = 5/√6`, `ξQ = 5/6`, `h(1) = (4 + √15)/6`, `h(2) = (3 + 2√2)/3`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace LQGMetricKPZ.Internal.Cor

open LQGMetric

private theorem sqrt_eq_of_sq {x y : ℝ} (hy : 0 ≤ y) (h : y ^ 2 = x) : Real.sqrt x = y := by
  rw [← h, Real.sqrt_sq hy]

/-- `√(8/3) = 2√6/3`. -/
theorem sqrt_eight_thirds : Real.sqrt (8 / 3) = 2 * Real.sqrt 6 / 3 := by
  apply sqrt_eq_of_sq (by positivity)
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)
  nlinarith

/-- `ξ = √6/6` at `γ = √(8/3)`, `d_γ = 4`. -/
theorem xiGamma_sqrt83 (hd : dGamma (Real.sqrt (8 / 3)) = 4) :
    xiGamma (Real.sqrt (8 / 3)) = Real.sqrt 6 / 6 := by
  unfold xiGamma
  rw [hd, sqrt_eight_thirds]; ring

/-- `Q = 5√6/6` at `γ = √(8/3)`. -/
theorem Q_sqrt83 : Q (Real.sqrt (8 / 3)) = 5 * Real.sqrt 6 / 6 := by
  unfold Q
  rw [sqrt_eight_thirds]
  have h6 : 0 < Real.sqrt 6 := by positivity
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)
  field_simp
  nlinarith

/-- `ξ Q = 5/6`. -/
theorem xiQ_sqrt83 (hd : dGamma (Real.sqrt (8 / 3)) = 4) :
    xiGamma (Real.sqrt (8 / 3)) * Q (Real.sqrt (8 / 3)) = 5 / 6 := by
  rw [xiGamma_sqrt83 hd, Q_sqrt83]
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)
  nlinarith

/-- `2 < 2/(ξQ)` at `γ = √(8/3)`. -/
theorem two_lt_two_div_sqrt83 (hd : dGamma (Real.sqrt (8 / 3)) = 4) :
    2 < 2 / (xiGamma (Real.sqrt (8 / 3)) * Q (Real.sqrt (8 / 3))) := by
  rw [xiQ_sqrt83 hd]; norm_num

/-- `h(1) = (4 + √15)/6`. -/
theorem hfun_one_sqrt83 (hd : dGamma (Real.sqrt (8 / 3)) = 4) :
    hfun (xiGamma (Real.sqrt (8 / 3))) (Q (Real.sqrt (8 / 3))) 1 = (4 + Real.sqrt 15) / 6 := by
  unfold hfun
  rw [xiGamma_sqrt83 hd, Q_sqrt83]
  have h6 := Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)
  have h6p : 0 < Real.sqrt 6 := by positivity
  have h15 : Real.sqrt 15 = Real.sqrt 6 * Real.sqrt (5 / 2) := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hr : Real.sqrt (4 - 2 * (5 * Real.sqrt 6 / 6) * (Real.sqrt 6 / 6) * 1 +
      (Real.sqrt 6 / 6) ^ 2 * 1 ^ 2) = Real.sqrt (5 / 2) := by
    congr 1; nlinarith
  rw [hr, h15]
  nlinarith

/-- `h(2) = (3 + 2√2)/3`. -/
theorem hfun_two_sqrt83 (hd : dGamma (Real.sqrt (8 / 3)) = 4) :
    hfun (xiGamma (Real.sqrt (8 / 3))) (Q (Real.sqrt (8 / 3))) 2 = (3 + 2 * Real.sqrt 2) / 3 := by
  unfold hfun
  rw [xiGamma_sqrt83 hd, Q_sqrt83]
  have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h2p : 0 < Real.sqrt 2 := by positivity
  have h3p : 0 < Real.sqrt 3 := by positivity
  have hr : Real.sqrt (4 - 2 * (5 * Real.sqrt 6 / 6) * (Real.sqrt 6 / 6) * 2 +
      (Real.sqrt 6 / 6) ^ 2 * 2 ^ 2) = 2 * Real.sqrt 3 / 3 := by
    apply sqrt_eq_of_sq (by positivity)
    rw [h6]; nlinarith
  rw [hr, h6]
  nlinarith

end LQGMetricKPZ.Internal.Cor

end
