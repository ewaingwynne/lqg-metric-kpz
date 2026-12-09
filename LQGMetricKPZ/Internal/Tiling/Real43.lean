import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Lemma 4.3: real-analysis estimates (S2 G12, `lem:4.3#direct-combine`)

`exponent_bound`: for `n ≤ t m`, with `φ(t) = 2t - (1-tβ)²/(2ξ²t)`,
`2n - (m(1-η) - nβ)²/(2ξ²(n+K)) ≤ m (φ(t) + δ)` for a suitable `η` (independent of `m`) and all
large `m`: the exponent is increasing in `n` so the maximum is at `n = tm`.
`eventually_add_one_le_exp`: `t m + 1 ≤ e^{c m}` for large `m`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal

open Filter

lemma exponent_bound {ξ β t K δ : ℝ} (hξ : 0 < ξ) (hβ : 0 < β) (ht0 : 0 < t) (htβ : t * β < 1)
    (hK : 0 < K) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ η < 1 - t * β ∧ ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ n : ℕ, (n : ℝ) ≤ t * m →
      2 * n - ((m : ℝ) * (1 - η) - n * β) ^ 2 / (2 * ξ ^ 2 * (n + K)) ≤
        m * (2 * t - (1 - t * β) ^ 2 / (2 * ξ ^ 2 * t) + δ) := by
  set a : ℝ := 1 - t * β with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  have hξ2 : 0 < ξ ^ 2 := by positivity
  set η : ℝ := min (a / 2) (δ * ξ ^ 2 * t / (2 * a)) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by positivity)
  have hη1 : η < a := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hη2 : η ≤ δ * ξ ^ 2 * t / (2 * a) := min_le_right _ _
  have hStepA : a ^ 2 / (2 * ξ ^ 2 * t) - δ / 2 ≤ (a - η) ^ 2 / (2 * ξ ^ 2 * t) := by
    have h1 : 2 * a * η ≤ δ * ξ ^ 2 * t := by
      have := (le_div_iff₀ (by positivity : 0 < 2 * a)).1 hη2
      linarith
    have h2 : a ^ 2 - δ * ξ ^ 2 * t ≤ (a - η) ^ 2 := by nlinarith [sq_nonneg η]
    calc a ^ 2 / (2 * ξ ^ 2 * t) - δ / 2 = (a ^ 2 - δ * ξ ^ 2 * t) / (2 * ξ ^ 2 * t) := by
          field_simp
      _ ≤ _ := by gcongr
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (a - η) ^ 2 / (2 * ξ ^ 2) := ⟨_, rfl⟩
  have hb0 : 0 < b := by
    rw [hb]
    have : 0 < a - η := by linarith
    positivity
  obtain ⟨M, hM⟩ := exists_nat_ge (2 * b * K / (δ * t ^ 2))
  refine ⟨η, hη0, by linarith, M + 1, fun m hm n hn => ?_⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hmpos : 0 < (m : ℝ) := by linarith
  have hMm : (M : ℝ) ≤ m := by exact_mod_cast (by omega : M ≤ m)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  -- monotonicity in n
  have hX : 0 ≤ (m : ℝ) * (1 - η) - (t * m) * β := by
    have : (m : ℝ) * (1 - η) - (t * m) * β = m * (a - η) := by rw [ha]; ring
    rw [this]; exact mul_nonneg hmpos.le (by linarith)
  have hXn : (m : ℝ) * (1 - η) - (t * m) * β ≤ (m : ℝ) * (1 - η) - n * β := by
    have := mul_le_mul_of_nonneg_right hn hβ.le; linarith
  have hmono : ((m : ℝ) * (1 - η) - (t * m) * β) ^ 2 / (2 * ξ ^ 2 * (t * m + K)) ≤
      ((m : ℝ) * (1 - η) - n * β) ^ 2 / (2 * ξ ^ 2 * (n + K)) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    have h1 : ((m : ℝ) * (1 - η) - (t * m) * β) ^ 2 ≤ ((m : ℝ) * (1 - η) - n * β) ^ 2 :=
      pow_le_pow_left₀ hX hXn 2
    have h2 : (2 * ξ ^ 2 * (n + K))⁻¹ ≥ (2 * ξ ^ 2 * (t * m + K))⁻¹ := by
      apply inv_anti₀ (by positivity); nlinarith
    calc _ ≤ ((m : ℝ) * (1 - η) - n * β) ^ 2 * (2 * ξ ^ 2 * (t * m + K))⁻¹ := by gcongr
      _ ≤ _ := by gcongr
  have hid : ((m : ℝ) * (1 - η) - (t * m) * β) ^ 2 / (2 * ξ ^ 2 * (t * m + K)) =
      m * (b / (t + K / m)) := by
    have : (m : ℝ) * (1 - η) - (t * m) * β = m * (a - η) := by rw [ha]; ring
    rw [this, hb]
    field_simp
  -- the 1/(t+κ) estimate
  have hκ : b / t - b * (K / m) / t ^ 2 ≤ b / (t + K / m) := by
    have hκ0 : 0 < K / m := by positivity
    rw [div_sub_div _ _ ht0.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hb0 hκ0, mul_pos (mul_pos hb0 hκ0) hκ0, sq_nonneg (K / m)]
  have hsmall : b * (K / m) / t ^ 2 ≤ δ / 2 := by
    have h : 2 * b * K ≤ m * (δ * t ^ 2) := (div_le_iff₀ (by positivity)).1 (hM.trans hMm)
    rw [mul_div_assoc', div_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hb' : b / t = (a - η) ^ 2 / (2 * ξ ^ 2 * t) := by rw [hb]; field_simp
  have hfinal : 2 * (t * m) - ((m : ℝ) * (1 - η) - (t * m) * β) ^ 2 / (2 * ξ ^ 2 * (t * m + K)) ≤
      m * (2 * t - a ^ 2 / (2 * ξ ^ 2 * t) + δ) := by
    rw [hid]
    have h3 : b / (t + K / m) ≥ a ^ 2 / (2 * ξ ^ 2 * t) - δ := by
      rw [hb'] at hκ
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hmpos.le
    linarith
  linarith

lemma eventually_add_one_le_exp (t : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → t * m + 1 ≤ Real.exp (c * m) := by
  obtain ⟨M, hM⟩ := exists_nat_ge (2 * |t| / c ^ 2)
  refine ⟨M, fun m hm => ?_⟩
  have hm' : (M : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1 := Real.quadratic_le_exp_of_nonneg (x := c * m) (by positivity)
  have h2 : 2 * |t| ≤ c ^ 2 * m := by
    have := (div_le_iff₀ (by positivity : 0 < c ^ 2)).1 (hM.trans hm')
    linarith
  have h3 : t * m ≤ |t| * m := mul_le_mul_of_nonneg_right (le_abs_self t) hm0
  nlinarith [mul_nonneg hc.le hm0, mul_le_mul_of_nonneg_right h2 hm0]

end LQGMetricKPZ.Internal
