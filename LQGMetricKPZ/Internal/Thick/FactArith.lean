import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Packet T1b: factorial growth beats exponentials times polynomials

`exists_mul_pow_le_factorial_rpow`: for `η > 0` and constants `A, K ≥ 1`, eventually
`A * K^n * (n+2)^10 ≤ (n!)^η`.  Used for the `o_n(1)` bookkeeping in the one- and two-point
estimates for perfect points.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Topology

namespace LQGMetricKPZ.Internal

lemma exists_mul_pow_le_factorial_nat (A R : ℝ) (hR : 0 ≤ R) :
    ∃ N : ℕ, ∀ n ≥ N, A * R ^ n ≤ (n.factorial : ℝ) := by
  have h := FloorSemiring.tendsto_pow_div_factorial_atTop R
  have hpos : (0 : ℝ) < 1 / (|A| + 1) := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds hpos))
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [div_lt_iff₀ hf] at h1
  have hRn : 0 ≤ R ^ n := pow_nonneg hR n
  have h2 : R ^ n * (|A| + 1) ≤ n.factorial := by
    have := mul_lt_mul_of_pos_right h1 (by positivity : (0 : ℝ) < |A| + 1)
    have e : 1 / (|A| + 1) * n.factorial * (|A| + 1) = n.factorial := by field_simp
    linarith
  calc A * R ^ n ≤ |A| * R ^ n := mul_le_mul_of_nonneg_right (le_abs_self A) hRn
    _ ≤ R ^ n * (|A| + 1) := by nlinarith
    _ ≤ _ := h2

/-- Factorial growth beats `A K^n (n+2)^10` in the form `(n!)^η`. -/
theorem exists_mul_pow_le_factorial_rpow {η : ℝ} (hη : 0 < η) {A K : ℝ} (hA : 1 ≤ A)
    (hK : 1 ≤ K) :
    ∃ N : ℕ, ∀ n ≥ N, A * K ^ n * ((n : ℝ) + 2) ^ 10 ≤ (n.factorial : ℝ) ^ η := by
  set m : ℕ := ⌈1 / η⌉₊ with hm
  have hm1 : 1 / η ≤ m := Nat.le_ceil _
  have hmpos : 0 < m := by
    have : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm1
    exact_mod_cast this
  have hmr : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hηm : 1 / (m : ℝ) ≤ η := by
    rw [div_le_iff₀ hmr]
    have := (div_le_iff₀ hη).1 hm1
    linarith
  obtain ⟨N, hN⟩ := exists_mul_pow_le_factorial_nat (A ^ m * 2 ^ (20 * m))
    (K ^ m * 2 ^ (10 * m)) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  set x : ℝ := A * K ^ n * ((n : ℝ) + 2) ^ 10 with hx
  have hx1 : 1 ≤ x := by
    have h1 : 1 ≤ K ^ n := one_le_pow₀ hK
    have h2 : 1 ≤ ((n : ℝ) + 2) ^ 10 := one_le_pow₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    rw [hx]
    calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
      _ ≤ _ := by gcongr
  have hn2 : ((n : ℝ) + 2) ≤ 2 ^ (n + 2) := by
    have : n + 2 < 2 ^ (n + 2) := Nat.lt_two_pow_self
    exact_mod_cast this.le
  have hxm : x ^ m ≤ (n.factorial : ℝ) := by
    calc x ^ m = A ^ m * (K ^ m) ^ n * (((n : ℝ) + 2) ^ 10) ^ m := by
          have e : ∀ y : ℝ, (A * K ^ n * y ^ 10) ^ m = A ^ m * (K ^ m) ^ n * (y ^ 10) ^ m :=
            fun y => by ring
          rw [hx]; exact e _
      _ ≤ A ^ m * (K ^ m) ^ n * ((2 ^ (n + 2)) ^ 10) ^ m := by gcongr
      _ = (A ^ m * 2 ^ (20 * m)) * (K ^ m * 2 ^ (10 * m)) ^ n := by
          have e : ∀ t : ℝ, A ^ m * (K ^ m) ^ n * ((t ^ (n + 2)) ^ 10) ^ m =
              (A ^ m * t ^ (20 * m)) * (K ^ m * t ^ (10 * m)) ^ n := fun t => by ring
          exact e 2
      _ ≤ _ := hN n hn
  have hfac : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero n)
  have hx0 : 0 ≤ x := by linarith
  calc x = (x ^ m) ^ (1 / (m : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]
        rw [mul_one_div_cancel hmr.ne', Real.rpow_one]
    _ ≤ (n.factorial : ℝ) ^ (1 / (m : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hxm (by positivity)
    _ ≤ (n.factorial : ℝ) ^ η := Real.rpow_le_rpow_of_exponent_le hfac hηm

end LQGMetricKPZ.Internal
