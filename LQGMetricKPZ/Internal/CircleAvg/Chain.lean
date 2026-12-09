import LQGMetricKPZ.Internal.CircleAvg.Block
import Mathlib.Algebra.Order.Chebyshev

/-!
# Packet G1, step 4: moments along a chain of scales

The moment `E|H_r(z) - H_1(0)|^(2m)` of the increment from the unit circle at the origin to a circle
of radius `2^(-k) 9/8` is polynomial in `k`: the increment is written as a telescoping sum of `k + 2`
increments, each with variance at most `2 + 2 ‖z‖` (bound `incCov_self_le` of the base), and
`|Σ x_j|^(2m) ≤ n^(2m-1) Σ |x_j|^(2m)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory LQGMetric LQGMetric.DFGPS
open scoped NNReal ENNReal

namespace LQGMetricKPZ.Internal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {h : Ω → DistC}
  {H : ℝ → ℂ → Ω → ℝ}

/-- Moments of a chain of increments: `E|cInc(g N, g 0)|^(2m) ≤ N^(2m) c_m V^m`. -/
theorem lintegral_cInc_chain (hh : IsWholePlaneGFF h P) (g : ℕ → ℝ × ℂ) (N m : ℕ) (hm : 0 < m)
    (hpos : ∀ j ≤ N, 0 < (g j).1) {V : ℝ}
    (hV : ∀ j < N, 2 * ((|(g j).1 - (g (j + 1)).1| + ‖(g j).2 - (g (j + 1)).2‖) /
      min (g j).1 (g (j + 1)).1) ≤ V) :
    ∫⁻ ω, ENNReal.ofReal (|CircleAvg.cInc h (g N).1 (g N).2 (g 0).1 (g 0).2 ω| ^ (2 * m)) ∂P ≤
      ENNReal.ofReal ((N : ℝ) ^ (2 * m) * (gaussMom m * V ^ m)) := by
  set x : ℕ → Ω → ℝ := fun j ω =>
    CircleAvg.cInc h (g (j + 1)).1 (g (j + 1)).2 (g j).1 (g j).2 ω with hx
  have htel : ∀ ω, CircleAvg.cInc h (g N).1 (g N).2 (g 0).1 (g 0).2 ω =
      ∑ j ∈ Finset.range N, x j ω := by
    intro ω
    simp only [hx, CircleAvg.cInc]
    rw [Finset.sum_range_sub (fun j => circleAvg (h ω) (g j).1 (g j).2) N]
  have hxmeas : ∀ j, Measurable (x j) := fun j => CircleAvg.measurable_cInc hh _ _ _ _
  obtain ⟨n, hn⟩ : ∃ n, 2 * m = n + 1 := ⟨2 * m - 1, by omega⟩
  have hpt : ∀ ω, ENNReal.ofReal (|CircleAvg.cInc h (g N).1 (g N).2 (g 0).1 (g 0).2 ω| ^ (2 * m))
      ≤ ENNReal.ofReal ((N : ℝ) ^ n) * ∑ j ∈ Finset.range N,
          ENNReal.ofReal (|x j ω| ^ (2 * m)) := by
    intro ω
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [htel ω, hn]
    calc |∑ j ∈ Finset.range N, x j ω| ^ (n + 1)
        ≤ (∑ j ∈ Finset.range N, |x j ω|) ^ (n + 1) := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ((Finset.range N).card : ℝ) ^ n * ∑ j ∈ Finset.range N, |x j ω| ^ (n + 1) :=
          pow_sum_le_card_mul_sum_pow (fun j _ => abs_nonneg _) n
      _ = _ := by simp
  have hterm : ∀ j ∈ Finset.range N, ∫⁻ ω, ENNReal.ofReal (|x j ω| ^ (2 * m)) ∂P ≤
      ENNReal.ofReal (gaussMom m * V ^ m) := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    refine (lintegral_cInc_moment hh (hpos (j + 1) hj') (hpos j hj'.le) _ _ m).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have h0 : 0 ≤ 2 * ((|(g (j + 1)).1 - (g j).1| + ‖(g (j + 1)).2 - (g j).2‖) /
        min (g (j + 1)).1 (g j).1) := by
      have := lt_min (hpos (j + 1) hj') (hpos j hj'.le)
      positivity
    have := hV j hj'
    rw [abs_sub_comm, norm_sub_rev, min_comm] at this
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 this m) (gaussMom_nonneg m)
  calc ∫⁻ ω, ENNReal.ofReal (|CircleAvg.cInc h (g N).1 (g N).2 (g 0).1 (g 0).2 ω| ^ (2 * m)) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal ((N : ℝ) ^ n) * ∑ j ∈ Finset.range N,
          ENNReal.ofReal (|x j ω| ^ (2 * m)) ∂P := lintegral_mono hpt
    _ = ENNReal.ofReal ((N : ℝ) ^ n) * ∑ j ∈ Finset.range N,
          ∫⁻ ω, ENNReal.ofReal (|x j ω| ^ (2 * m)) ∂P := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum]
        intro j _
        exact Measurable.ennreal_ofReal (by have := hxmeas j; fun_prop)
    _ ≤ ENNReal.ofReal ((N : ℝ) ^ n) * ∑ j ∈ Finset.range N,
          ENNReal.ofReal (gaussMom m * V ^ m) := by gcongr with j hj; exact hterm j hj
    _ = ENNReal.ofReal ((N : ℝ) ^ (2 * m) * (gaussMom m * V ^ m)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hn]
        congr 1
        ring

/-- The chain from `(1, 0)` down the scales `2^(-j)` at the centre `z`, ending at radius
`2^(-k) 9/8`. -/
def chainPt (k : ℕ) (z : ℂ) (j : ℕ) : ℝ × ℂ :=
  if j = 0 then (1, 0) else if j ≤ k + 1 then ((1 / 2 : ℝ) ^ (j - 1), z)
    else ((1 / 2 : ℝ) ^ k * (9 / 8), z)

lemma chainPt_pos (k : ℕ) (z : ℂ) (j : ℕ) : 0 < (chainPt k z j).1 := by
  unfold chainPt
  split_ifs <;> simp

lemma chainPt_var (k : ℕ) (z : ℂ) {Z : ℝ} (hz : ‖z‖ ≤ Z) (j : ℕ) (hj : j < k + 2) :
    2 * ((|(chainPt k z j).1 - (chainPt k z (j + 1)).1| +
        ‖(chainPt k z j).2 - (chainPt k z (j + 1)).2‖) /
      min (chainPt k z j).1 (chainPt k z (j + 1)).1) ≤ 2 + 2 * Z := by
  have hZ : 0 ≤ Z := (norm_nonneg z).trans hz
  rcases j with _ | i
  · have h1 : chainPt k z 1 = (1, z) := by simp [chainPt]
    have h0 : chainPt k z 0 = (1, 0) := by simp [chainPt]
    rw [h1, h0]
    simp
    linarith
  · by_cases hik : i < k
    · have e1 : chainPt k z (i + 1) = ((1 / 2 : ℝ) ^ i, z) := by
        simp [chainPt]; intro; omega
      have e2 : chainPt k z (i + 1 + 1) = ((1 / 2 : ℝ) ^ (i + 1), z) := by
        simp [chainPt]; omega
      rw [e1, e2]
      have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ (i + 1) := by positivity
      have hle : (1 / 2 : ℝ) ^ (i + 1) ≤ (1 / 2 : ℝ) ^ i := by
        apply pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ i)
      simp only [sub_self, norm_zero, add_zero, min_eq_right hle]
      rw [abs_of_nonneg (by linarith), pow_succ]
      have : (1 / 2 : ℝ) ^ i - (1 / 2 : ℝ) ^ i * (1 / 2) = (1 / 2) ^ i * (1 / 2) := by ring
      rw [this, div_self (by positivity)]
      linarith
    · have hik' : i = k := by omega
      subst hik'
      have e1 : chainPt i z (i + 1) = ((1 / 2 : ℝ) ^ i, z) := by
        simp [chainPt]
      have e2 : chainPt i z (i + 1 + 1) = ((1 / 2 : ℝ) ^ i * (9 / 8), z) := by
        simp [chainPt]
      rw [e1, e2]
      have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ i := by positivity
      simp only [sub_self, norm_zero, add_zero]
      rw [min_eq_left (by nlinarith)]
      have : |(1 / 2 : ℝ) ^ i - (1 / 2 : ℝ) ^ i * (9 / 8)| = (1 / 2 : ℝ) ^ i * (1 / 8) := by
        have e : (1 / 2 : ℝ) ^ i - (1 / 2 : ℝ) ^ i * (9 / 8) = -((1 / 2 : ℝ) ^ i * (1 / 8)) := by ring
        rw [e, abs_neg, abs_of_pos (by positivity)]
      rw [this]
      field_simp
      linarith

/-- Moment of the increment from `(1,0)` to a point at scale `2^(-k)`. -/
theorem lintegral_cInc_center (hh : IsWholePlaneGFF h P) (k m : ℕ) (hm : 0 < m) (z : ℂ) {Z : ℝ}
    (hz : ‖z‖ ≤ Z) :
    ∫⁻ ω, ENNReal.ofReal (|CircleAvg.cInc h ((1 / 2 : ℝ) ^ k * (9 / 8)) z 1 0 ω| ^ (2 * m)) ∂P ≤
      ENNReal.ofReal (((k : ℝ) + 2) ^ (2 * m) * (gaussMom m * (2 + 2 * Z) ^ m)) := by
  have := lintegral_cInc_chain hh (chainPt k z) (k + 2) m hm (fun j _ => chainPt_pos k z j)
    (V := 2 + 2 * Z) (fun j hj => chainPt_var k z hz j hj)
  have e0 : chainPt k z 0 = (1, 0) := by simp [chainPt]
  have eN : chainPt k z (k + 2) = ((1 / 2 : ℝ) ^ k * (9 / 8), z) := by simp [chainPt]
  rw [e0, eN] at this
  simpa using this

end LQGMetricKPZ.Internal
