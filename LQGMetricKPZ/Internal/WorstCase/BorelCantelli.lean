import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Borel–Cantelli for events with geometrically decaying probabilities
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal.WC

open MeasureTheory Filter
open scoped ENNReal

/-- if `P(E_n) ≤ C 2^{-αn}` with `α > 0`, then a.s. `ω ∉ E_n` for all large `n` -/
theorem ae_eventually_notMem_geom {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (E : ℕ → Set Ω) (C α : ℝ) (hα : 0 < α)
    (h : ∀ n : ℕ, P (E n) ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(α * n)))) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ E n := by
  refine ae_eventually_notMem ?_
  set r : ℝ := (2 : ℝ) ^ (-α) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hge : ∀ n : ℕ, (2 : ℝ) ^ (-(α * n)) = r ^ n := by
    intro n
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
  have hs : Summable fun n : ℕ => max C 0 * r ^ n :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  refine ne_top_of_le_ne_top (b := ∑' n : ℕ, ENNReal.ofReal (max C 0 * r ^ n)) ?_ ?_
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
    exact ENNReal.ofReal_ne_top
  · refine ENNReal.tsum_le_tsum fun n => (h n).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hge]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

end LQGMetricKPZ.Internal.WC
