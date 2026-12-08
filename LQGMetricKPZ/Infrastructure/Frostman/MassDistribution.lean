import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-!
# Mass distribution principle

If a measure `μ` on `ℂ` satisfies `μ (closedBall x r) ≤ C * r ^ d` for all `x` and `r > 0` and charges
a set `A`, then `d ≤ dimH A`.  This is the easy direction accompanying Frostman's lemma.
-/

namespace LQGMetricKPZ

open MeasureTheory Metric Filter Topology
open scoped ENNReal NNReal

/-- If `μ` satisfies the Frostman bound with exponent `d > 0`, then `μ s ≤ C * (ediam s) ^ d`
for every set `s` of finite diameter. -/
lemma frostman_measure_le_ediam {μ : Measure ℂ} {d : ℝ} (hd : 0 < d) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (h : ∀ (x : ℂ) (r : ℝ), 0 < r → μ (closedBall x r) ≤ C * ENNReal.ofReal r ^ d)
    (s : Set ℂ) (hs : ediam s ≠ ⊤) : μ s ≤ C * ediam s ^ d := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  have hsub : ∀ r : ℝ, 0 ≤ r → ediam s ≤ ENNReal.ofReal r → s ⊆ closedBall x r := by
    intro r hr0 hr y hy
    have := (edist_le_ediam_of_mem hx hy).trans hr
    rw [edist_dist] at this
    rw [mem_closedBall, dist_comm]
    exact (ENNReal.ofReal_le_ofReal_iff hr0).1 this
  rcases eq_or_ne (ediam s) 0 with h0 | h0
  · rw [h0, ENNReal.zero_rpow_of_pos hd, mul_zero]
    have hbound : ∀ n : ℕ, μ s ≤ C * ENNReal.ofReal ((1 / 2 : ℝ) ^ n) ^ d := by
      intro n
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
      exact (measure_mono (μ := μ) (hsub _ hpos.le (by rw [h0]; exact zero_le))).trans (h x _ hpos)
    have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
      simpa using this
    have hlim2 : Tendsto (fun n : ℕ => C * ENNReal.ofReal ((1 / 2 : ℝ) ^ n) ^ d) atTop (𝓝 0) := by
      have h1 := (ENNReal.continuous_rpow_const (y := d)).tendsto 0 |>.comp hlim
      rw [ENNReal.zero_rpow_of_pos hd] at h1
      have h2 := ENNReal.Tendsto.const_mul h1 (Or.inr hC)
      simpa using h2
    exact ge_of_tendsto' hlim2 hbound
  · have hpos : 0 < (ediam s).toReal := ENNReal.toReal_pos h0 hs
    have := measure_mono (μ := μ) (hsub _ hpos.le (by rw [ENNReal.ofReal_toReal hs]))
    refine this.trans ((h x _ hpos).trans ?_)
    rw [ENNReal.ofReal_toReal hs]

/-- **Mass distribution principle** (easy half of Frostman's lemma). -/
theorem le_dimH_of_frostman (μ : Measure ℂ) {d : ℝ≥0} {C : ℝ≥0}
    (h : ∀ (x : ℂ) (r : ℝ), 0 < r → μ (closedBall x r) ≤ C * ENNReal.ofReal r ^ (d : ℝ))
    {A : Set ℂ} (hA : μ A ≠ 0) : (d : ℝ≥0∞) ≤ dimH A := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp
  have hd : (0 : ℝ) < d := by exact_mod_cast pos_iff_ne_zero.2 hd0
  set c : ℝ≥0∞ := (C : ℝ≥0∞) + 1 with hc
  have hc0 : c ≠ 0 := by simp [hc]
  have hctop : c ≠ ⊤ := by simp [hc]
  have h' : ∀ (x : ℂ) (r : ℝ), 0 < r → μ (closedBall x r) ≤ c * ENNReal.ofReal r ^ (d : ℝ) := by
    intro x r hr
    refine (h x r hr).trans ?_
    gcongr
    exact le_self_add
  have key : c⁻¹ • μ ≤ μH[(d : ℝ)] := by
    refine Measure.le_hausdorffMeasure (d : ℝ) (c⁻¹ • μ) 1 one_pos fun s hs => ?_
    have hs' : ediam s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hs
    rw [Measure.smul_apply, smul_eq_mul]
    calc c⁻¹ * μ s ≤ c⁻¹ * (c * ediam s ^ (d : ℝ)) := by
          gcongr; exact frostman_measure_le_ediam hd hctop h' s hs'
      _ = ediam s ^ (d : ℝ) := by rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul]
  apply le_dimH_of_hausdorffMeasure_ne_zero
  intro h0
  have h1 : (c⁻¹ • μ) A = 0 := le_antisymm (h0 ▸ key A) zero_le
  rw [Measure.smul_apply, smul_eq_mul] at h1
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact (ENNReal.inv_ne_zero.2 hctop) h2
  · exact hA h2

end LQGMetricKPZ
