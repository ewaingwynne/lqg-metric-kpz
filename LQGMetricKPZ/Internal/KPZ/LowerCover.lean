import LQGMetricKPZ.Infrastructure.BallContent
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-!
# Deterministic covering facts for the lower bound of Theorem 1.4

* `exists_ball_cover_centres`: if `dim_H Y < x` then `Y ⊆ ℂ` has, for every `ε > 0`, a countable
  cover by Euclidean open balls `B(z_j, s_j)` with centres `z_j ∈ Y` and `∑ s_j^x < ε`.
* `dimH_le_of_covers`: a sequence of covers whose `ℓ`-weighted diameter sums are at most `2^{-n}`
  forces `dim_H A ≤ ℓ`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal

open MeasureTheory Filter Topology
open scoped ENNReal

/-- Covers with balls centred in `Y`. -/
theorem exists_ball_cover_centres {Y : Set ℂ} (hY : Y.Nonempty) {x : ℝ}
    (hx : dimH Y < ENNReal.ofReal x) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (z : ℕ → ℂ) (s : ℕ → ℝ), (∀ j, z j ∈ Y) ∧ (∀ j, 0 < s j) ∧
      Y ⊆ ⋃ j, Metric.ball (z j) (s j) ∧ ∑' j, ENNReal.ofReal (s j) ^ x < ε := by
  have hxpos : 0 < x := ENNReal.ofReal_pos.1 (lt_of_le_of_lt bot_le hx)
  have hμ : μH[x] Y = 0 := by
    have := hausdorffMeasure_of_dimH_lt (s := Y) (d := x.toNNReal) hx
    rwa [Real.coe_toNNReal x hxpos.le] at this
  have hbc : ballContent x Y = 0 := ballContent_eq_zero_of_hausdorffMeasure_eq_zero hxpos hμ
  have hK0 : (2 : ℝ≥0∞) ^ x ≠ 0 := (ENNReal.rpow_pos_of_nonneg (by norm_num) hxpos.le).ne'
  have hKT : (2 : ℝ≥0∞) ^ x ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hxpos.le (by norm_num)
  have hlt : ballContent x Y < ε / 2 ^ x := by
    rw [hbc]; exact ENNReal.div_pos hε.ne' hKT
  unfold ballContent at hlt
  simp only [iInf_lt_iff] at hlt
  obtain ⟨c, r, hr, hcov, hsum⟩ := hlt
  classical
  let z : ℕ → ℂ := fun j =>
    if h : (Metric.ball (c j) (r j) ∩ Y).Nonempty then h.some else hY.some
  have hzY : ∀ j, z j ∈ Y := by
    intro j
    simp only [z]
    split_ifs with h
    · exact h.some_mem.2
    · exact hY.some_mem
  refine ⟨z, fun j => 2 * r j, hzY, fun j => by linarith [hr j], ?_, ?_⟩
  · intro y hy
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcov hy)
    refine Set.mem_iUnion.2 ⟨j, ?_⟩
    have hne : (Metric.ball (c j) (r j) ∩ Y).Nonempty := ⟨y, hj, hy⟩
    have hz : z j ∈ Metric.ball (c j) (r j) := by
      simp only [z, hne, ↓reduceDIte]; exact hne.some_mem.1
    rw [Metric.mem_ball] at hj hz ⊢
    calc dist y (z j) ≤ dist y (c j) + dist (c j) (z j) := dist_triangle _ _ _
      _ < r j + r j := by rw [dist_comm (c j) (z j)]; exact add_lt_add hj hz
      _ = 2 * r j := by ring
  · have e : ∀ j, ENNReal.ofReal (2 * r j) ^ x = 2 ^ x * ENNReal.ofReal (r j) ^ x := by
      intro j
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ hxpos.le]
      simp
    simp_rw [e]
    rw [ENNReal.tsum_mul_left]
    calc 2 ^ x * ∑' j, ENNReal.ofReal (r j) ^ x < 2 ^ x * (ε / 2 ^ x) :=
          (ENNReal.mul_lt_mul_iff_right hK0 hKT).2 hsum
      _ = ε := ENNReal.mul_div_cancel hK0 hKT

/-- If, for infinitely many scales `n`, `A` is covered by sets `t n j` with
`∑_j diam(t n j)^ℓ ≤ 2^{-n}` then `dim_H A ≤ ℓ`. -/
theorem dimH_le_of_covers {M : Type*} [MetricSpace M] {A : Set M} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (t : ℕ → ℕ → Set M) (hcov : ∀ n, A ⊆ ⋃ j, t n j)
    (hsmall : ∀ᶠ n : ℕ in atTop, ∑' j, Metric.ediam (t n j) ^ ℓ ≤ (2⁻¹ : ℝ≥0∞) ^ n) :
    dimH A ≤ ENNReal.ofReal ℓ := by
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  have hlim : Tendsto (fun n : ℕ => (2⁻¹ : ℝ≥0∞) ^ n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  set r : ℕ → ℝ≥0∞ := fun n => ((2⁻¹ : ℝ≥0∞) ^ n) ^ (1 / ℓ) with hr
  have hrlim : Tendsto r atTop (𝓝 0) := by
    have := (ENNReal.continuous_rpow_const (y := 1 / ℓ)).tendsto 0 |>.comp hlim
    rwa [ENNReal.zero_rpow_of_pos (by positivity)] at this
  have hdiam : ∀ᶠ n : ℕ in atTop, ∀ j, Metric.ediam (t n j) ≤ r n := by
    filter_upwards [hsmall] with n hn j
    have h1 : Metric.ediam (t n j) ^ ℓ ≤ (2⁻¹ : ℝ≥0∞) ^ n :=
      (ENNReal.le_tsum j).trans hn
    exact (ENNReal.le_rpow_inv_iff hℓ).2 h1 |>.trans (by simp [hr, one_div])
  have hμ := Measure.hausdorffMeasure_le_liminf_tsum ℓ A r hrlim t hdiam
    (Eventually.of_forall hcov)
  have hz : liminf (fun n => ∑' j, Metric.ediam (t n j) ^ ℓ) atTop = 0 := by
    refine le_antisymm ?_ bot_le
    calc liminf (fun n => ∑' j, Metric.ediam (t n j) ^ ℓ) atTop
        ≤ liminf (fun n : ℕ => (2⁻¹ : ℝ≥0∞) ^ n) atTop :=
          liminf_le_liminf hsmall
      _ = 0 := hlim.liminf_eq
  have hμ0 : μH[ℓ] A = 0 := le_antisymm (hz ▸ hμ) bot_le
  have := dimH_le_of_hausdorffMeasure_ne_top (s := A) (d := ℓ.toNNReal)
    (by rw [Real.coe_toNNReal ℓ hℓ.le, hμ0]; exact ENNReal.zero_ne_top)
  exact this

end LQGMetricKPZ.Internal
