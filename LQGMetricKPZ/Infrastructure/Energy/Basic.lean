import Mathlib

/-!
# The `b`-energy of a measure on `ℂ`, and Frostman measures have finite energy

`rieszKernel b z = ‖z‖₊ ^ (-b)` in `ℝ≥0∞`.  Convention at `z = 0`: `0 ^ (-b)` is `⊤` for `b > 0`,
`1` for `b = 0` and `0` for `b < 0`; so for `b > 0` the diagonal contributes `⊤ · Σ μ{x}²`
(the energy is infinite as soon as `μ` has an atom).

`energy b μ = ∫⁻ x, ∫⁻ y, rieszKernel b (x - y) ∂μ ∂μ`.

Main result: `energy_lt_top_of_frostman` (G-A6a, P13): a finite measure with
`μ (closedBall x r) ≤ C r ^ d` has finite `d'`-energy for `0 ≤ d' < d` (dyadic shells).
-/

open MeasureTheory Metric ENNReal NNReal Filter

namespace LQGMetricKPZ

/-- The Riesz kernel `z ↦ ‖z‖ ^ (-b)` with values in `ℝ≥0∞` (`0 ^ (-b) = ⊤` for `b > 0`). -/
noncomputable def rieszKernel (b : ℝ) (z : ℂ) : ℝ≥0∞ := (‖z‖₊ : ℝ≥0∞) ^ (-b)

lemma rieszKernel_eq_ofReal (b : ℝ) {z : ℂ} (hz : z ≠ 0) :
    rieszKernel b z = ENNReal.ofReal (‖z‖ ^ (-b)) := by
  unfold rieszKernel
  rw [← ENNReal.ofReal_rpow_of_pos (norm_pos_iff.2 hz)]
  congr 2
  simp

lemma measurable_rieszKernel (b : ℝ) : Measurable (rieszKernel b) := by
  unfold rieszKernel
  fun_prop

lemma rieszKernel_le_one {b : ℝ} (hb : 0 ≤ b) {z : ℂ} (hz : 1 ≤ ‖z‖) : rieszKernel b z ≤ 1 := by
  have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz
  rw [rieszKernel_eq_ofReal b hz0]
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  exact Real.rpow_le_one_of_one_le_of_nonpos hz (by linarith)

lemma rieszKernel_le_pow {b : ℝ} (hb : 0 ≤ b) {z : ℂ} {k : ℕ} (hz0 : z ≠ 0)
    (hz : ((1 / 2 : ℝ) ^ (k + 1)) < ‖z‖) :
    rieszKernel b z ≤ ENNReal.ofReal ((2 : ℝ) ^ (((k : ℝ) + 1) * b)) := by
  rw [rieszKernel_eq_ofReal b hz0]
  apply ENNReal.ofReal_le_ofReal
  have h1 : ((1 / 2 : ℝ) ^ (k + 1)) ^ (-b) ≥ ‖z‖ ^ (-b) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hz.le (by linarith)
  refine le_trans h1 (le_of_eq ?_)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
  congr 1
  push_cast; ring


/-- The `b`-energy `∫∫ ‖x - y‖ ^ (-b) dμ dμ` (diagonal infinite for `b > 0` if `μ` has atoms). -/
noncomputable def energy (b : ℝ) (μ : Measure ℂ) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, rieszKernel b (x - y) ∂μ ∂μ

section frostman
variable {μ : Measure ℂ} {d d' : ℝ} {C : ℝ≥0}

lemma measure_singleton_eq_zero_of_frostman (hd : 0 < d)
    (h : ∀ (x : ℂ) (r : ℝ), 0 < r → μ (closedBall x r) ≤ C * ENNReal.ofReal r ^ d) (x : ℂ) :
    μ {x} = 0 := by
  have hlim : Tendsto (fun k : ℕ => (C : ℝ≥0∞) * ENNReal.ofReal ((1 / 2 : ℝ) ^ k) ^ d)
      atTop (nhds 0) := by
    have h0 : Tendsto (fun k : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) atTop (nhds 0) := by
      have := ENNReal.tendsto_ofReal
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
      simpa using this
    have h1 := (ENNReal.continuous_rpow_const (y := d)).tendsto 0 |>.comp h0
    rw [ENNReal.zero_rpow_of_pos hd] at h1
    have h2 := ENNReal.Tendsto.const_mul h1 (Or.inr (ENNReal.coe_ne_top (r := C)))
    simpa using h2
  refine le_antisymm (ge_of_tendsto' hlim fun k => ?_) zero_le
  refine (measure_mono ?_).trans (h x _ (by positivity))
  intro y hy
  rw [Set.mem_singleton_iff] at hy
  subst hy
  simp

lemma rieszKernel_le_tsum {b : ℝ} (hb : 0 ≤ b) (x y : ℂ) (hxy : y ≠ x) :
    rieszKernel b (x - y) ≤ 1 + ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (((k : ℝ) + 1) * b)) *
      (closedBall x ((1 / 2 : ℝ) ^ k)).indicator 1 y := by
  have hz0 : x - y ≠ 0 := sub_ne_zero.2 hxy.symm
  rcases lt_or_ge 1 ‖x - y‖ with h1 | h1
  · exact (rieszKernel_le_one hb h1.le).trans le_self_add
  · obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near_of_lt_one (norm_pos_iff.2 hz0) h1
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    refine (rieszKernel_le_pow hb hz0 hk1).trans (le_trans ?_ le_add_self)
    refine le_trans ?_ (ENNReal.le_tsum k)
    have : y ∈ closedBall x ((1 / 2 : ℝ) ^ k) := by
      rw [mem_closedBall, dist_comm, dist_eq_norm]; exact hk2
    rw [Set.indicator_of_mem this]; simp


lemma term_identity (k : ℕ) (d d' : ℝ) :
    (2 : ℝ) ^ (((k : ℝ) + 1) * d') * (((1 / 2 : ℝ) ^ k) ^ d) =
      (2 : ℝ) ^ d' * ((2 : ℝ) ^ (d' - d)) ^ k := by
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (d' - d)) k, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast ((1 / 2 : ℝ)) k, ← Real.rpow_mul (by norm_num), one_div,
    Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num),
    ← Real.rpow_add (by norm_num)]
  congr 1; ring

lemma tsum_frostman_lt_top (hd : d' < d) :
    ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (((k : ℝ) + 1) * d')) *
      ((C : ℝ≥0∞) * ENNReal.ofReal ((1 / 2 : ℝ) ^ k) ^ d) < ⊤ := by
  have hr : ENNReal.ofReal ((2 : ℝ) ^ (d' - d)) < 1 := by
    rw [← ENNReal.ofReal_one]
    refine (ENNReal.ofReal_lt_ofReal_iff one_pos).2 ?_
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have : ∀ k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (((k : ℝ) + 1) * d')) *
      ((C : ℝ≥0∞) * ENNReal.ofReal ((1 / 2 : ℝ) ^ k) ^ d) =
      (ENNReal.ofReal ((2 : ℝ) ^ d') * C) * ENNReal.ofReal ((2 : ℝ) ^ (d' - d)) ^ k := by
    intro k
    rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_pow (by positivity),
      mul_left_comm, ← ENNReal.ofReal_mul (by positivity), term_identity,
      ENNReal.ofReal_mul (by positivity)]
    ring
  simp_rw [this]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top) ?_
  exact ENNReal.inv_lt_top.2 (tsub_pos_of_lt hr)

/-- **Uniform potential bound** for a Frostman measure. -/
theorem lintegral_rieszKernel_le_of_frostman [IsFiniteMeasure μ] (hd' : 0 ≤ d') (hd : d' < d)
    (h : ∀ (x : ℂ) (r : ℝ), 0 < r → μ (closedBall x r) ≤ C * ENNReal.ofReal r ^ d) (x : ℂ) :
    ∫⁻ y, rieszKernel d' (x - y) ∂μ ≤ μ Set.univ +
      ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (((k : ℝ) + 1) * d')) *
        ((C : ℝ≥0∞) * ENNReal.ofReal ((1 / 2 : ℝ) ^ k) ^ d) := by
  have hd0 : 0 < d := lt_of_le_of_lt hd' hd
  have hae : ∀ᵐ y ∂μ, y ≠ x := by
    have := measure_singleton_eq_zero_of_frostman hd0 h x
    rw [ae_iff]; simpa using this
  calc ∫⁻ y, rieszKernel d' (x - y) ∂μ
      ≤ ∫⁻ y, (1 + ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (((k : ℝ) + 1) * d')) *
          (closedBall x ((1 / 2 : ℝ) ^ k)).indicator 1 y) ∂μ :=
        lintegral_mono_ae (hae.mono fun y hy => rieszKernel_le_tsum hd' x y hy)
    _ = μ Set.univ + ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (((k : ℝ) + 1) * d')) *
          μ (closedBall x ((1 / 2 : ℝ) ^ k)) := by
        rw [lintegral_add_left measurable_const, lintegral_const, one_mul,
          lintegral_tsum fun k => ?_]
        · congr 1
          refine tsum_congr fun k => ?_
          rw [lintegral_const_mul _ (measurable_one.indicator measurableSet_closedBall),
            lintegral_indicator_one measurableSet_closedBall]
        · exact (measurable_one.indicator measurableSet_closedBall).const_mul _ |>.aemeasurable
    _ ≤ _ := by
        gcongr with k
        exact h x _ (by positivity)

/-- **Frostman ⇒ finite energy** (G-A6a, P13): a finite measure with `μ (closedBall x r) ≤ C r^d`
has finite `d'`-energy for every `0 ≤ d' < d`. -/
theorem energy_lt_top_of_frostman [IsFiniteMeasure μ] (hd' : 0 ≤ d') (hd : d' < d)
    (h : ∀ (x : ℂ) (r : ℝ), 0 < r → μ (closedBall x r) ≤ C * ENNReal.ofReal r ^ d) :
    energy d' μ < ⊤ := by
  have hB : μ Set.univ + ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (((k : ℝ) + 1) * d')) *
      ((C : ℝ≥0∞) * ENNReal.ofReal ((1 / 2 : ℝ) ^ k) ^ d) < ⊤ :=
    ENNReal.add_lt_top.2 ⟨measure_lt_top _ _, tsum_frostman_lt_top hd⟩
  unfold energy
  calc ∫⁻ x, ∫⁻ y, rieszKernel d' (x - y) ∂μ ∂μ
      ≤ ∫⁻ _x, (μ Set.univ + ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (((k : ℝ) + 1) * d')) *
        ((C : ℝ≥0∞) * ENNReal.ofReal ((1 / 2 : ℝ) ^ k) ^ d)) ∂μ :=
        lintegral_mono fun x => lintegral_rieszKernel_le_of_frostman hd' hd h x
    _ < ⊤ := by
        rw [lintegral_const]
        exact ENNReal.mul_lt_top hB (measure_lt_top _ _)

end frostman

end LQGMetricKPZ
