import LQGMetricKPZ.Internal.Thick.Reduce
import LQGMetricKPZ.Internal.Reduction.Thick

/-!
# Packet T3b: GHM15 Theorem 4.1, lower bound almost surely, for every measurable set

`LQGMetricKPZ.Internal.thick_lower_ae`: for a whole-plane GFF `h`, a version `H`, a measurable
`A ⊆ ℂ` and `α ∈ [-2, 2]`, almost surely `dim_H A - α²/2 ≤ dim_H (A ∩ T^α)` (in the outer-measure
form `∀ᵐ`, no measurability of the dimension event is claimed).  The corollary
`thick_lower_ae_gffPlusCont` is the same statement for a whole-plane GFF plus a continuous
function.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open LQGMetric

namespace LQGMetricKPZ.Internal

lemma ofReal_le_of_rat_lt {T : ℝ} {x : ℝ≥0∞} (h : ∀ b : ℚ, (b : ℝ) < T → ENNReal.ofReal b ≤ x) :
    ENNReal.ofReal T ≤ x := by
  by_contra hx
  push Not at hx
  have hxt : x ≠ ⊤ := hx.ne_top
  have hT : x.toReal < T := by
    have h1 : ENNReal.ofReal x.toReal < ENNReal.ofReal T := by
      rwa [ENNReal.ofReal_toReal hxt]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).1 h1
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn hT
  have := h b hb2
  rw [ENNReal.ofReal_le_iff_le_toReal hxt] at this
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC} {H : ℝ → ℂ → Ω → ℝ}

theorem thick_lower_ae_nonneg (hh : IsWholePlaneGFF h P) (hH : DFGPS.IsCircleAvgVersion h P H)
    {A : Set ℂ} (hA : MeasurableSet A) {α : ℝ} (hα0 : 0 ≤ α) (hα2 : α ≤ 2) :
    ∀ᵐ ω ∂P, ENNReal.ofReal ((dimH A).toReal - α ^ 2 / 2) ≤
      dimH (A ∩ thickPts (fun ε z => H ε z ω) α) := by
  set D : ℝ := (dimH A).toReal with hD
  have hb : ∀ b : ℚ, ∀ᵐ ω ∂P, (b : ℝ) < D - α ^ 2 / 2 →
      ENNReal.ofReal b ≤ dimH (A ∩ thickPts (fun ε z => H ε z ω) α) := by
    intro b
    by_cases hb0 : (b : ℝ) ≤ 0
    · refine Eventually.of_forall fun ω _ => ?_
      rw [ENNReal.ofReal_of_nonpos hb0]; exact zero_le
    push Not at hb0
    by_cases hbT : (b : ℝ) < D - α ^ 2 / 2
    · have hD0 : 0 < D := by nlinarith [sq_nonneg α]
      have hAt : dimH A ≠ ⊤ := by
        intro ht; rw [hD, ht] at hD0; simp at hD0
      set d : ℝ := ((b : ℝ) + α ^ 2 / 2 + D) / 2 with hd
      have hd0 : 0 < d := by rw [hd]; nlinarith [sq_nonneg α]
      have hdD : d < D := by rw [hd]; linarith
      have hdA : ENNReal.ofReal d < dimH A := by
        rw [← ENNReal.ofReal_toReal hAt]
        exact (ENNReal.ofReal_lt_ofReal_iff hD0).2 hdD
      filter_upwards [thick_lower_ae_pos hh hH hA hα0 hα2 hd0 hdA
        (b := b) (by rw [hd]; linarith)] with ω hω _ using hω
    · exact Eventually.of_forall fun ω hlt => absurd hlt hbT
  filter_upwards [ae_all_iff.2 hb] with ω hω
  exact ofReal_le_of_rat_lt fun b hb' => hω b hb'

/-- **GHM15 Thm 4.1, lower bound, almost surely, every measurable set** (`α ∈ [-2, 2]`). -/
theorem thick_lower_ae (hh : IsWholePlaneGFF h P) (hH : DFGPS.IsCircleAvgVersion h P H)
    {A : Set ℂ} (hA : MeasurableSet A) {α : ℝ} (hα : α ∈ Icc (-2 : ℝ) 2) :
    ∀ᵐ ω ∂P, ENNReal.ofReal ((dimH A).toReal - α ^ 2 / 2) ≤
      dimH (A ∩ thickPts (fun ε z => H ε z ω) α) := by
  rcases le_or_gt 0 α with h0 | h0
  · exact thick_lower_ae_nonneg hh hH hA h0 hα.2
  · have := thick_lower_ae_nonneg (isWholePlaneGFF_neg hh) (isCircleAvgVersion_neg hh hH) hA
      (α := -α) (by linarith) (by linarith [hα.1])
    filter_upwards [this] with ω hω
    rw [thickPts_neg (fun ε z => H ε z ω) α] at hω
    simpa [neg_sq] using hω

/-- the same for a whole-plane GFF plus a continuous function -/
theorem thick_lower_ae_gffPlusCont {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsGFFPlusCont h P) {H : ℝ → ℂ → Ω → ℝ}
    (hH : DFGPS.IsCircleAvgVersion h P H) {A : Set ℂ} (hA : MeasurableSet A) {α : ℝ}
    (hα : α ∈ Icc (-2 : ℝ) 2) :
    ∀ᵐ ω ∂P, ENNReal.ofReal ((dimH A).toReal - α ^ 2 / 2) ≤
      dimH (A ∩ thickPts (fun ε z => H ε z ω) α) := by
  obtain ⟨g, F, hg, hdec⟩ := exists_normalized_decomp hh
  have hHg : DFGPS.IsCircleAvgVersion g P
      (fun r z ω => H r z ω - Real.circleAverage (F ω) z r) := by
    refine ⟨fun ω => ?_, ?_⟩
    · exact (hH.cont ω).sub (continuous_circleAverage_radius_centre (F ω)).continuousOn
    · intro r hr z
      filter_upwards [hH.ae_eq r hr z, CircleAvg.ae_tendsto_mollAvg hg.1 z hr] with ω h1 ⟨a, ha⟩
      have hgω : h ω - ofCont (F ω) = g ω := by
        rw [hdec ω]; simp [addFun]
      have ha' : Tendsto (fun n => CircleAvg.mollAvg (h ω - ofCont (F ω)) n z r) atTop (𝓝 a) := by
        rwa [hgω]
      have := (CircleAvg.circleAvg_eq_sub_ofCont_add ha').2
      rw [hgω] at this
      rw [h1, this]; ring
  filter_upwards [thick_lower_ae hg.1 hHg hA hα] with ω hω
  have e : thickPts (fun ε z => H ε z ω) α =
      thickPts (fun ε z => H ε z ω - Real.circleAverage (F ω) z ε) α := by
    refine thickPts_congr_of_bounded_diff (c := fun ε z => Real.circleAverage (F ω) z ε) ?_ ?_ α
    · intro z
      exact ((continuous_circleAverage_radius_centre (F ω)).comp
        (Continuous.prodMk continuous_id continuous_const)).continuousAt
    · intro ε z; ring
  rw [e]; exact hω

end LQGMetricKPZ.Internal
