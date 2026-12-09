import LQGMetricKPZ.Internal.Reduction.Normalize
import LQGMetricKPZ.Internal.Anchors.exists_circleAvgVersion
import LQGMetricKPZ.Frozen.Defs.ThickPts
import LQGMetric.Papers.DFGPS.L2_3Tail
import LQGMetric.Field.CircleAvgCont
import LQGMetric.Field.CircleAvgRate

/-!
# Reduction of thick points to the normalized field

For `h = g + F` with `g` a normalized whole-plane GFF and `F` a continuous function, a circle-average
version `H` of `h` yields the circle-average version `H_g r z ω := H r z ω - circleAverage (F ω) z r`
of `g`.  The thick-point sets of `H` and `H_g` agree because `circleAverage (F ω) z ε` stays bounded
as `ε → 0` while `log ε⁻¹ → ∞`.

* `thickPts_congr_of_bounded_diff`: the deterministic fact.
* `exists_normalized_version`: the normalized field `g`, its version `H_g`, the equality of quantum
  dimensions (a.s., for all sets) and of thick-point sets (for every sample point).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal

open LQGMetric MeasureTheory Filter Topology
open scoped ENNReal

/-- Thick points do not change under a perturbation that is continuous at radius `0`. -/
theorem thickPts_congr_of_bounded_diff {H H' : ℝ → ℂ → ℝ} {c : ℝ → ℂ → ℝ}
    (hc : ∀ z, ContinuousAt (fun ε => c ε z) 0) (hHH : ∀ ε z, H ε z = H' ε z + c ε z) (α : ℝ) :
    LQGMetricKPZ.thickPts H α = LQGMetricKPZ.thickPts H' α := by
  have key : ∀ z, Tendsto (fun ε : ℝ => c ε z / Real.log ε⁻¹) (𝓝[>] 0) (𝓝 0) := by
    intro z
    have h1 : Tendsto (fun ε : ℝ => c ε z) (𝓝[>] 0) (𝓝 (c 0 z)) :=
      (hc z).tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun ε : ℝ => Real.log ε⁻¹) (𝓝[>] 0) atTop := by
      have := tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
      exact this.congr fun ε => by simp [Real.log_inv]
    exact h1.div_atTop h2
  ext z
  simp only [LQGMetricKPZ.thickPts, Set.mem_ofPred_eq]
  have e : ∀ ε : ℝ, H ε z / Real.log ε⁻¹ = H' ε z / Real.log ε⁻¹ + c ε z / Real.log ε⁻¹ := by
    intro ε; rw [hHH ε z, add_div]
  have e' : ∀ ε : ℝ, H' ε z / Real.log ε⁻¹ = H ε z / Real.log ε⁻¹ - c ε z / Real.log ε⁻¹ := by
    intro ε; rw [e ε]; ring
  constructor
  · intro h
    have := h.sub (key z)
    rw [sub_zero] at this
    exact this.congr fun ε => (e' ε).symm
  · intro h
    have := h.add (key z)
    rw [add_zero] at this
    exact this.congr fun ε => (e ε).symm

/-- **Normalization reduction (version and thick points).** For a strong LQG metric `D`, `h` a
whole-plane GFF plus a continuous function and `H` a circle-average version of `h`, there is a
normalized whole-plane GFF `g` with a circle-average version `Hg` such that almost surely the
quantum dimension of every set is the same for `h` and `g`, and for every sample point the
`α`-thick points of `H` and of `Hg` coincide. -/
theorem exists_normalized_version {γ : ℝ} {D : DistC → ContMetric} (hD : IsStrongLQGMetric γ D)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistC}
    (hh : IsGFFPlusCont h P) {H : ℝ → ℂ → Ω → ℝ} (hH : DFGPS.IsCircleAvgVersion h P H) :
    ∃ (g : Ω → DistC) (Hg : ℝ → ℂ → Ω → ℝ), IsNormalizedWPGFF g P ∧
      DFGPS.IsCircleAvgVersion g P Hg ∧
      (∀ᵐ ω ∂P, ∀ X : Set ℂ, LQGMetricKPZ.dimQ (D (h ω)) X = LQGMetricKPZ.dimQ (D (g ω)) X) ∧
      ∀ ω (α : ℝ), LQGMetricKPZ.thickPts (fun ε z => H ε z ω) α =
        LQGMetricKPZ.thickPts (fun ε z => Hg ε z ω) α := by
  obtain ⟨g, F, hg, hdec⟩ := exists_normalized_decomp hh
  have hgp : IsGFFPlusCont g P := isGFFPlusCont_of_isWholePlaneGFF' hg.1
  refine ⟨g, fun r z ω => H r z ω - Real.circleAverage (F ω) z r, hg, ⟨fun ω => ?_, ?_⟩, ?_, ?_⟩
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
  · filter_upwards [hD.length P g hgp, hD.weyl P g hgp] with ω hl hw X
    unfold LQGMetricKPZ.dimQ
    refine dimH_image_weyl_eq hl (ξ := xiGamma γ) (f := F ω) ?_ X
    intro z w
    have := hw (F ω) z w
    rw [← hdec ω] at this
    exact this.symm
  · intro ω α
    refine thickPts_congr_of_bounded_diff (c := fun ε z => Real.circleAverage (F ω) z ε) ?_ ?_ α
    · intro z
      exact ((continuous_circleAverage_radius_centre (F ω)).comp
        (Continuous.prodMk continuous_id continuous_const)).continuousAt
    · intro ε z; ring

end LQGMetricKPZ.Internal
