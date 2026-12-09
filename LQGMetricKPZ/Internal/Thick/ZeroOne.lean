import LQGMetricKPZ.Internal.Thick.CanonLaw
import LQGMetricKPZ.Internal.Thick.CanonShift
import LQGMetricKPZ.Internal.Thick.LowerPosEv
import LQGMetricKPZ.Internal.Thick.OnePoint
import LQGMetricKPZ.Internal.Thick.PairBound

/-!
# Packet T3b: the almost-sure lower bound for a compact set in the unit square

`thick_lower_ae_unit`: for the whole-plane GFF, a version `H`, a compact `K ⊆ [0,1)²` with
`μH[d] K ≠ 0`, `α ∈ [0, 2]` and `b < d - α²/2`, almost surely `b ≤ dim_H (K ∩ T^α)`.

Proof: positive probability on the canonical path space (`exists_event_dimH_thick_of_events` with the
transported events), saturation under the countable group of rational Cameron–Martin shifts, and the
Cameron–Martin zero–one law of the base (`ZeroOneCM`).  No measurability of the dimension event is
needed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
open LQGMetric

namespace LQGMetricKPZ

open Internal

theorem thick_lower_ae_unit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}
    {H : ℝ → ℂ → Ω → ℝ} (hh : IsWholePlaneGFF h P) (hH : DFGPS.IsCircleAvgVersion h P H)
    {K : Set ℂ} (hK : IsCompact K) (hKsq : K ⊆ perfUnitHalfOpen) {d : ℝ} (hd : 0 < d)
    (hμH : μH[d] K ≠ 0) {α : ℝ} (hα0 : 0 ≤ α) (hα2 : α ≤ 2) {b : ℝ}
    (hb : b < d - α ^ 2 / 2) :
    ∀ᵐ ω ∂P, ENNReal.ofReal b ≤ dimH (K ∩ thickPts (fun ε z => H ε z ω) α) := by
  haveI : IsProbabilityMeasure P := hh.gaussian.isProbabilityMeasure
  by_cases hb0 : b ≤ 0
  · refine Eventually.of_forall fun ω => ?_
    rw [ENNReal.ofReal_of_nonpos hb0]; exact zero_le
  push_neg at hb0
  set η : ℝ := (d - α ^ 2 / 2 - b) / 2 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  have hcb : α ^ 2 / 2 + η + b < d := by rw [hη]; linarith
  obtain ⟨C, hC, N, hN⟩ := perfEn_pair_kernel_le hh hH ⟨hα0, hα2⟩ hη0
  have hΨ : Measurable (fun ω t => cX h t ω) := measurable_cPath hh
  haveI : IsProbabilityMeasure (canonLaw P h) :=
    (Measure.isProbabilityMeasure_map_iff hΨ.aemeasurable).2 inferInstance
  obtain ⟨G', hG'm, hG'pos, hG'⟩ := exists_event_dimH_thick_of_events (P := canonLaw P h)
    (H := canonH) continuousOn_canonH hK hKsq hd hμH hb0 hη0 hcb hC (N := N)
    (fun n z => nullMeasurableSet_perfEn_canon hh hH α n z)
    (fun n hn z => by rw [canonLaw_perfEn hh hH]; exact (hN n hn).1 z)
    (fun n hn z hz w hw x hx y hy => by
      rw [canonLaw_perfEn_inter hh hH, canonLaw_perfEn hh hH, canonLaw_perfEn hh hH]
      exact (hN n hn).2 z hz w hw x hx y hy)
  -- saturation
  set Gs : Set (CIdx → ℝ) := ⋃ σ : CIdx →₀ ℚ, (fun y => y - shp σ) ⁻¹' G' with hGs
  have hGsm : MeasurableSet Gs :=
    MeasurableSet.iUnion fun σ => (measurable_pi_iff.2 fun j =>
      (measurable_pi_apply j).sub_const _) hG'm
  have hshp : ∀ (σ : CIdx →₀ ℚ) (i : CIdx) (q : ℚ), shp σ =
      shp (σ - Finsupp.single i q) + shp (Finsupp.single i q) := fun σ i q => by
    rw [← shp_add, sub_add_cancel]
  have hinv : ∀ (i : CIdx) (q : ℚ), (fun y : CIdx → ℝ => y + (q : ℝ) • fun j =>
      QuantumZipper.CameronMartin.covK (cX h) P j i) ⁻¹' Gs =ᵐ[canonLaw P h] Gs := by
    intro i q
    have hset : (fun y : CIdx → ℝ => y + (q : ℝ) • fun j =>
        QuantumZipper.CameronMartin.covK (cX h) P j i) ⁻¹' Gs = Gs := by
      ext y
      simp only [hGs, mem_iUnion, mem_preimage]
      rw [← shp_single hh i q]
      constructor
      · rintro ⟨σ, hσ⟩
        refine ⟨σ - Finsupp.single i q, ?_⟩
        have e : y + shp (Finsupp.single i q) - shp σ = y - shp (σ - Finsupp.single i q) := by
          rw [hshp σ i q]; abel
        rwa [e] at hσ
      · rintro ⟨σ, hσ⟩
        refine ⟨σ + Finsupp.single i q, ?_⟩
        have e : y + shp (Finsupp.single i q) - shp (σ + Finsupp.single i q) = y - shp σ := by
          rw [shp_add]; abel
        rwa [e]
    rw [hset]
  have h01 := QuantumZipper.ZeroOneCM.measure_preimage_eq_zero_or_one_of_ratShift
    (isGaussianProcess_cX hh) (measurable_cX hh) (integral_cX hh) hGsm hinv
  have hpos : 0 < P ((fun ω t => cX h t ω) ⁻¹' Gs) := by
    have h1 : 0 < P ((fun ω t => cX h t ω) ⁻¹' G') := by
      have := Measure.map_apply hΨ hG'm (μ := P)
      unfold canonLaw at hG'pos
      rwa [this] at hG'pos
    refine lt_of_lt_of_le h1 (measure_mono (preimage_mono fun y hy => ?_))
    have h0 : shp 0 = 0 := by funext j; simp [shp, gsum]
    exact mem_iUnion.2 ⟨0, by rw [mem_preimage, h0, sub_zero]; exact hy⟩
  have h1 : P ((fun ω t => cX h t ω) ⁻¹' Gs) = 1 := by
    rcases h01 with h0 | h1
    · exact absurd h0 hpos.ne'
    · exact h1
  have hae : ∀ᵐ ω ∂P, ω ∈ (fun ω t => cX h t ω) ⁻¹' Gs :=
    mem_ae_iff.2 ((prob_compl_eq_zero_iff (hΨ hGsm)).2 h1)
  filter_upwards [hae, ae_canon hH] with ω hω1 hω2
  obtain ⟨σ, hσ⟩ := mem_iUnion.1 hω1
  have hx := hω2.1
  have h2 := hG' _ hσ
  have h3 := thickPts_canonH_sub_shp hx σ α
  have h4 : thickPts (fun ε z => H ε z ω) α =
      thickPts (fun ε z => canonH ε z (fun t => cX h t ω)) α := by
    refine thickPts_congr_of_tendsto (c := fun _ _ => H 1 0 ω) ?_ (fun z => ⟨_, tendsto_const_nhds⟩) α
    intro ε hε z
    rw [hω2.2 ε hε z]; ring
  rw [h4, ← h3]
  exact h2

end LQGMetricKPZ
