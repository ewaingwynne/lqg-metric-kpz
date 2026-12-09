import LQGMetricKPZ.Internal.Thick.CanonEvents

/-!
# Packet T3b: the canonical version has the same perfect-point events

On the path space `CIdx → ℝ` with the law `canonLaw P h` of the rational increment process, the
canonical version `canonH` has a.e.-measurable coordinates, and the events `E^n(z)` for `canonH` are
null measurable with the same probabilities (also for intersections of two) as those of the original
version `H`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open LQGMetric

namespace LQGMetricKPZ.Internal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC} {H : ℝ → ℂ → Ω → ℝ}

lemma aemeasurable_canonH (hh : IsWholePlaneGFF h P) (hH : DFGPS.IsCircleAvgVersion h P H)
    {ε : ℝ} (hε : 0 < ε) (z : ℂ) : AEMeasurable (fun x => canonH ε z x) (canonLaw P h) := by
  set b : CUPos := ⟨(ε, z), ⟨hε, mem_univ _⟩⟩ with hb
  have hex : ∀ k : ℕ, ∃ t : CIdx, dist b t.1 < 1 / ((k : ℝ) + 1) := fun k => by
    obtain ⟨a, ha, hd⟩ := dense_cRat.exists_dist_lt b (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))
    exact ⟨⟨a, ha⟩, hd⟩
  choose t ht using hex
  refine aemeasurable_of_tendsto_metrizable_ae' (f := fun k x => x (t k)) (fun k =>
    (measurable_pi_apply (t k)).aemeasurable) ?_
  filter_upwards [ae_cpath_law hh hH] with x hx
  have hc := hx.continuous_cext.continuousAt (x := b)
  have hlim : Tendsto (fun k => (t k).1) atTop (𝓝 b) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [dist_comm]; exact (ht k).le
  have := hc.tendsto.comp hlim
  rw [canonH_of_cpath hx hε]
  refine this.congr fun k => ?_
  exact hx.cext_apply (t k)

lemma continuousOn_canonH' :
    ∀ x : CIdx → ℝ, ContinuousOn (fun p : ℝ × ℂ => canonH p.1 p.2 x)
      ((Ioi (0 : ℝ)) ×ˢ (univ : Set ℂ)) := continuousOn_canonH

lemma nullMeasurableSet_perfEn_canon (hh : IsWholePlaneGFF h P)
    (hH : DFGPS.IsCircleAvgVersion h P H) (α : ℝ) (n : ℕ) (z : ℂ) :
    NullMeasurableSet (perfEn canonH α n z) (canonLaw P h) :=
  nullMeasurableSet_perfEn_of_aemeas continuousOn_canonH
    (fun _ hε w => aemeasurable_canonH hh hH hε w) α n z

lemma preimage_perfEn_canon_ae (hH : DFGPS.IsCircleAvgVersion h P H) (α : ℝ) (n : ℕ) (z : ℂ) :
    (fun ω t => cX h t ω) ⁻¹' (perfEn canonH α n z) =ᵐ[P] perfEn H α n z := by
  filter_upwards [ae_canon hH] with ω hω
  show (perfEn canonH α n z (fun t => cX h t ω)) = perfEn H α n z ω
  refine propext ((perfEn_mem_congr (c := H 1 0 ω) (fun ε hε => ?_) α n).symm)
  rw [hω.2 ε hε z]; ring

/-- the one-event probability transport -/
lemma canonLaw_perfEn (hh : IsWholePlaneGFF h P) (hH : DFGPS.IsCircleAvgVersion h P H) (α : ℝ)
    (n : ℕ) (z : ℂ) : canonLaw P h (perfEn canonH α n z) = P (perfEn H α n z) :=
  measure_preimage_eq_of_ae (measurable_cPath hh) (nullMeasurableSet_perfEn_canon hh hH α n z)
    (preimage_perfEn_canon_ae hH α n z)

/-- the two-event probability transport -/
lemma canonLaw_perfEn_inter (hh : IsWholePlaneGFF h P) (hH : DFGPS.IsCircleAvgVersion h P H)
    (α : ℝ) (n : ℕ) (z w : ℂ) :
    canonLaw P h (perfEn canonH α n z ∩ perfEn canonH α n w) =
      P (perfEn H α n z ∩ perfEn H α n w) :=
  measure_preimage_eq_of_ae (measurable_cPath hh)
    ((nullMeasurableSet_perfEn_canon hh hH α n z).inter (nullMeasurableSet_perfEn_canon hh hH α n w))
    (by
      rw [preimage_inter]
      exact (preimage_perfEn_canon_ae hH α n z).inter (preimage_perfEn_canon_ae hH α n w))

end LQGMetricKPZ.Internal
