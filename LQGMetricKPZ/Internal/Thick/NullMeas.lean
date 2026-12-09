import LQGMetricKPZ.Internal.Thick.PerfKeys
import LQGMetricKPZ.Internal.Thick.BMEvents

/-!
# Packet T3a: the perfect-point events are null measurable

For a version `H` of the circle averages, `H ε z` is only almost surely equal to a measurable map, so
the events `E^n(z)` are measurable for the completed measure, not necessarily for `P` itself.
`nullMeasurableSet_perfEn` records this.  (They are the pre-images of the measurable `ratSet`s under
the a.e.-measurable rational-radius increment processes.)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set
open LQGMetric

namespace LQGMetricKPZ.Internal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC} {H : ℝ → ℂ → Ω → ℝ}

lemma aemeasurable_circleAvg_increment (hh : IsWholePlaneGFF h P)
    (hH : DFGPS.IsCircleAvgVersion h P H) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (c : ℂ) :
    AEMeasurable (fun ω => H r c ω - H s c ω) P := by
  have := hH.isGaussianProcess (T := Unit) hh (fun _ => ((⟨r, hr⟩, c), (⟨s, hs⟩, c)))
  exact (this.hasGaussianLaw_eval ()).aemeasurable

lemma nullMeasurableSet_annEv (hh : IsWholePlaneGFF h P) (hH : DFGPS.IsCircleAvgVersion h P H)
    {c : ℂ} {b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ} (hb : 0 < b) (hJ : RatClosed J)
    (hf : ContinuousOn f (Ioi 0)) (hg : ContinuousOn g (Ioi 0)) :
    NullMeasurableSet (annEv H c b J f g) P := by
  rw [annEv_eq_rat hH hJ hf hg]
  have hm : AEMeasurable (fun ω => fun q : ℚ => H (blkRad J b q) c ω - H b c ω) P :=
    aemeasurable_pi_iff.2 fun q =>
      aemeasurable_circleAvg_increment hh hH (blkRad_pos hb hJ.1 q) hb c
  exact hm.nullMeasurable (measurableSet_ratSet J f g)

lemma nullMeasurableSet_perfE (hh : IsWholePlaneGFF h P) (hH : DFGPS.IsCircleAvgVersion h P H)
    (α : ℝ) (z : ℂ) {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    NullMeasurableSet (perfE H α z j) P := by
  rw [← annEv_some α n z j]
  exact nullMeasurableSet_annEv hh hH (kB_pos n (some j)) (kJ_ratClosed ⟨hj, hjn⟩)
    (kF_cont α (some j)) (kG_cont n (some j))

lemma nullMeasurableSet_perfF (hh : IsWholePlaneGFF h P) (hH : DFGPS.IsCircleAvgVersion h P H)
    (α : ℝ) (z : ℂ) (n : ℕ) : NullMeasurableSet (perfF H z (n + 1)) P := by
  rw [← annEv_none α n z]
  exact nullMeasurableSet_annEv hh hH (kB_pos n none) (kJ_ratClosed trivial)
    (kF_cont α none) (kG_cont n none)

/-- the events `E^n(z)` are null measurable -/
theorem nullMeasurableSet_perfEn (hh : IsWholePlaneGFF h P) (hH : DFGPS.IsCircleAvgVersion h P H)
    (α : ℝ) (n : ℕ) (z : ℂ) : NullMeasurableSet (perfEn H α n z) P := by
  unfold perfEn
  refine (nullMeasurableSet_perfF hh hH α z n).inter ?_
  refine Finset.nullMeasurableSet_biInter _ fun j hj => ?_
  have := Finset.mem_Icc.1 hj
  exact nullMeasurableSet_perfE hh hH α z this.1 this.2

end LQGMetricKPZ.Internal
