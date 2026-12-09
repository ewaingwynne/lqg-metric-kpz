import LQGMetricKPZ.Internal.Thick.CanonPath
import LQGMetric.Papers.DFGPS.L2_3Tail

/-!
# Packet T3b: the rational increment process and its canonical version

For a whole-plane GFF `h`, `cX h t ω = h_{ε}(z)(ω) - h_1(0)(ω)` for `t = (ε, z)` a rational parameter is
a centred Gaussian process with measurable coordinates (mean-zero pairings).  For a circle-average
version `H` the path `ω ↦ (cX h t ω)_t` is almost surely a continuous path whose canonical version
is `H ε z ω - H 1 0 ω`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open LQGMetric

namespace LQGMetricKPZ.Internal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC} {H : ℝ → ℂ → Ω → ℝ}

/-- the rational increment process `h_ε(z) - h_1(0)` -/
def cX (h : Ω → DistC) (t : CIdx) (ω : Ω) : ℝ :=
  CircleAvg.cInc h (cpt t).1 (cpt t).2 1 0 ω

lemma measurable_cX (hh : IsWholePlaneGFF h P) (t : CIdx) : Measurable (cX h t) :=
  CircleAvg.measurable_cInc hh _ _ _ _

lemma isGaussianProcess_cX (hh : IsWholePlaneGFF h P) : IsGaussianProcess (cX h) P :=
  (CircleAvg.isGaussianProcess_incProc hh).comp_right
    (fun t : CIdx => ((⟨(cpt t).1, mem_Ioi.2 (cpt_fst_pos t)⟩, (cpt t).2), (⟨1, mem_Ioi.2 one_pos⟩, (0 : ℂ))))

lemma integral_cX (hh : IsWholePlaneGFF h P) (t : CIdx) : ∫ ω, cX h t ω ∂P = 0 :=
  CircleAvg.integral_cInc hh (cpt_fst_pos t) one_pos _ _

lemma measurable_cPath (hh : IsWholePlaneGFF h P) : Measurable (fun ω t => cX h t ω) :=
  measurable_pi_iff.2 (measurable_cX hh)

/-- the law of the rational increment path -/
def canonLaw (P : Measure Ω) (h : Ω → DistC) : Measure (CIdx → ℝ) :=
  P.map fun ω t => cX h t ω

lemma ae_canon (hH : DFGPS.IsCircleAvgVersion h P H) :
    ∀ᵐ ω ∂P, CPath (fun t => cX h t ω) ∧
      ∀ ε : ℝ, 0 < ε → ∀ z : ℂ, canonH ε z (fun t => cX h t ω) = H ε z ω - H 1 0 ω := by
  have h0 : ∀ᵐ ω ∂P, ∀ t : CIdx, H (cpt t).1 (cpt t).2 ω - H 1 0 ω = cX h t ω := by
    rw [ae_all_iff]
    intro t
    filter_upwards [hH.ae_eq _ (cpt_fst_pos t) (cpt t).2, hH.ae_eq 1 one_pos 0] with ω h1 h2
    simp [cX, CircleAvg.cInc, h1, h2]
  filter_upwards [h0] with ω hω
  have hc : ContinuousOn (fun p : ℝ × ℂ => H p.1 p.2 ω - H 1 0 ω)
      ((Ioi (0 : ℝ)) ×ˢ (univ : Set ℂ)) :=
    (hH.cont ω).sub continuousOn_const
  exact canonH_of_continuousOn hc hω

lemma ae_cpath_law (hh : IsWholePlaneGFF h P) (hH : DFGPS.IsCircleAvgVersion h P H) :
    ∀ᵐ x ∂(canonLaw P h), CPath x := by
  unfold canonLaw
  rw [ae_map_iff (measurable_cPath hh).aemeasurable measurableSet_cpath]
  filter_upwards [ae_canon hH] with ω hω using hω.1

end LQGMetricKPZ.Internal
