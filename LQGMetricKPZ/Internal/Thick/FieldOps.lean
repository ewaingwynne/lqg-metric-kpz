import LQGMetricKPZ.Internal.Thick.ZeroOne
import LQGMetric.Field.GFFInvariance
import LQGMetric.Field.CircleAvgAffine

/-!
# Packet T3b: translation and negation of a whole-plane GFF with its circle-average version

* `isWholePlaneGFF_translate`, `isCircleAvgVersion_translate`: `h(· + c)` is a whole-plane GFF with the
  version `(ε, z, ω) ↦ H ε (z + c) ω`.
* `isWholePlaneGFF_neg`, `isCircleAvgVersion_neg`: `-h` is a whole-plane GFF with the version `-H`.
* `thickPts_neg`: `T^{-α}(-H) = T^α(H)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open LQGMetric

namespace LQGMetricKPZ.Internal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC} {H : ℝ → ℂ → Ω → ℝ}

lemma affineComp_affineComp_one (c w : ℂ) {ε : ℝ} (hε : 0 < ε) (g : DistC) :
    affineComp ε w (affineComp 1 c g) = affineComp ε (w + c) g := by
  ext φ
  rw [GFFInv.affineComp_apply, GFFInv.affineComp_apply, GFFInv.affineComp_apply]
  have : testAffinePull 1 c (testAffinePull ε w φ) = testAffinePull ε (w + c) φ := by
    ext x
    rw [testAffinePull_apply 1 c one_ne_zero, testAffinePull_apply ε w hε.ne',
      testAffinePull_apply ε (w + c) hε.ne']
    congr 1
    simp; ring_nf
  rw [this]; simp

theorem isWholePlaneGFF_translate (hh : IsWholePlaneGFF h P) (c : ℂ) :
    IsWholePlaneGFF (fun ω => affineComp 1 c (h ω)) P :=
  hh.affineComp one_pos c

theorem isCircleAvgVersion_translate (hh : IsWholePlaneGFF h P)
    (hH : DFGPS.IsCircleAvgVersion h P H) (c : ℂ) :
    DFGPS.IsCircleAvgVersion (fun ω => affineComp 1 c (h ω)) P (fun ε z ω => H ε (z + c) ω) := by
  refine ⟨fun ω => ?_, fun r hr z => ?_⟩
  · have hc : Continuous fun p : ℝ × ℂ => (p.1, p.2 + c) :=
      continuous_fst.prodMk (continuous_snd.add continuous_const)
    exact (hH.cont ω).comp hc.continuousOn (fun p hp => ⟨hp.1, mem_univ _⟩)
  · filter_upwards [hH.ae_eq r hr (z + c),
      CircleAvg.ae_circleAvg_affineComp (isWholePlaneGFF_translate hh c) hr z,
      CircleAvg.ae_circleAvg_affineComp hh hr (z + c)] with ω h1 h2 h3
    rw [h1, ← h3, ← h2, affineComp_affineComp_one c z hr]

theorem isWholePlaneGFF_neg (hh : IsWholePlaneGFF h P) : IsWholePlaneGFF (fun ω => -h ω) P where
  measurable := by
    refine GFFInv.measurable_distC_iff.2 fun φ => ?_
    have := ((GFFInv.measurable_distC_iff.1 hh.measurable) φ).neg
    exact this
  gaussian := by
    have := hh.gaussian.smul (fun _ => (-1 : ℝ))
    have e : (fun (φ : TestC0) ω => (-h ω) φ.1) =
        fun t ω => (-1 : ℝ) • (fun (φ : TestC0) ω => h ω φ.1) t ω := by
      funext φ ω; simp
    rw [e]; exact this
  centered := fun φ => by
    have := hh.centered φ
    simp [integral_neg, this]
  covariance_eq := fun φ ψ => by
    have e1 : (fun ω => (-h ω) φ.1) = fun ω => (-1 : ℝ) * h ω φ.1 := by funext ω; simp
    have e2 : (fun ω => (-h ω) ψ.1) = fun ω => (-1 : ℝ) * h ω ψ.1 := by funext ω; simp
    rw [e1, e2, covariance_const_mul_left, covariance_const_mul_right, hh.covariance_eq φ ψ]
    ring

theorem isCircleAvgVersion_neg (hh : IsWholePlaneGFF h P) (hH : DFGPS.IsCircleAvgVersion h P H) :
    DFGPS.IsCircleAvgVersion (fun ω => -h ω) P (fun ε z ω => -H ε z ω) := by
  refine ⟨fun ω => (hH.cont ω).neg, fun r hr z => ?_⟩
  filter_upwards [hH.ae_eq r hr z, CircleAvg.ae_tendsto_mollAvg hh z hr] with ω h1 ⟨a, ha⟩
  have ha' : Tendsto (fun n => CircleAvg.mollAvg (-h ω) n z r) atTop (𝓝 (-a)) := by
    refine ha.neg.congr fun n => ?_
    simp [CircleAvg.mollAvg_eq]
  rw [CircleAvg.circleAvg_eq_of_tendsto ha', ← CircleAvg.circleAvg_eq_of_tendsto ha, ← h1]

lemma thickPts_neg (H : ℝ → ℂ → ℝ) (α : ℝ) :
    LQGMetricKPZ.thickPts (fun ε z => -H ε z) (-α) = LQGMetricKPZ.thickPts H α := by
  ext z
  simp only [LQGMetricKPZ.thickPts, Set.mem_ofPred_eq]
  constructor
  · intro h
    have := h.neg
    simpa [neg_div] using this
  · intro h
    have := h.neg
    simpa [neg_div] using this

end LQGMetricKPZ.Internal
