import LQGMetricKPZ.Internal.Reduction.WeylDim
import LQGMetricKPZ.Frozen.Defs.DimQ
import LQGMetric.Statement.LQGMetric
import LQGMetric.Field.GFFInvariance
import LQGMetric.Field.CircleAvgRate
import LQGMetric.Field.MeasurableAvg

/-!
# Normalization reduction for the quantum dimension

A whole-plane GFF plus a continuous function `h` is, pathwise, a *normalized* whole-plane GFF `g`
(circle average over the unit circle equal to `0`) plus a continuous function `F`:
`h ω = addFun (g ω) (F ω)`, where `g = (h - f) - (h - f)_1(0)` and `F = f + (h - f)_1(0)`.
By Axioms I and III the metric `D_h` is the Weyl scaling `e^{ξ F}·D_g`, hence `dim^γ_H` is
unchanged.

* `LQGMetricKPZ.Internal.exists_normalized_decomp`: the decomposition.
* `LQGMetricKPZ.Internal.exists_normalized_ae_dimQ_eq`: the quantum dimension of every set is the
  same for `h` and for the normalized field, almost surely and simultaneously for all `X ⊆ ℂ`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal

open LQGMetric MeasureTheory

/-- a whole-plane GFF is a whole-plane GFF plus the zero continuous function -/
theorem isGFFPlusCont_of_isWholePlaneGFF' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DistC} (hh : IsWholePlaneGFF h P) : IsGFFPlusCont h P := by
  refine ⟨hh.measurable, fun _ => 0, measurable_const, ?_⟩
  have h0 : ofCont 0 = 0 := by
    ext φ
    simp [ofCont]
  simpa [h0] using hh

/-- `ofCont` is additive -/
theorem ofCont_add' (f g : C(ℂ, ℝ)) : ofCont (f + g) = ofCont f + ofCont g := by
  unfold ofCont
  rw [ContinuousMap.coe_add]
  exact Distribution.ofFun_add (f.continuous.locallyIntegrable.locallyIntegrableOn _)
    (g.continuous.locallyIntegrable.locallyIntegrableOn _)

/-- **Normalization decomposition.** A whole-plane GFF plus a continuous function is, pathwise, a
normalized whole-plane GFF plus a continuous function. -/
theorem exists_normalized_decomp {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsGFFPlusCont h P) :
    ∃ (g : Ω → DistC) (F : Ω → C(ℂ, ℝ)), IsNormalizedWPGFF g P ∧
      ∀ ω, h ω = addFun (g ω) (F ω) := by
  obtain ⟨-, f, -, hw⟩ := hh
  set g0 : Ω → DistC := fun ω => h ω - ofCont (f ω) with hg0
  have hcm : Measurable fun ω => circleAvg (g0 ω) 1 0 :=
    (measurable_circleAvg_left 1 0).comp hw.measurable
  refine ⟨fun ω => addConst (g0 ω) (-circleAvg (g0 ω) 1 0),
    fun ω => f ω + ContinuousMap.const ℂ (circleAvg (g0 ω) 1 0), ⟨hw.addConst hcm.neg, ?_⟩, ?_⟩
  · filter_upwards [CircleAvg.ae_circleAvg_addConst_one_zero hw] with ω hω
    rw [hω]; ring
  · intro ω
    have h0 : ofCont (0 : C(ℂ, ℝ)) = 0 := by
      ext φ
      simp [ofCont]
    have hcancel : ofCont (ContinuousMap.const ℂ (-circleAvg (g0 ω) 1 0)) +
        ofCont (ContinuousMap.const ℂ (circleAvg (g0 ω) 1 0)) = 0 := by
      rw [← ofCont_add', ← h0]
      congr 1
      ext x
      simp
    simp only [addConst, addFun, ofCont_add', hg0]
    calc h ω = (h ω - ofCont (f ω)) + ofCont (f ω) := by abel
      _ = _ := by
        have := hcancel
        simp only [hg0] at this
        calc (h ω - ofCont (f ω)) + ofCont (f ω)
            = (h ω - ofCont (f ω)) + ofCont (f ω) +
              (ofCont (ContinuousMap.const ℂ (-circleAvg (g0 ω) 1 0)) +
                ofCont (ContinuousMap.const ℂ (circleAvg (g0 ω) 1 0))) := by
              rw [hcancel]; simp
          _ = _ := by abel

/-- **Quantum dimension is unchanged by normalization.** For a strong LQG metric `D` and `h` a
whole-plane GFF plus a continuous function, there is a normalized whole-plane GFF `g` such that,
almost surely, `dim^γ_H X` computed with `D_h` and with `D_g` agree for all `X ⊆ ℂ`. -/
theorem exists_normalized_ae_dimQ_eq {γ : ℝ} {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsGFFPlusCont h P) :
    ∃ g : Ω → DistC, IsNormalizedWPGFF g P ∧
      ∀ᵐ ω ∂P, ∀ X : Set ℂ, dimQ (D (h ω)) X = dimQ (D (g ω)) X := by
  obtain ⟨g, F, hg, hdec⟩ := exists_normalized_decomp hh
  refine ⟨g, hg, ?_⟩
  have hgp : IsGFFPlusCont g P := isGFFPlusCont_of_isWholePlaneGFF' hg.1
  filter_upwards [hD.length P g hgp, hD.weyl P g hgp] with ω hl hw X
  unfold dimQ
  refine dimH_image_weyl_eq hl (ξ := xiGamma γ) (f := F ω) ?_ X
  intro z w
  have := hw (F ω) z w
  rw [← hdec ω] at this
  exact this.symm

end LQGMetricKPZ.Internal
