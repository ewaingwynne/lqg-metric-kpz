import LQGMetricKPZ.Internal.Final.Thm14

/-!
# Corollaries 1.6 and 1.7, conditional assembly

Both follow from `thm_1_4_core_of_lower`: almost surely `dim^γ X` and `dim^γ (X ∩ T^{α*})` are finite
with the same real value `α*/ξ`.  For `X = ℂ` one has `dim_H ℂ = 2`, `α* = γ` and `γ/ξ = d_γ`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal.Final

open LQGMetric MeasureTheory Filter Topology Set
open scoped ENNReal

/-- **Corollary 1.6**, deterministic Borel `X`, conditional on the (1.11) lower bound `h11` at
`α* = Q − √(Q² − 2 dim_H X)`. -/
theorem cor_1_6_det_of_lower {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsGFFPlusCont h P)
    {H : ℝ → ℂ → Ω → ℝ} (hH : DFGPS.IsCircleAvgVersion h P H) {X : Set ℂ}
    (hX : MeasurableSet X)
    (h11 : ∀ᵐ ω ∂P, ENNReal.ofReal ((dimH X).toReal -
          (Q γ - Real.sqrt (Q γ ^ 2 - 2 * (dimH X).toReal)) ^ 2 / 2) ≤
        dimH (X ∩ thickPts (fun ε z => H ε z ω)
          (Q γ - Real.sqrt (Q γ ^ 2 - 2 * (dimH X).toReal)))) :
    ∀ᵐ ω ∂P, dimQ (D (h ω)) X = dimQ (D (h ω)) (X ∩ thickPts (fun ε z => H ε z ω)
      (Q γ - Real.sqrt (Q γ ^ 2 - 2 * (dimH X).toReal))) := by
  filter_upwards [thm_1_4_core_of_lower hγ0 hγ2 hD P hh hH hX rfl h11] with ω hω
  obtain ⟨h1, h2, h3, h4⟩ := hω
  exact (ENNReal.toReal_eq_toReal_iff' h1 h3).1 (h2.trans h4.symm)

/-- **Corollary 1.6**, random Borel `X` independent of `h` (R2). -/
theorem cor_1_6_indep_of_lower {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsGFFPlusCont h P)
    {H : ℝ → ℂ → Ω → ℝ} (hH : DFGPS.IsCircleAvgVersion h P H)
    {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    {X : Ω' → Set ℂ} (hX : ∀ ω', MeasurableSet (X ω'))
    (h11 : ∀ ω', ∀ᵐ ω ∂P, ENNReal.ofReal ((dimH (X ω')).toReal -
          (Q γ - Real.sqrt (Q γ ^ 2 - 2 * (dimH (X ω')).toReal)) ^ 2 / 2) ≤
        dimH (X ω' ∩ thickPts (fun ε z => H ε z ω)
          (Q γ - Real.sqrt (Q γ ^ 2 - 2 * (dimH (X ω')).toReal)))) :
    ∀ᵐ ω' ∂P', ∀ᵐ ω ∂P, dimQ (D (h ω)) (X ω') = dimQ (D (h ω)) (X ω' ∩ thickPts
      (fun ε z => H ε z ω) (Q γ - Real.sqrt (Q γ ^ 2 - 2 * (dimH (X ω')).toReal))) :=
  Eventually.of_forall fun ω' =>
    cor_1_6_det_of_lower hγ0 hγ2 hD P hh hH (hX ω') (h11 ω')

/-- **Corollary 1.7**, conditional on the (1.11) lower bound `h11` for `X = ℂ`, `α = γ`. -/
theorem cor_1_7_of_lower {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsGFFPlusCont h P)
    {H : ℝ → ℂ → Ω → ℝ} (hH : DFGPS.IsCircleAvgVersion h P H)
    (h11 : ∀ᵐ ω ∂P, ENNReal.ofReal ((dimH (univ : Set ℂ)).toReal - γ ^ 2 / 2) ≤
      dimH ((univ : Set ℂ) ∩ thickPts (fun ε z => H ε z ω) γ)) :
    ∀ᵐ ω ∂P, dimQ (D (h ω)) univ = ENNReal.ofReal (dGamma γ) ∧
      dimQ (D (h ω)) (thickPts (fun ε z => H ε z ω) γ) = ENNReal.ofReal (dGamma γ) := by
  have hdim : (dimH (univ : Set ℂ)).toReal = 2 := by
    rw [Real.dimH_univ_eq_finrank, Complex.finrank_real_complex]; norm_num
  have hα : γ = alphaStar γ (dimH (univ : Set ℂ)).toReal := by
    rw [hdim, alphaStar_two hγ0 hγ2]
  filter_upwards [thm_1_4_core_of_lower hγ0 hγ2 hD P hh hH MeasurableSet.univ hα h11] with ω hω
  obtain ⟨h1, h2, h3, h4⟩ := hω
  rw [gamma_div_xi hγ0] at h2 h4
  rw [Set.univ_inter] at h3 h4
  exact ⟨by rw [← h2, ENNReal.ofReal_toReal h1], by rw [← h4, ENNReal.ofReal_toReal h3]⟩

end LQGMetricKPZ.Internal.Final
