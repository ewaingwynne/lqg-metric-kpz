import LQGMetricKPZ.Frozen.Anchors.prop_2_5
import LQGMetricKPZ.Internal.Sec2.Upper

/-!
# Theorem 1.5, conditional assembly

`thm_1_5_det_of_lower` proves the conclusion of the frozen anchor `LQGMetricKPZ.thm_1_5_det` from the
upper bound `Internal.thm_1_5_upper`, Proposition 2.5 and the (1.11) lower bound `h11`
(GHM Thm 4.1) for the pair `(X, α)`, taken as an explicit hypothesis.  `thm_1_5_indep_of_lower` is the
random-set version (R2): the hypothesis is required for every `ω'`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal.Final

open LQGMetric MeasureTheory Filter Topology Set
open scoped ENNReal

/-- **Theorem 1.5**, deterministic Borel `X`, conditional on the (1.11) lower bound `h11`. -/
theorem thm_1_5_det_of_lower {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsGFFPlusCont h P)
    {H : ℝ → ℂ → Ω → ℝ} (hH : DFGPS.IsCircleAvgVersion h P H) {X : Set ℂ}
    (hX : MeasurableSet X) {α : ℝ} (hα : α ∈ Icc (-2 : ℝ) 2)
    (h11 : ∀ᵐ ω ∂P, ENNReal.ofReal ((dimH X).toReal - α ^ 2 / 2) ≤
      dimH (X ∩ thickPts (fun ε z => H ε z ω) α)) :
    ∀ᵐ ω ∂P, dimQ (D (h ω)) (X ∩ thickPts (fun ε z => H ε z ω) α) ≠ ⊤ ∧
      (dimQ (D (h ω)) (X ∩ thickPts (fun ε z => H ε z ω) α)).toReal =
        (xiGamma γ * (Q γ - α))⁻¹ * max ((dimH X).toReal - α ^ 2 / 2) 0 := by
  have hQ := WC.Q_gt_two hγ0 hγ2
  have hk : 0 < xiGamma γ * (Q γ - α) :=
    mul_pos (Base.xiGamma_pos hγ0) (by linarith [hα.2])
  have hup := Internal.thm_1_5_upper hγ0 hγ2 hD P hh hH hX hα
  have hlo := LQGMetricKPZ.prop_2_5 hγ0 hγ2 hD P hh hH hα
  filter_upwards [hup, hlo, h11] with ω hu hl h1
  have hl' := hl X hX
  set m := max ((dimH X).toReal - α ^ 2 / 2) 0 with hm
  have hm0 : 0 ≤ m := le_max_right _ _
  have hm' : ENNReal.ofReal m ≤ ENNReal.ofReal ((dimH X).toReal - α ^ 2 / 2) := by
    rcases le_total ((dimH X).toReal - α ^ 2 / 2) 0 with h0 | h0
    · rw [hm, max_eq_right h0]; simp
    · rw [hm, max_eq_left h0]
  have hge : ENNReal.ofReal ((xiGamma γ * (Q γ - α))⁻¹ * m) ≤
      dimQ (D (h ω)) (X ∩ thickPts (fun ε z => H ε z ω) α) := by
    refine le_trans ?_ hl'
    rw [inv_mul_eq_div, ENNReal.ofReal_div_of_pos hk]
    exact ENNReal.div_le_div_right (hm'.trans h1) _
  have hle := hu
  have hne : dimQ (D (h ω)) (X ∩ thickPts (fun ε z => H ε z ω) α) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have heq : dimQ (D (h ω)) (X ∩ thickPts (fun ε z => H ε z ω) α) =
      ENNReal.ofReal ((xiGamma γ * (Q γ - α))⁻¹ * m) := le_antisymm hle hge
  refine ⟨hne, ?_⟩
  rw [heq, ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.2 hk.le) hm0)]

/-- **Theorem 1.5**, random Borel `X` independent of `h` (R2), conditional on the (1.11) lower bound
for every `ω'`. -/
theorem thm_1_5_indep_of_lower {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsGFFPlusCont h P)
    {H : ℝ → ℂ → Ω → ℝ} (hH : DFGPS.IsCircleAvgVersion h P H)
    {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    {X : Ω' → Set ℂ} (hX : ∀ ω', MeasurableSet (X ω')) {α : ℝ} (hα : α ∈ Icc (-2 : ℝ) 2)
    (h11 : ∀ ω', ∀ᵐ ω ∂P, ENNReal.ofReal ((dimH (X ω')).toReal - α ^ 2 / 2) ≤
      dimH (X ω' ∩ thickPts (fun ε z => H ε z ω) α)) :
    ∀ᵐ ω' ∂P', ∀ᵐ ω ∂P, dimQ (D (h ω)) (X ω' ∩ thickPts (fun ε z => H ε z ω) α) ≠ ⊤ ∧
      (dimQ (D (h ω)) (X ω' ∩ thickPts (fun ε z => H ε z ω) α)).toReal =
        (xiGamma γ * (Q γ - α))⁻¹ * max ((dimH (X ω')).toReal - α ^ 2 / 2) 0 :=
  Eventually.of_forall fun ω' =>
    thm_1_5_det_of_lower hγ0 hγ2 hD P hh hH (hX ω') hα (h11 ω')

end LQGMetricKPZ.Internal.Final
