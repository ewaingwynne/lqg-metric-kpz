import LQGMetricKPZ.Internal.KPZ.Thm14Lower

/-!
# `dim^γ ℂ ≤ d_γ` (upper half of Corollary 1.7)

The lower-bound half of Theorem 1.4 with the extended range of `ℓ` (S2 repair P2) applied to
`X = ℂ` (`dim_H ℂ = 2`, and `kpzF γ ℓ > 2` for `ℓ ∈ (d_γ, 4d_γ/γ²)`) gives `dim^γ ℂ ≤ d_γ` almost
surely; monotonicity of `dim^γ` then gives it for all sets simultaneously.  This is the input of the
`d_γ` branch of Theorem 1.8.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal

open LQGMetric MeasureTheory
open scoped ENNReal

/-- `dim^γ ℂ ≤ d_γ` almost surely. -/
theorem dimQ_univ_le_dGamma {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsGFFPlusCont h P) :
    ∀ᵐ ω ∂P, dimQ (D (h ω)) Set.univ ≤ ENNReal.ofReal (dGamma γ) := by
  filter_upwards [thm_1_4_lower hγ0 hγ2 hD P hh Set.univ] with ω hω using hω.1

/-- Almost surely, `dim^γ X ≤ d_γ` for every `X ⊆ ℂ` simultaneously. -/
theorem ae_forall_dimQ_le_dGamma {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2)
    {D : DistC → ContMetric} (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsGFFPlusCont h P) :
    ∀ᵐ ω ∂P, ∀ X : Set ℂ, dimQ (D (h ω)) X ≤ ENNReal.ofReal (dGamma γ) := by
  filter_upwards [dimQ_univ_le_dGamma hγ0 hγ2 hD P hh] with ω hω X
  exact (dimH_mono (Set.image_mono (Set.subset_univ X))).trans hω

end LQGMetricKPZ.Internal
