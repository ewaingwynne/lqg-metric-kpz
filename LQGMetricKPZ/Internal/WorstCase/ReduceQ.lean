import LQGMetricKPZ.Internal.WorstCase.Decomp
import LQGMetricKPZ.Internal.WorstCase.QuantumProb
import LQGMetricKPZ.Internal.Reduction.Normalize

/-!
# `(1.14)` below the threshold, for a normalized field and all `X ⊆ ℂ`
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal.WC

open LQGMetric MeasureTheory Set
open scoped ENNReal

theorem quantum_lt_normalized {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {g : Ω → DistC} (hg : IsNormalizedWPGFF g P) :
    ∀ᵐ ω ∂P, ∀ X : Set ℂ, dimH X < ENNReal.ofReal (thr γ) →
      dimH ((D (g ω)).pt '' X) ≤ ENNReal.ofReal (qb γ (dimH X).toReal) := by
  have hξ : 0 < xiGamma γ := Base.xiGamma_pos hγ0
  have h1 : ∀ᵐ ω ∂P, ∀ z : ℤ × ℤ, ∃ K : ℝ, 0 < K ∧ ∀ u v : ℂ,
      (D (g ω)).1 (u + zc z, v + zc z) = K * (D (gz (zc z) (g ω))).1 (u, v) :=
    ae_all_iff.2 fun z => ae_translate hD hg (zc z)
  have h2 : ∀ᵐ ω ∂P, ∀ z : ℤ × ℤ, ∀ Y : Set ℂ, Y ⊆ unitSq → dimH Y < ENNReal.ofReal (thr γ) →
      dimH ((D (gz (zc z) (g ω))).pt '' Y) ≤ ENNReal.ofReal (qb γ (dimH Y).toReal) :=
    ae_all_iff.2 fun z => unitQ hγ0 hγ2 hD P (isNormalized_gz hg (zc z))
  filter_upwards [h1, h2] with ω hω1 hω2 X hX
  rw [dimH_pt_eq_iSup (fun z => D (gz (zc z) (g ω))) hω1 X]
  refine iSup_le fun z => ?_
  have hY : dimH (Yz X z) ≤ dimH X := dimH_Yz_le X z
  have hYt : dimH (Yz X z) < ENNReal.ofReal (thr γ) := hY.trans_lt hX
  refine (hω2 z (Yz X z) inter_subset_right hYt).trans (ENNReal.ofReal_le_ofReal ?_)
  have hfin : dimH X ≠ ⊤ := ne_top_of_lt (hX.trans ENNReal.ofReal_lt_top)
  have hXt : (dimH X).toReal < thr γ := by
    have := (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).2 hX
    rwa [ENNReal.toReal_ofReal (by unfold thr; nlinarith [sq_nonneg γ])] at this
  exact qb_mono hγ0 hγ2 hξ ENNReal.toReal_nonneg (ENNReal.toReal_mono hfin hY) hXt

end LQGMetricKPZ.Internal.WC
