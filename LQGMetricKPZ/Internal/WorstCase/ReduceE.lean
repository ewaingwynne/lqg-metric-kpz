import LQGMetricKPZ.Internal.WorstCase.EuclidDet
import LQGMetricKPZ.Internal.WorstCase.Decomp
import LQGMetricKPZ.Internal.Reduction.Normalize

/-!
# `(1.15)` for a normalized field and all `X ⊆ ℂ`
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal.WC

open LQGMetric MeasureTheory Set
open scoped ENNReal

/-- **`(1.15)` below the threshold for subsets of the unit square**, normalized field. -/
theorem unitE {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {g : Ω → DistC} (hg : IsNormalizedWPGFF g P) :
    ∀ᵐ ω ∂P, ∀ Y : Set ℂ, Y ⊆ unitSq →
      dimH ((D (g ω)).pt '' Y) < ENNReal.ofReal (2 / (xiGamma γ * Q γ)) →
      dimH Y ≤ ENNReal.ofReal (hb (xiGamma γ) (Q γ) (dimH ((D (g ω)).pt '' Y)).toReal) := by
  have hξ : 0 < xiGamma γ := Base.xiGamma_pos hγ0
  have hQ0 : 0 < Q γ := by linarith [Q_gt_two hγ0 hγ2]
  have hlen : ∀ᵐ ω ∂P, (D (g ω)).IsLength :=
    hD.length P g (isGFFPlusCont_of_isWholePlaneGFF' hg.1)
  filter_upwards [ae_all_iff.2 (fun j => ae_goodE hγ0 hγ2 hξ hD P hg j), hlen] with ω hω hl Y hY hlt
  exact detE hξ hQ0 (D (g ω)) hl hω hY hlt

theorem euclid_normalized {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {g : Ω → DistC} (hg : IsNormalizedWPGFF g P) :
    ∀ᵐ ω ∂P, ∀ X : Set ℂ,
      (dimH ((D (g ω)).pt '' X) < ENNReal.ofReal (2 / (xiGamma γ * Q γ)) →
        dimH X ≤ ENNReal.ofReal (hb (xiGamma γ) (Q γ) (dimH ((D (g ω)).pt '' X)).toReal)) ∧
      (ENNReal.ofReal (2 / (xiGamma γ * Q γ)) ≤ dimH ((D (g ω)).pt '' X) → dimH X ≤ 2) := by
  have hξ : 0 < xiGamma γ := Base.xiGamma_pos hγ0
  have hQ0 : 0 < Q γ := by linarith [Q_gt_two hγ0 hγ2]
  have h1 : ∀ᵐ ω ∂P, ∀ z : ℤ × ℤ, ∃ K : ℝ, 0 < K ∧ ∀ u v : ℂ,
      (D (g ω)).1 (u + zc z, v + zc z) = K * (D (gz (zc z) (g ω))).1 (u, v) :=
    ae_all_iff.2 fun z => ae_translate hD hg (zc z)
  have h2 : ∀ᵐ ω ∂P, ∀ z : ℤ × ℤ, ∀ Y : Set ℂ, Y ⊆ unitSq →
      dimH ((D (gz (zc z) (g ω))).pt '' Y) < ENNReal.ofReal (2 / (xiGamma γ * Q γ)) →
      dimH Y ≤ ENNReal.ofReal (hb (xiGamma γ) (Q γ)
        (dimH ((D (gz (zc z) (g ω))).pt '' Y)).toReal) :=
    ae_all_iff.2 fun z => unitE hγ0 hγ2 hD P (isNormalized_gz hg (zc z))
  filter_upwards [h1, h2] with ω hω1 hω2 X
  refine ⟨fun hX => ?_, fun _ => ?_⟩
  · rw [dimH_eq_iSup_Yz X]
    refine iSup_le fun z => ?_
    have hle : dimH ((D (gz (zc z) (g ω))).pt '' Yz X z) ≤ dimH ((D (g ω)).pt '' X) := by
      rw [dimH_pt_eq_iSup (fun z => D (gz (zc z) (g ω))) hω1 X]
      exact le_iSup (fun z => dimH ((D (gz (zc z) (g ω))).pt '' Yz X z)) z
    have hfin : dimH ((D (g ω)).pt '' X) ≠ ⊤ := ne_top_of_lt (hX.trans ENNReal.ofReal_lt_top)
    have hξQ : 0 < 2 / (xiGamma γ * Q γ) := by positivity
    have hXt : (dimH ((D (g ω)).pt '' X)).toReal < 2 / (xiGamma γ * Q γ) := by
      have := (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).2 hX
      rwa [ENNReal.toReal_ofReal hξQ.le] at this
    refine (hω2 z (Yz X z) inter_subset_right (hle.trans_lt hX)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    exact hb_mono hξ hQ0 ENNReal.toReal_nonneg (ENNReal.toReal_mono hfin hle) hXt
  · calc dimH X ≤ dimH (univ : Set ℂ) := dimH_mono (subset_univ _)
      _ = 2 := by
        rw [Real.dimH_univ_eq_finrank, Complex.finrank_real_complex]; norm_num

end LQGMetricKPZ.Internal.WC
