import LQGMetricKPZ.Internal.Thick.Blocks
import LQGMetricKPZ.Internal.Thick.Defs
import LQGMetric.Field.CircleAvgBridge

/-!
# Annulus covariance vanishing

Increments of the circle average field over annuli with separated radii are uncorrelated
(`incCov_annuli_zero`), the covariance input for annulus independence (T1).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open LQGMetric LQGMetric.CircleAvg

namespace LQGMetricKPZ.Internal

lemma circleAverage_const_of_sphere {φ : ℂ → ℝ} {A : ℂ} {ρ K : ℝ} (hρ : 0 < ρ)
    (h : ∀ u : ℂ, ‖A - u‖ = ρ → φ u = K) : Real.circleAverage φ A ρ = K := by
  have : Set.EqOn φ (fun _ => K) (sphere A |ρ|) := fun u hu => by
    apply h
    rw [norm_sub_rev]
    simpa [abs_of_pos hρ, dist_eq_norm] using hu
  rw [Real.circleAverage_congr_sphere this, Real.circleAverage_const]

/-- **Annulus covariance lemma** (`hmp10:lem3.3#annulus-indep`, covariance part): increments over
two concentric annuli are uncorrelated if one pair of circles lies in the inner disc of the other
annulus, or the two outer discs are disjoint. -/
theorem incCov_annuli_zero {A B : ℂ} {r r' s s' : ℝ} (hr : 0 < r) (hr' : 0 < r') (hs : 0 < s)
    (hs' : 0 < s')
    (h : (‖A - B‖ + max r r' ≤ min s s') ∨ (max s s' + max r r' ≤ ‖A - B‖)) :
    incCov A r A r' B s B s' = 0 := by
  set φ : ℂ → ℝ := fun u => circLog B s u - circLog B s' u with hφ
  have hci : ∀ (a : ℂ) (t : ℝ), 0 < t → ∀ (c : ℂ) (ρ : ℝ), CircleIntegrable (circLog a t) c ρ :=
    fun a t ht c ρ => ((continuous_circLog ht.ne' a).continuousOn).circleIntegrable'
  have e : ∀ ρ : ℝ, circCov A ρ B s - circCov A ρ B s' = Real.circleAverage φ A ρ := by
    intro ρ
    simp only [circCov, hφ]
    rw [Real.circleAverage_fun_sub (hci _ _ hs _ _) (hci _ _ hs' _ _)]
  have hF : ∃ K : ℝ, ∀ ρ : ℝ, 0 < ρ → ρ ≤ max r r' → Real.circleAverage φ A ρ = K := by
    rcases h with h | h
    · refine ⟨Real.log s - Real.log s', fun ρ hρ hρm => circleAverage_const_of_sphere hρ ?_⟩
      intro u hu
      have h1 : ‖B - u‖ ≤ min s s' := by
        calc ‖B - u‖ = ‖(B - A) + (A - u)‖ := by ring_nf
          _ ≤ ‖B - A‖ + ‖A - u‖ := norm_add_le _ _
          _ ≤ ‖A - B‖ + max r r' := by rw [norm_sub_rev B A, hu]; linarith
          _ ≤ _ := h
      simp only [hφ, circLog_eq_log_max hs, circLog_eq_log_max hs', norm_sub_rev B u]
      rw [norm_sub_rev] at h1
      rw [max_eq_left (h1.trans (min_le_left _ _)), max_eq_left (h1.trans (min_le_right _ _))]
    · refine ⟨0, fun ρ hρ hρm => circleAverage_const_of_sphere hρ ?_⟩
      intro u hu
      have h1 : max s s' ≤ ‖u - B‖ := by
        have : ‖A - B‖ ≤ ‖A - u‖ + ‖u - B‖ := by
          calc ‖A - B‖ = ‖(A - u) + (u - B)‖ := by ring_nf
            _ ≤ _ := norm_add_le _ _
        rw [hu] at this; linarith
      simp only [hφ, circLog_eq_log_max hs, circLog_eq_log_max hs', norm_sub_rev B u]
      rw [max_eq_right (le_trans (le_max_left _ _) h1), max_eq_right (le_trans (le_max_right _ _) h1)]
      ring
  obtain ⟨K, hK⟩ := hF
  have h1 := e r
  have h2 := e r'
  rw [hK r hr (le_max_left _ _)] at h1
  rw [hK r' hr' (le_max_right _ _)] at h2
  simp only [incCov]
  linarith

end LQGMetricKPZ.Internal
