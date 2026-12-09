import LQGMetricKPZ.Internal.WorstCase.EuclidProb

/-!
# Worst-case bound for the Euclidean dimension: assembly over `x`, `ℓ`, `ζ`
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal.WC

open LQGMetric MeasureTheory Set Finset Filter Topology
open scoped ENNReal

lemma hb_nonneg {ξ Q u : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (hu0 : 0 ≤ u) (hu : u < 2 / (ξ * Q)) :
    0 ≤ hb ξ Q u := by
  rw [hb_eq_div hξ hQ hu0 hu]
  exact div_nonneg hu0 (tau_pos hξ hQ hu0 hu).le

lemma hb_continuousAt (ξ Q u : ℝ) : ContinuousAt (hb ξ Q) u := by
  unfold hb radic
  fun_prop

/-- **Deterministic worst-case bound for the Euclidean dimension** (below the threshold), for a
length metric whose Step-1 events hold for all `ζ_j`. -/
theorem detE {ξ Q : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (d : ContMetric) (hd : d.IsLength)
    (hgood : ∀ j : ℕ, GoodE d ξ Q (zE ξ Q j))
    {Y : Set ℂ} (hY : Y ⊆ unitSq) (hlt : dimH (d.pt '' Y) < ENNReal.ofReal (2 / (ξ * Q))) :
    dimH Y ≤ ENNReal.ofReal (hb ξ Q (dimH (d.pt '' Y)).toReal) := by
  set u : ℝ := (dimH (d.pt '' Y)).toReal with hu
  have hfin : dimH (d.pt '' Y) ≠ ⊤ := ne_top_of_lt (hlt.trans ENNReal.ofReal_lt_top)
  have hu0 : 0 ≤ u := ENNReal.toReal_nonneg
  have hξQ : 0 < 2 / (ξ * Q) := by positivity
  have hut : u < 2 / (ξ * Q) := by
    have := (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).2 hlt
    rwa [ENNReal.toReal_ofReal hξQ.le] at this
  have hdu : dimH (d.pt '' Y) = ENNReal.ofReal u := (ENNReal.ofReal_toReal hfin).symm
  have key : ∀ L : ℝ, hb ξ Q u < L → dimH Y ≤ ENNReal.ofReal L := by
    intro L hL
    obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.1 (hb_continuousAt ξ Q u) (L - hb ξ Q u)
      (by linarith)
    set ℓ : ℝ := min (u + δ / 2) ((u + 2 / (ξ * Q)) / 2) with hℓ
    have hux : u < ℓ := lt_min (by linarith) (by linarith)
    have hℓt : ℓ < 2 / (ξ * Q) := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hℓ0 : 0 < ℓ := lt_of_le_of_lt hu0 hux
    have hbl : hb ξ Q ℓ < L := by
      have hdist : dist ℓ u < δ := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        have := min_le_left (u + δ / 2) ((u + 2 / (ξ * Q)) / 2)
        linarith
      have := hδ hdist
      rw [Real.dist_eq, abs_lt] at this
      linarith [this.2]
    have hτ := tau_pos hξ hQ hℓ0.le hℓt
    have hτQ := tau_lt hξ hQ hℓ0.le hℓt
    have hb2 := hb_lt_two hξ hQ hℓ0.le hℓt
    have hbd := hb_eq_div hξ hQ hℓ0.le hℓt
    set τ := tau ξ Q ℓ with hτdef
    set x : ℝ := (hb ξ Q ℓ + min L 2) / 2 with hx
    have hmin : hb ξ Q ℓ < min L 2 := lt_min hbl hb2
    have hbx : hb ξ Q ℓ < x := by rw [hx]; linarith
    have hxL : x ≤ L := by
      have := min_le_left L 2; rw [hx]; linarith
    have hx2 : x ≤ 2 := by
      have := min_le_right L 2; rw [hx]; linarith
    have hxτ : ℓ < x * τ := by
      rw [hbd, div_lt_iff₀ hτ] at hbx; exact hbx
    have hA : 0 < 3 + 1 / (2 * ξ ^ 2 * τ ^ 2) + x := by
      have : 0 < x := lt_of_le_of_lt (hb_nonneg hξ hQ hℓ0.le hℓt) hbx
      positivity
    set c : ℝ := min ((1 / (ξ * Q) - τ) / 2) ((x * τ - ℓ) / (2 * (3 + 1 / (2 * ξ ^ 2 * τ ^ 2) + x)))
      with hc
    have hc0 : 0 < c := lt_min (by linarith) (div_pos (by linarith) (by positivity))
    obtain ⟨j, hj⟩ := exists_zE_le hξ hQ hc0
    have hζ0 := zE_pos hξ hQ j
    have hζ2 := zE_lt hξ hQ j
    have hx0 : 0 < x := lt_of_le_of_lt (hb_nonneg hξ hQ hℓ0.le hℓt) hbx
    have hdim : dimH (d.pt '' Y) < ENNReal.ofReal ℓ := by
      rw [hdu]; exact (ENNReal.ofReal_lt_ofReal_iff hℓ0).2 hux
    refine (detE_core hξ hQ hℓ0 hℓt hx2 hxτ hζ0 hζ2 ?_ ?_ d hd hY hdim (hgood j)).trans
      (ENNReal.ofReal_le_ofReal hxL)
    · have := hj.trans (min_le_left _ _); linarith
    · have := hj.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at this
      nlinarith
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  by_cases hct : c = ⊤
  · rw [hct]; exact le_top
  · have h1 : hb ξ Q u < c.toReal :=
      (ENNReal.ofReal_lt_iff_lt_toReal (hb_nonneg hξ hQ hu0 hut) hct).1 hc
    have := key c.toReal h1
    rwa [ENNReal.ofReal_toReal hct] at this

end LQGMetricKPZ.Internal.WC
