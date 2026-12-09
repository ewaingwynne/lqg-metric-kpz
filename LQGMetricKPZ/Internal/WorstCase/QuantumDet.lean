import LQGMetricKPZ.Internal.WorstCase.QuantumCore

/-!
# Worst-case bound for the quantum dimension: assembly over `x`, `ℓ`, `ζ`
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal.WC

open LQGMetric MeasureTheory Set Finset Filter Topology
open scoped ENNReal NNReal

/-- the parameters `ζ_j = min(1/2, ξ(Q−2)/2) / (j+1)` of the Borel–Cantelli events -/
noncomputable def zq (ξ Q : ℝ) (j : ℕ) : ℝ := min (1 / 2) (ξ * (Q - 2) / 2) / (j + 1)

lemma zq_pos {ξ Q : ℝ} (hξ : 0 < ξ) (hQ : 2 < Q) (j : ℕ) : 0 < zq ξ Q j := by
  unfold zq
  have : 0 < ξ * (Q - 2) := mul_pos hξ (by linarith)
  positivity

lemma zq_lt {ξ Q : ℝ} (hξ : 0 < ξ) (hQ : 2 < Q) (j : ℕ) : zq ξ Q j < ξ * (Q - 2) := by
  unfold zq
  have h0 : 0 < ξ * (Q - 2) := mul_pos hξ (by linarith)
  have h1 : min (1 / 2) (ξ * (Q - 2) / 2) ≤ ξ * (Q - 2) / 2 := min_le_right _ _
  have h2 : min (1 / 2) (ξ * (Q - 2) / 2) / ((j : ℝ) + 1) ≤ min (1 / 2) (ξ * (Q - 2) / 2) :=
    div_le_self (le_min (by norm_num) (by positivity)) (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  linarith

lemma exists_zq_le {ξ Q : ℝ} (hξ : 0 < ξ) (hQ : 2 < Q) {c : ℝ} (hc : 0 < c) :
    ∃ j : ℕ, zq ξ Q j ≤ c := by
  have h0 : 0 < ξ * (Q - 2) := mul_pos hξ (by linarith)
  obtain ⟨j, hj⟩ := exists_nat_gt (min (1 / 2) (ξ * (Q - 2) / 2) / c)
  refine ⟨j, ?_⟩
  unfold zq
  rw [div_le_iff₀ (by positivity)]
  rw [div_lt_iff₀ hc] at hj
  nlinarith

/-- **Deterministic worst-case bound for the quantum dimension** (below the threshold), for a
continuous metric whose Step-1 events hold for all `ζ_j`. -/
theorem detQ {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) (hξ : 0 < xiGamma γ) (d : ContMetric)
    (hgood : ∀ j : ℕ, GoodQ d (xiGamma γ) (Q γ) (zq (xiGamma γ) (Q γ) j))
    {X : Set ℂ} (hX : X ⊆ unitSq) (hlt : dimH X < ENNReal.ofReal (thr γ)) :
    dimH (d.pt '' X) ≤ ENNReal.ofReal (qb γ (dimH X).toReal) := by
  have hQ := Q_gt_two hγ0 hγ2
  set u : ℝ := (dimH X).toReal with hu
  have hfin : dimH X ≠ ⊤ := ne_top_of_lt (hlt.trans ENNReal.ofReal_lt_top)
  have hu0 : 0 ≤ u := ENNReal.toReal_nonneg
  have hut : u < thr γ := by
    have := (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).2 hlt
    rwa [ENNReal.toReal_ofReal (by unfold thr; nlinarith [sq_nonneg γ])] at this
  have hdu : dimH X = ENNReal.ofReal u := (ENNReal.ofReal_toReal hfin).symm
  have key : ∀ L : ℝ, qb γ u < L → dimH (d.pt '' X) ≤ ENNReal.ofReal L := by
    intro L hL
    obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.1 (qb_continuousAt hγ0 hγ2 hξ hu0) (L - qb γ u)
      (by linarith)
    set x : ℝ := min (u + δ / 2) ((u + thr γ) / 2) with hx
    have hux : u < x := lt_min (by linarith) (by linarith)
    have hxt : x < thr γ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hx0 : 0 < x := lt_of_le_of_lt hu0 hux
    have hqx : qb γ x < L := by
      have hdist : dist x u < δ := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        have := min_le_left (u + δ / 2) ((u + thr γ) / 2)
        linarith
      have := hδ hdist
      rw [Real.dist_eq, abs_lt] at this
      linarith [this.2]
    set a : ℝ := Real.sqrt (4 - 2 * x) with ha
    have hqa : qb γ x < a / xiGamma γ := qb_lt hγ0 hγ2 hξ hx0.le hxt
    set ℓ : ℝ := (qb γ x + min L (a / xiGamma γ)) / 2 with hℓ
    have hℓ1 : qb γ x < ℓ := by
      have : qb γ x < min L (a / xiGamma γ) := lt_min hqx hqa
      rw [hℓ]; linarith
    have hℓL : ℓ ≤ L := by
      have := min_le_left L (a / xiGamma γ)
      have h2 : qb γ x < min L (a / xiGamma γ) := lt_min hqx hqa
      rw [hℓ]; linarith
    have hℓa : ℓ < a / xiGamma γ := by
      have := min_le_right L (a / xiGamma γ)
      have h2 : qb γ x < min L (a / xiGamma γ) := lt_min hqx hqa
      rw [hℓ]; linarith
    have hℓ0 : 0 ≤ ℓ := (qb_nonneg hγ0 hγ2 hξ hx0.le).trans hℓ1.le
    have hp := Q_sub_sqrt_pos hγ0 hγ2 hx0.le
    have hσ : sigQ γ x = xiGamma γ * (Q γ - a) := rfl
    have hxσ : x < ℓ * sigQ γ x := by
      have := hℓ1
      unfold qb at this
      rw [div_lt_iff₀ (mul_pos hξ hp)] at this
      rw [hσ]; linarith
    have hℓξ : ℓ * xiGamma γ < a := by rwa [lt_div_iff₀ hξ] at hℓa
    have hapos : 0 < a := lt_of_le_of_lt (by positivity) hℓξ
    have hK : 0 < Q γ / xiGamma γ + 1 + ℓ := by positivity
    set c : ℝ := min (min (xiGamma γ * a) (xiGamma γ * (a - ℓ * xiGamma γ)))
      ((ℓ * sigQ γ x - x) / (2 * (Q γ / xiGamma γ + 1 + ℓ))) with hc
    have hc0 : 0 < c := by
      refine lt_min (lt_min (mul_pos hξ hapos) (mul_pos hξ (by linarith))) ?_
      apply div_pos (by linarith) (by positivity)
    obtain ⟨j, hj⟩ := exists_zq_le hξ hQ hc0
    have hxX : μH[x] X = 0 := by
      have := hausdorffMeasure_of_dimH_lt (X := ℂ) (s := X) (d := x.toNNReal) (by
        rw [hdu]
        have : ((x.toNNReal : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal x := rfl
        rw [this]
        exact (ENNReal.ofReal_lt_ofReal_iff hx0).2 hux)
      rwa [Real.coe_toNNReal _ hx0.le] at this
    refine (detQ_core hγ0 hγ2 hξ d hX hx0 hxt hxX hℓ1 (zq_pos hξ hQ j) (zq_lt hξ hQ j) ?_ ?_ ?_
      (hgood j)).trans (ENNReal.ofReal_le_ofReal hℓL)
    · have := hj.trans ((min_le_left _ _).trans (min_le_left _ _))
      rw [hσ]; nlinarith
    · have := hj.trans ((min_le_left _ _).trans (min_le_right _ _))
      rw [hσ]; nlinarith
    · have := hj.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at this
      nlinarith
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  by_cases hct : c = ⊤
  · rw [hct]; exact le_top
  · have h1 : qb γ u < c.toReal := by
      have := (ENNReal.ofReal_lt_iff_lt_toReal (qb_nonneg hγ0 hγ2 hξ hu0) hct).1 hc
      exact this
    have := key c.toReal h1
    rwa [ENNReal.ofReal_toReal hct] at this

end LQGMetricKPZ.Internal.WC
