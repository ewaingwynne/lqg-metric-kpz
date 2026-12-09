import LQGMetricKPZ.Internal.WorstCase.QuantumDet
import LQGMetricKPZ.Internal.WorstCase.BorelCantelli

/-!
# Worst-case bound for the quantum dimension: the almost-sure Step-1 event
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal.WC

open LQGMetric MeasureTheory Set Finset Filter
open scoped ENNReal

lemma zq_lt_one {ξ Q : ℝ} (hξ : 0 < ξ) (hQ : 2 < Q) (j : ℕ) : zq ξ Q j < 1 := by
  unfold zq
  have h2 : min (1 / 2) (ξ * (Q - 2) / 2) / ((j : ℝ) + 1) ≤ min (1 / 2) (ξ * (Q - 2) / 2) :=
    div_le_self (le_min (by norm_num) (by have := mul_pos hξ (by linarith : 0 < Q - 2); positivity))
      (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  linarith [min_le_left (1 / 2 : ℝ) (ξ * (Q - 2) / 2)]

lemma sQ_pos {ξ Q ζ : ℝ} (hζ0 : 0 < ζ) (hζ : ζ < ξ * (Q - 2)) (k : ℕ) : 0 < sQ ξ Q ζ k := by
  unfold sQ
  nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hζ0.le]


/-- **Step 1 of `(1.14)`**: a.s. the Step-1 event holds at the parameter `ζ_j`. -/
theorem ae_goodQ {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) (hξ : 0 < xiGamma γ)
    {D : DistC → ContMetric} (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {g : Ω → DistC} (hg : IsNormalizedWPGFF g P)
    (j : ℕ) : ∀ᵐ ω ∂P, GoodQ (D (g ω)) (xiGamma γ) (Q γ) (zq (xiGamma γ) (Q γ) j) := by
  have hQ := Q_gt_two hγ0 hγ2
  set ζ := zq (xiGamma γ) (Q γ) j with hζ
  have hζ0 : 0 < ζ := zq_pos hξ hQ j
  have hζ1 : ζ < 1 := zq_lt_one hξ hQ j
  have hζ2 : ζ < xiGamma γ * (Q γ - 2) := zq_lt hξ hQ j
  -- the empty event
  have hempty : ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      Internal.bigDiamSquares (D (g ω)) (sQ (xiGamma γ) (Q γ) ζ 0) n = ∅ := by
    have hs0 : 0 < sQ (xiGamma γ) (Q γ) ζ 0 := sQ_pos hζ0 hζ2 0
    have hs : sQ (xiGamma γ) (Q γ) ζ 0 < xiGamma γ * (Q γ - 2) := by unfold sQ; simp; linarith
    obtain ⟨C, α, hα, H⟩ := Internal.lem_4_1_empty hγ0 hγ2 hD hs0 hs
    filter_upwards [ae_eventually_notMem_geom P
      (fun n => {ω | (Internal.bigDiamSquares (D (g ω)) (sQ (xiGamma γ) (Q γ) ζ 0) n).Nonempty})
      C α hα (fun n => H P g hg n)] with ω hω
    filter_upwards [hω] with n hn
    simpa [Finset.not_nonempty_iff_eq_empty] using hn
  have hk : ∀ k : ℕ, ∀ᵐ ω ∂P, sQ (xiGamma γ) (Q γ) ζ k < xiGamma γ * Q γ → ∀ᶠ n in atTop,
      ((Internal.bigDiamSquares (D (g ω)) (sQ (xiGamma γ) (Q γ) ζ k) n).card : ℝ) ≤
        (2 : ℝ) ^ (eQ (xiGamma γ) (Q γ) ζ k * n) := by
    intro k
    by_cases hlt : sQ (xiGamma γ) (Q γ) ζ k < xiGamma γ * Q γ
    · obtain ⟨C, α, hα, H⟩ := Internal.lem_4_1 hγ0 hγ2 hD (sQ_pos hζ0 hζ2 k) hlt
        (ζ := ζ) ⟨hζ0, hζ1⟩
      filter_upwards [ae_eventually_notMem_geom P
        (fun n => {ω | (2 : ℝ) ^ ((2 - (xiGamma γ * Q γ - sQ (xiGamma γ) (Q γ) ζ k) ^ 2 /
          (2 * xiGamma γ ^ 2) + ζ) * n) <
            ((Internal.bigDiamSquares (D (g ω)) (sQ (xiGamma γ) (Q γ) ζ k) n).card : ℝ)})
        C α hα (fun n => H P g hg n)] with ω hω _
      filter_upwards [hω] with n hn
      exact not_lt.1 hn
    · exact Filter.Eventually.of_forall fun ω h => absurd h hlt
  have hall : ∀ᵐ ω ∂P, ∀ k : ℕ, sQ (xiGamma γ) (Q γ) ζ k < xiGamma γ * Q γ → ∀ᶠ n in atTop,
      ((Internal.bigDiamSquares (D (g ω)) (sQ (xiGamma γ) (Q γ) ζ k) n).card : ℝ) ≤
        (2 : ℝ) ^ (eQ (xiGamma γ) (Q γ) ζ k * n) := ae_all_iff.2 hk
  filter_upwards [hempty, hall] with ω h0 hω
  have hfin : ∀ᶠ n in atTop, ∀ k ∈ Finset.range (KQ (xiGamma γ) (Q γ) ζ + 1),
      sQ (xiGamma γ) (Q γ) ζ k < xiGamma γ * Q γ →
        ((Internal.bigDiamSquares (D (g ω)) (sQ (xiGamma γ) (Q γ) ζ k) n).card : ℝ) ≤
          (2 : ℝ) ^ (eQ (xiGamma γ) (Q γ) ζ k * n) := by
    rw [Filter.eventually_all_finset]
    intro k _
    by_cases hlt : sQ (xiGamma γ) (Q γ) ζ k < xiGamma γ * Q γ
    · filter_upwards [hω k hlt] with n hn _ using hn
    · exact Filter.Eventually.of_forall fun n h => absurd h hlt
  obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.1 (h0.and hfin)
  exact ⟨n₁, fun n hn => ⟨(hn₁ n hn).1, fun k hk' hlt =>
    (hn₁ n hn).2 k (Finset.mem_range.2 (Nat.lt_succ_of_le hk')) hlt⟩⟩


/-- **`(1.14)` below the threshold for subsets of the unit square**, normalized field. -/
theorem unitQ {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {g : Ω → DistC} (hg : IsNormalizedWPGFF g P) :
    ∀ᵐ ω ∂P, ∀ X : Set ℂ, X ⊆ Internal.unitSq → dimH X < ENNReal.ofReal (thr γ) →
      dimH ((D (g ω)).pt '' X) ≤ ENNReal.ofReal (qb γ (dimH X).toReal) := by
  have hξ : 0 < xiGamma γ := Base.xiGamma_pos hγ0
  filter_upwards [ae_all_iff.2 (fun j => ae_goodQ hγ0 hγ2 hξ hD P hg j)] with ω hω X hX hlt
  exact detQ hγ0 hγ2 hξ (D (g ω)) hω hX hlt

end LQGMetricKPZ.Internal.WC
