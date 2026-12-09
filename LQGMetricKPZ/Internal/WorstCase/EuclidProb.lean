import LQGMetricKPZ.Internal.WorstCase.EuclidCore
import LQGMetricKPZ.Internal.WorstCase.QuantumProb

/-!
# Worst-case bound for the Euclidean dimension: the almost-sure Step-1 event
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal.WC

open LQGMetric MeasureTheory Set Finset Filter
open scoped ENNReal

/-- the parameters `ζ_j = min(1/2, 1/(2ξ(Q+2))) / (j+1)` of the Borel–Cantelli events -/
noncomputable def zE (ξ Q : ℝ) (j : ℕ) : ℝ := min (1 / 2) (1 / (2 * (ξ * (Q + 2)))) / (j + 1)

lemma zE_pos {ξ Q : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (j : ℕ) : 0 < zE ξ Q j := by
  unfold zE
  have : 0 < 1 / (2 * (ξ * (Q + 2))) := by positivity
  positivity

lemma zE_le {ξ Q : ℝ} (j : ℕ) (hξ : 0 < ξ) (hQ : 0 < Q) :
    zE ξ Q j ≤ min (1 / 2) (1 / (2 * (ξ * (Q + 2)))) := by
  unfold zE
  have : 0 < 1 / (2 * (ξ * (Q + 2))) := by positivity
  exact div_le_self (le_min (by norm_num) this.le) (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])

lemma zE_lt_one {ξ Q : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (j : ℕ) : zE ξ Q j < 1 := by
  linarith [zE_le j hξ hQ, min_le_left (1 / 2 : ℝ) (1 / (2 * (ξ * (Q + 2))))]

lemma zE_lt {ξ Q : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (j : ℕ) : zE ξ Q j < 1 / (ξ * (Q + 2)) := by
  have h1 := zE_le j hξ hQ
  have h2 := min_le_right (1 / 2 : ℝ) (1 / (2 * (ξ * (Q + 2))))
  have h3 : 0 < 1 / (ξ * (Q + 2)) := by positivity
  have : 1 / (2 * (ξ * (Q + 2))) = 1 / (ξ * (Q + 2)) / 2 := by field_simp
  linarith

lemma exists_zE_le {ξ Q : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) {c : ℝ} (hc : 0 < c) :
    ∃ j : ℕ, zE ξ Q j ≤ c := by
  have h0 : 0 < min (1 / 2) (1 / (2 * (ξ * (Q + 2)))) := lt_min (by norm_num) (by positivity)
  obtain ⟨j, hj⟩ := exists_nat_gt (min (1 / 2) (1 / (2 * (ξ * (Q + 2)))) / c)
  refine ⟨j, ?_⟩
  unfold zE
  rw [div_le_iff₀ (by positivity)]
  rw [div_lt_iff₀ hc] at hj
  nlinarith

lemma tE_pos {ξ Q ζ : ℝ} (hζ : 0 < ζ) (hζ2 : ζ < 1 / (ξ * (Q + 2))) (k : ℕ) : 0 < tE ξ Q ζ k := by
  unfold tE
  nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hζ.le]

/-- **Step 1 of `(1.15)`**: a.s. the Step-1 event holds at the parameter `ζ_j`. -/
theorem ae_goodE {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) (hξ : 0 < xiGamma γ)
    {D : DistC → ContMetric} (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {g : Ω → DistC} (hg : IsNormalizedWPGFF g P)
    (j : ℕ) : ∀ᵐ ω ∂P, GoodE (D (g ω)) (xiGamma γ) (Q γ) (zE (xiGamma γ) (Q γ) j) := by
  have hQ := Q_gt_two hγ0 hγ2
  have hQ0 : 0 < Q γ := by linarith
  set ζ := zE (xiGamma γ) (Q γ) j with hζ
  have hζ0 : 0 < ζ := zE_pos hξ hQ0 j
  have hζ1 : ζ < 1 := zE_lt_one hξ hQ0 j
  have hζ2 : ζ < 1 / (xiGamma γ * (Q γ + 2)) := zE_lt hξ hQ0 j
  have hempty : ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      Internal.largeTiles (D (g ω)) n (tE (xiGamma γ) (Q γ) ζ 0) = ∅ := by
    have ht0 : 0 < tE (xiGamma γ) (Q γ) ζ 0 := tE_pos hζ0 hζ2 0
    have ht : tE (xiGamma γ) (Q γ) ζ 0 < 1 / (xiGamma γ * (Q γ + 2)) := by
      unfold tE; simp; linarith
    obtain ⟨C, α, hα, H⟩ := Internal.lem_4_3_empty hγ0 hγ2 hD ht0 ht
    filter_upwards [ae_eventually_notMem_geom P
      (fun n => {ω | (Internal.largeTiles (D (g ω)) n (tE (xiGamma γ) (Q γ) ζ 0)).Nonempty})
      C α hα (fun n => H P g hg n)] with ω hω
    filter_upwards [hω] with n hn
    simpa [Finset.not_nonempty_iff_eq_empty] using hn
  have hk : ∀ k : ℕ, ∀ᵐ ω ∂P, tE (xiGamma γ) (Q γ) ζ k < 1 / (xiGamma γ * Q γ) → ∀ᶠ n in atTop,
      ((Internal.largeTiles (D (g ω)) n (tE (xiGamma γ) (Q γ) ζ k)).card : ℝ) ≤
        (2 : ℝ) ^ (eE (xiGamma γ) (Q γ) ζ k * n) := by
    intro k
    by_cases hlt : tE (xiGamma γ) (Q γ) ζ k < 1 / (xiGamma γ * Q γ)
    · obtain ⟨C, α, hα, H⟩ := Internal.lem_4_3 hγ0 hγ2 hD (tE_pos hζ0 hζ2 k) hlt
        (ζ := ζ) ⟨hζ0, hζ1⟩
      filter_upwards [ae_eventually_notMem_geom P
        (fun n => {ω | (2 : ℝ) ^ (eE (xiGamma γ) (Q γ) ζ k * n) <
            ((Internal.largeTiles (D (g ω)) n (tE (xiGamma γ) (Q γ) ζ k)).card : ℝ)})
        C α hα (fun n => H P g hg n)] with ω hω _
      filter_upwards [hω] with n hn
      exact not_lt.1 hn
    · exact Filter.Eventually.of_forall fun ω h => absurd h hlt
  have hall := ae_all_iff.2 hk
  filter_upwards [hempty, hall] with ω h0 hω
  have hfin : ∀ᶠ n in atTop, ∀ k ∈ Finset.range (KE (xiGamma γ) (Q γ) ζ + 1),
      tE (xiGamma γ) (Q γ) ζ k < 1 / (xiGamma γ * Q γ) →
        ((Internal.largeTiles (D (g ω)) n (tE (xiGamma γ) (Q γ) ζ k)).card : ℝ) ≤
          (2 : ℝ) ^ (eE (xiGamma γ) (Q γ) ζ k * n) := by
    rw [Filter.eventually_all_finset]
    intro k _
    by_cases hlt : tE (xiGamma γ) (Q γ) ζ k < 1 / (xiGamma γ * Q γ)
    · filter_upwards [hω k hlt] with n hn _ using hn
    · exact Filter.Eventually.of_forall fun n h => absurd h hlt
  obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.1 (h0.and hfin)
  exact ⟨n₁, fun n hn => ⟨(hn₁ n hn).1, fun k hk' hlt =>
    (hn₁ n hn).2 k (Finset.mem_range.2 (Nat.lt_succ_of_le hk')) hlt⟩⟩

end LQGMetricKPZ.Internal.WC
