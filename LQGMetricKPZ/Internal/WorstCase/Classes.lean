import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The deterministic worst-case summation lemma (S2 F1 / F1′ repair)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal.WC

open scoped ENNReal
open Finset

lemma ofReal_two_rpow_rpow {a p : ℝ} (hp : 0 ≤ p) :
    ENNReal.ofReal ((2 : ℝ) ^ a) ^ p = ENNReal.ofReal ((2 : ℝ) ^ (p * a)) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp, ← Real.rpow_mul (by norm_num)]
  congr 2; ring

theorem sum_le_classes {ι : Type*} (T : Finset ι) (v : ι → ℝ≥0∞) (s : ℕ → ℝ)
    (N σ p B : ℝ) (e : ℕ → ℝ) (K : ℕ) (hN : 0 < N) (hp : 0 ≤ p) (hσK : σ ≤ s K)
    (h0 : ∀ i ∈ T, v i ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(s 0 * N))))
    (hk' : ∀ k, 1 ≤ k → k ≤ K → s (k - 1) < σ →
      ((T.filter fun i => ENNReal.ofReal ((2 : ℝ) ^ (-(s k * N))) < v i).card : ℝ) ≤
        (2 : ℝ) ^ (e k * N))
    (hB : (T.card : ℝ) ≤ B) :
    ∑ i ∈ T, v i ^ p ≤
      ∑ k ∈ (Icc 1 K).filter (fun k => s (k - 1) < σ),
        ENNReal.ofReal ((2 : ℝ) ^ (e k * N) * (2 : ℝ) ^ (-(p * s (k - 1) * N))) +
      ENNReal.ofReal (B * (2 : ℝ) ^ (-(p * σ * N))) := by
  classical
  set θ : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal ((2 : ℝ) ^ (-(s k * N))) with hθ
  set θσ : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (-(σ * N))) with hθσ
  set Kset := (Icc 1 K).filter (fun k => s (k - 1) < σ) with hKset
  rw [← Finset.sum_filter_add_sum_filter_not T (fun i => θσ < v i)]
  refine add_le_add ?_ ?_
  · have hpt : ∀ i ∈ T.filter (fun i => θσ < v i),
        v i ^ p ≤ ∑ k ∈ Kset, if θ k < v i then
          ENNReal.ofReal ((2 : ℝ) ^ (-(p * s (k - 1) * N))) else 0 := by
      intro i hi
      rw [mem_filter] at hi
      obtain ⟨hiT, hvi⟩ := hi
      have hKlt : θ K < v i := by
        refine lt_of_le_of_lt ?_ hvi
        refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
        nlinarith
      have hex : ∃ k, θ k < v i := ⟨K, hKlt⟩
      obtain ⟨k, hk1, hk0, hkK, hle⟩ : ∃ k, θ k < v i ∧ k ≠ 0 ∧ k ≤ K ∧ v i ≤ θ (k - 1) := by
        refine ⟨Nat.find hex, Nat.find_spec hex, ?_, Nat.find_min' hex hKlt, ?_⟩
        · intro h
          have := Nat.find_spec hex
          rw [h] at this
          exact absurd (h0 i hiT) (not_le.2 this)
        · refine not_lt.1 (Nat.find_min hex ?_)
          have : Nat.find hex ≠ 0 := by
            intro h
            have := Nat.find_spec hex
            rw [h] at this
            exact absurd (h0 i hiT) (not_le.2 this)
          omega
      have hσk : s (k - 1) < σ := by
        have h1 : ENNReal.ofReal ((2 : ℝ) ^ (-(σ * N))) <
            ENNReal.ofReal ((2 : ℝ) ^ (-(s (k - 1) * N))) := lt_of_lt_of_le hvi hle
        rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)] at h1
        have h2 := (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 h1
        nlinarith
      have hmem : k ∈ Kset := by
        rw [hKset, mem_filter, mem_Icc]
        exact ⟨⟨by omega, hkK⟩, hσk⟩
      calc v i ^ p ≤ θ (k - 1) ^ p := ENNReal.rpow_le_rpow hle hp
        _ = ENNReal.ofReal ((2 : ℝ) ^ (-(p * s (k - 1) * N))) := by
            rw [hθ]; simp only
            rw [ofReal_two_rpow_rpow hp]; congr 2; ring
        _ = (if θ k < v i then
              ENNReal.ofReal ((2 : ℝ) ^ (-(p * s (k - 1) * N))) else 0) := by
            simp [hk1]
        _ ≤ _ := Finset.single_le_sum (f := fun k => if θ k < v i then
              ENNReal.ofReal ((2 : ℝ) ^ (-(p * s (k - 1) * N))) else 0)
              (fun _ _ => bot_le) hmem
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [hKset, mem_filter, mem_Icc] at hk
    have hkk := hk
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (((T.filter (fun i => θσ < v i)).filter (fun i => θ k < v i)).card : ℝ≥0∞) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (e k * N)) := by
      rw [← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ((Nat.cast_le.2 ?_).trans (hk' k hkk.1.1 hkk.1.2 hkk.2))
      exact Finset.card_le_card (fun i hi => by
        simp only [mem_filter] at hi ⊢
        exact ⟨hi.1.1, hi.2⟩)
    rw [ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_left hcard _
  · have hpt : ∀ i ∈ T.filter (fun i => ¬ θσ < v i),
        v i ^ p ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(p * σ * N))) := by
      intro i hi
      rw [mem_filter] at hi
      calc v i ^ p ≤ θσ ^ p := ENNReal.rpow_le_rpow (not_lt.1 hi.2) hp
        _ = _ := by rw [hθσ, ofReal_two_rpow_rpow hp]; congr 2; ring
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (((T.filter (fun i => ¬ θσ < v i)).card : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal B := by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal ((Nat.cast_le.2 (Finset.card_filter_le _ _)).trans hB)
    have hB0 : 0 ≤ B := (Nat.cast_nonneg _).trans hB
    rw [ENNReal.ofReal_mul hB0]
    exact mul_le_mul_left hcard _

end LQGMetricKPZ.Internal.WC
