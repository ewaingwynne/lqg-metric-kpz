import LQGMetricKPZ.Internal.Tiling.Lem41
import LQGMetricKPZ.Internal.WorstCase.RealQ
import LQGMetricKPZ.Internal.WorstCase.Classes

/-!
# Worst-case bound for the quantum dimension: the per-level estimate
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal.WC

open LQGMetric Finset
open scoped ENNReal

/-- the partition points `s_k = ξ(Q−2) − ζ + kζ` -/
def sQ (ξ Q ζ : ℝ) (k : ℕ) : ℝ := ξ * (Q - 2) - ζ + k * ζ

/-- the count exponents `e_k = 2 − a(s_k) + ζ` -/
noncomputable def eQ (ξ Q ζ : ℝ) (k : ℕ) : ℝ := 2 - aq ξ Q (sQ ξ Q ζ k) + ζ

/-- number of partition steps -/
noncomputable def KQ (ξ Q ζ : ℝ) : ℕ := ⌈ξ * Q / ζ⌉₊

lemma sQ_succ (ξ Q ζ : ℝ) (k : ℕ) : sQ ξ Q ζ (k + 1) = sQ ξ Q ζ k + ζ := by
  unfold sQ; push_cast; ring

/-- the good event of Step 1 for `(1.14)` at the parameter `ζ`, for a continuous metric `d` -/
def GoodQ (d : ContMetric) (ξ Q ζ : ℝ) : Prop :=
  ∃ n₁ : ℕ, ∀ n ≥ n₁, Internal.bigDiamSquares d (sQ ξ Q ζ 0) n = ∅ ∧
    ∀ k ≤ KQ ξ Q ζ, sQ ξ Q ζ k < ξ * Q →
      ((Internal.bigDiamSquares d (sQ ξ Q ζ k) n).card : ℝ) ≤ (2 : ℝ) ^ (eQ ξ Q ζ k * n)

/-- **Per-level worst-case bound** (S2 F1 repair) for `(1.14)`. -/
theorem level_bound_q {ξ Q ℓ x ζ σ : ℝ} (hξ : 0 < ξ) (hℓ : 0 ≤ ℓ)
    (hζ : 0 < ζ) (hζ2 : ζ < ξ * (Q - 2))
    (hσ0 : 0 ≤ σ) (hσQ : σ + ζ ≤ ξ * Q) (hσs : σ + ζ ≤ ξ * (Q - ℓ * ξ))
    (hδ : ζ * (Q / ξ + 1 + ℓ) ≤ (ℓ * σ - x) / 2) (hxσ : x < ℓ * σ)
    (hfσ : 2 - aq ξ Q σ - ℓ * σ = x - ℓ * σ)
    (d : ContMetric) {n : ℕ} (hn : 1 ≤ n)
    (h0 : Internal.bigDiamSquares d (sQ ξ Q ζ 0) n = ∅)
    (hk : ∀ k ≤ KQ ξ Q ζ, sQ ξ Q ζ k < ξ * Q →
      ((Internal.bigDiamSquares d (sQ ξ Q ζ k) n).card : ℝ) ≤ (2 : ℝ) ^ (eQ ξ Q ζ k * n))
    (T : Finset Internal.DSq) (hT : T ⊆ Internal.dyadicIdx n)
    (hcard : (T.card : ℝ) ≤ (2 : ℝ) ^ (x * n)) :
    ∑ q ∈ T, Internal.qdiam d q.set ^ ℓ ≤
      ENNReal.ofReal (((KQ ξ Q ζ : ℝ) + 1) * (2 : ℝ) ^ (-(((ℓ * σ - x) / 2) * n))) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set δ : ℝ := (ℓ * σ - x) / 2 with hδdef
  have hδ0 : 0 < δ := by rw [hδdef]; linarith
  have hKσ : σ ≤ sQ ξ Q ζ (KQ ξ Q ζ) := by
    unfold sQ KQ
    have h1 : ξ * Q / ζ ≤ ⌈ξ * Q / ζ⌉₊ := Nat.le_ceil _
    have h2 : ξ * Q ≤ (⌈ξ * Q / ζ⌉₊ : ℝ) * ζ := by
      rwa [div_le_iff₀ hζ] at h1
    nlinarith
  have hmain := sum_le_classes T (fun q => Internal.qdiam d q.set) (sQ ξ Q ζ) (n : ℝ) σ ℓ
    ((2 : ℝ) ^ (x * n)) (eQ ξ Q ζ) (KQ ξ Q ζ) hnR hℓ hKσ
    (by
      intro q hq
      by_contra hcon
      rw [not_le] at hcon
      have : q ∈ Internal.bigDiamSquares d (sQ ξ Q ζ 0) n := by
        unfold Internal.bigDiamSquares
        exact Finset.mem_filter.2 ⟨hT hq, hcon⟩
      rw [h0] at this
      exact absurd this (Finset.notMem_empty _))
    (by
      intro k hk1 hkK hsk
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at hsk
      have hsj := sQ_succ ξ Q ζ j
      refine le_trans ?_ (hk (j + 1) hkK (by linarith))
      exact_mod_cast Finset.card_le_card (fun q hq => by
        simp only [Finset.mem_filter] at hq
        unfold Internal.bigDiamSquares
        exact Finset.mem_filter.2 ⟨hT hq.1, hq.2⟩))
    hcard
  refine hmain.trans ?_
  set c : ℝ := (2 : ℝ) ^ (-(δ * n)) with hc
  have hc0 : 0 < c := by positivity
  have hterm : ∀ k ∈ (Icc 1 (KQ ξ Q ζ)).filter (fun k => sQ ξ Q ζ (k - 1) < σ),
      ENNReal.ofReal ((2 : ℝ) ^ (eQ ξ Q ζ k * n) * (2 : ℝ) ^ (-(ℓ * sQ ξ Q ζ (k - 1) * n))) ≤
        ENNReal.ofReal c := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨hk1, hkK⟩, hsk⟩ := hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hsk
    have hsj := sQ_succ ξ Q ζ j
    simp only [Nat.add_sub_cancel]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.rpow_add (by norm_num), hc]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hmono := fq_mono (ξ := ξ) (Q := Q) (ℓ := ℓ) (s := sQ ξ Q ζ (j + 1)) (s' := σ + ζ) hξ
      (by linarith) hσs
    have hlip := fq_lip (ξ := ξ) (Q := Q) (ℓ := ℓ) (σ := σ) (ζ := ζ) hξ hσ0 hζ.le hℓ
    have hE : eQ ξ Q ζ (j + 1) - ℓ * sQ ξ Q ζ j ≤ -δ := by
      unfold eQ
      rw [hsj] at hmono ⊢
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hE hnR.le]
  have hlast : ENNReal.ofReal ((2 : ℝ) ^ (x * n) * (2 : ℝ) ^ (-(ℓ * σ * n))) ≤ ENNReal.ofReal c := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.rpow_add (by norm_num), hc]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    nlinarith
  calc _ ≤ ∑ k ∈ (Icc 1 (KQ ξ Q ζ)).filter (fun k => sQ ξ Q ζ (k - 1) < σ), ENNReal.ofReal c +
        ENNReal.ofReal c := add_le_add (Finset.sum_le_sum hterm) hlast
    _ = (((Icc 1 (KQ ξ Q ζ)).filter (fun k => sQ ξ Q ζ (k - 1) < σ)).card + 1 : ℕ) •
          ENNReal.ofReal c := by rw [Finset.sum_const, add_smul, one_smul]
    _ ≤ ((KQ ξ Q ζ + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal c := by
        rw [nsmul_eq_mul]
        gcongr
        exact (Finset.card_filter_le _ _).trans (by simp)
    _ = ENNReal.ofReal (((KQ ξ Q ζ : ℝ) + 1) * c) := by
        rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast]
        push_cast; rfl

end LQGMetricKPZ.Internal.WC
