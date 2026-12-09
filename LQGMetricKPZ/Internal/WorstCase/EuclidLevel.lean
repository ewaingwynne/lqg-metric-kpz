import LQGMetricKPZ.Internal.Tiling.Lem43
import LQGMetricKPZ.Internal.WorstCase.RealE
import LQGMetricKPZ.Internal.WorstCase.Classes

/-!
# Worst-case bound for the Euclidean dimension: the per-level estimate
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal.WC

open LQGMetric Finset
open scoped ENNReal

/-- the partition points `t_k = 1/(ξ(Q+2)) − ζ + kζ` -/
noncomputable def tE (ξ Q ζ : ℝ) (k : ℕ) : ℝ := 1 / (ξ * (Q + 2)) - ζ + k * ζ

/-- the count exponents `φ(t_k) + ζ` -/
noncomputable def eE (ξ Q ζ : ℝ) (k : ℕ) : ℝ := phi ξ Q (tE ξ Q ζ k) + ζ

/-- number of partition steps -/
noncomputable def KE (ξ Q ζ : ℝ) : ℕ := ⌈1 / (ξ * Q) / ζ⌉₊

lemma tE_succ (ξ Q ζ : ℝ) (k : ℕ) : tE ξ Q ζ (k + 1) = tE ξ Q ζ k + ζ := by
  unfold tE; push_cast; ring

/-- the good event of Step 1 for `(1.15)` at the parameter `ζ`, for a continuous metric `d` -/
def GoodE (d : ContMetric) (ξ Q ζ : ℝ) : Prop :=
  ∃ m₁ : ℕ, ∀ m ≥ m₁, Internal.largeTiles d m (tE ξ Q ζ 0) = ∅ ∧
    ∀ k ≤ KE ξ Q ζ, tE ξ Q ζ k < 1 / (ξ * Q) →
      ((Internal.largeTiles d m (tE ξ Q ζ k)).card : ℝ) ≤ (2 : ℝ) ^ (eE ξ Q ζ k * m)

/-- **Per-level worst-case bound** (S2 F1′ and F3 repair) for `(1.15)`. -/
theorem level_bound_e {ξ Q ℓ x ζ τ : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (hx0 : 0 ≤ x) (hx2 : x ≤ 2)
    (_hℓ : 0 ≤ ℓ) (hζ : 0 < ζ) (hζ2 : ζ < 1 / (ξ * (Q + 2))) (hτ : 0 < τ)
    (hτQ : τ + ζ < 1 / (ξ * Q)) (hxτ : ℓ < x * τ) (hfτ : phi ξ Q τ = ℓ)
    (hδ : ζ * (2 + 1 / (2 * ξ ^ 2 * τ ^ 2) + 1 + x) ≤ (x * τ - ℓ) / 2)
    (d : ContMetric) {m : ℕ} (hm : 1 ≤ m)
    (h0 : Internal.largeTiles d m (tE ξ Q ζ 0) = ∅)
    (hk : ∀ k ≤ KE ξ Q ζ, tE ξ Q ζ k < 1 / (ξ * Q) →
      ((Internal.largeTiles d m (tE ξ Q ζ k)).card : ℝ) ≤ (2 : ℝ) ^ (eE ξ Q ζ k * m))
    (T : Finset Internal.DSq) (hT : ∀ q ∈ T, q ∈ Internal.tilingOf d m)
    (hcard : (T.card : ℝ) ≤ (2 : ℝ) ^ (ℓ * (m + 1))) :
    ∑ q ∈ T, ENNReal.ofReal q.side ^ x ≤
      ENNReal.ofReal (((KE ξ Q ζ : ℝ) + (2 : ℝ) ^ ℓ) * (2 : ℝ) ^ (-(((x * τ - ℓ) / 2) * m))) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set δ : ℝ := (x * τ - ℓ) / 2 with hδdef
  have hδ0 : 0 < δ := by rw [hδdef]; linarith
  have ht0 : 0 < tE ξ Q ζ 0 := by
    unfold tE
    simp only [Nat.cast_zero, zero_mul, add_zero]
    linarith
  have htpos : ∀ k, 0 < tE ξ Q ζ k := by
    intro k
    have : tE ξ Q ζ 0 ≤ tE ξ Q ζ k := by
      unfold tE; nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hζ.le]
    linarith
  have hKσ : τ ≤ tE ξ Q ζ (KE ξ Q ζ) := by
    unfold tE KE
    have h1 : 1 / (ξ * Q) / ζ ≤ ⌈1 / (ξ * Q) / ζ⌉₊ := Nat.le_ceil _
    have h2 : 1 / (ξ * Q) ≤ (⌈1 / (ξ * Q) / ζ⌉₊ : ℝ) * ζ := by
      rwa [div_le_iff₀ hζ] at h1
    have : 0 < 1 / (ξ * (Q + 2)) - ζ + ζ := by rw [sub_add_cancel]; positivity
    nlinarith
  have hmain := sum_le_classes T (fun q => ENNReal.ofReal q.side) (tE ξ Q ζ) (m : ℝ) τ x
    ((2 : ℝ) ^ (ℓ * (m + 1))) (eE ξ Q ζ) (KE ξ Q ζ) hmR hx0 hKσ
    (by
      intro q hq
      by_contra hcon
      rw [not_le, ENNReal.ofReal_lt_ofReal_iff q.side_pos] at hcon
      have : q ∈ Internal.largeTiles d m (tE ξ Q ζ 0) := Internal.mem_largeTiles.2 ⟨hT q hq, hcon⟩
      rw [h0] at this
      exact absurd this (Finset.notMem_empty _))
    (by
      intro k hk1 hkK hsk
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at hsk
      have hsj := tE_succ ξ Q ζ j
      refine le_trans ?_ (hk (j + 1) hkK (by linarith))
      exact_mod_cast Finset.card_le_card (fun q hq => by
        simp only [Finset.mem_filter] at hq
        refine Internal.mem_largeTiles.2 ⟨hT q hq.1, ?_⟩
        have := hq.2
        rwa [ENNReal.ofReal_lt_ofReal_iff q.side_pos] at this))
    hcard
  refine hmain.trans ?_
  set c : ℝ := (2 : ℝ) ^ (-(δ * m)) with hc
  have hc0 : 0 < c := by positivity
  have hterm : ∀ k ∈ (Icc 1 (KE ξ Q ζ)).filter (fun k => tE ξ Q ζ (k - 1) < τ),
      ENNReal.ofReal ((2 : ℝ) ^ (eE ξ Q ζ k * m) * (2 : ℝ) ^ (-(x * tE ξ Q ζ (k - 1) * m))) ≤
        ENNReal.ofReal c := by
    intro k hk'
    rw [Finset.mem_filter, Finset.mem_Icc] at hk'
    obtain ⟨⟨hk1, hkK⟩, hsk⟩ := hk'
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hsk
    have hsj := tE_succ ξ Q ζ j
    simp only [Nat.add_sub_cancel]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.rpow_add (by norm_num), hc]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hmono := phi_mono (ξ := ξ) (Q := Q) (x := x) hξ hQ hx2 (htpos (j + 1))
      (by linarith : tE ξ Q ζ (j + 1) ≤ τ + ζ) hτQ
    have hlip := phi_lip (ξ := ξ) (Q := Q) (x := x) (σ := τ) (ζ := ζ) hξ hx0 hτ hζ.le
    have hE : eE ξ Q ζ (j + 1) - x * tE ξ Q ζ j ≤ -δ := by
      unfold eE
      rw [hsj] at hmono ⊢
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hE hmR.le]
  have hlast : ENNReal.ofReal ((2 : ℝ) ^ (ℓ * (m + 1)) * (2 : ℝ) ^ (-(x * τ * m))) ≤
      ENNReal.ofReal ((2 : ℝ) ^ ℓ * c) := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.rpow_add (by norm_num), hc, ← Real.rpow_add (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    nlinarith
  calc _ ≤ ∑ k ∈ (Icc 1 (KE ξ Q ζ)).filter (fun k => tE ξ Q ζ (k - 1) < τ), ENNReal.ofReal c +
        ENNReal.ofReal ((2 : ℝ) ^ ℓ * c) := add_le_add (Finset.sum_le_sum hterm) hlast
    _ ≤ ENNReal.ofReal (((KE ξ Q ζ : ℝ)) * c) + ENNReal.ofReal ((2 : ℝ) ^ ℓ * c) := by
        refine add_le_add ?_ le_rfl
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_natCast]
        gcongr
        exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
    _ = ENNReal.ofReal (((KE ξ Q ζ : ℝ) + (2 : ℝ) ^ ℓ) * c) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

end LQGMetricKPZ.Internal.WC
