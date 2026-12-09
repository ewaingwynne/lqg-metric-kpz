import LQGMetricKPZ.Internal.WorstCase.TileCover
import LQGMetricKPZ.Internal.WorstCase.EuclidLevel

/-!
# Worst-case bound for the Euclidean dimension: the deterministic core
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal.WC

open LQGMetric MeasureTheory Set Finset
open scoped ENNReal

/-- **Deterministic core of `(1.15)`.** -/
theorem detE_core {ξ Q ℓ x ζ : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (hℓ : 0 < ℓ)
    (hℓ2 : ℓ < 2 / (ξ * Q)) (hx2 : x ≤ 2)
    (hxτ : ℓ < x * tau ξ Q ℓ) (hζ : 0 < ζ) (hζ2 : ζ < 1 / (ξ * (Q + 2)))
    (hτQ : tau ξ Q ℓ + ζ < 1 / (ξ * Q))
    (hδ : ζ * (2 + 1 / (2 * ξ ^ 2 * tau ξ Q ℓ ^ 2) + 1 + x) ≤ (x * tau ξ Q ℓ - ℓ) / 2)
    (d : ContMetric) (hd : d.IsLength) {X : Set ℂ} (hX : X ⊆ unitSq)
    (hdim : dimH (d.pt '' X) < ENNReal.ofReal ℓ) (hgood : GoodE d ξ Q ζ) :
    dimH X ≤ ENNReal.ofReal x := by
  have hτ := tau_pos hξ hQ hℓ.le hℓ2
  have hx0 : 0 < x := by
    by_contra h
    push Not at h
    nlinarith
  set τ := tau ξ Q ℓ with hτdef
  have hfτ : phi ξ Q τ = ℓ := phi_tau hξ hQ hℓ.le hℓ2
  obtain ⟨m₁, hm₁⟩ := tilingOf_covers d
  obtain ⟨mG, hmG⟩ := hgood
  set δ : ℝ := (x * τ - ℓ) / 2 with hδdef
  have hδ0 : 0 < δ := by rw [hδdef]; linarith
  refine dimH_le_of_tile_levels hx0 fun η hη => ?_
  set r : ℝ := (2 : ℝ) ^ (-δ) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  obtain ⟨N, hN⟩ := tail_small (M := (KE ξ Q ζ : ℝ) + (2 : ℝ) ^ ℓ) (by positivity) hr0 hr1 hη
  set m₀ : ℕ := max (max m₁ mG) (max N 1) with hm₀
  obtain ⟨T, hTt, hTe, hTcov, hTcard⟩ := exists_tile_cover hd hX hℓ hdim (m₀ := m₀)
    (fun m hm => hm₁ m (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm))
  refine ⟨T, hTcov, ?_⟩
  refine le_trans (ENNReal.tsum_le_tsum (g := fun m =>
    if m₀ ≤ m then ENNReal.ofReal (((KE ξ Q ζ : ℝ) + (2 : ℝ) ^ ℓ) * r ^ m) else 0) fun m => ?_) ?_
  · by_cases hm : m₀ ≤ m
    · simp only [hm, ↓reduceIte]
      have hm1 : 1 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
      have hm2 : mG ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
      obtain ⟨h0, hk⟩ := hmG m hm2
      have := level_bound_e (ξ := ξ) (Q := Q) (ℓ := ℓ) (x := x) (ζ := ζ) (τ := τ) hξ hQ hx0.le hx2
        hℓ.le hζ hζ2 hτ hτQ hxτ hfτ hδ d hm1 h0 hk (T m) (hTt m) (hTcard m)
      refine this.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 2; ring
    · simp only [hm, ↓reduceIte]; rw [hTe m (not_le.1 hm)]; simp
  · exact hN m₀ (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) le_rfl)

end LQGMetricKPZ.Internal.WC
