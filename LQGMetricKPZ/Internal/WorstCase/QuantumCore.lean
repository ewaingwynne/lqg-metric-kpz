import LQGMetricKPZ.Internal.WorstCase.QuantumLevel
import LQGMetricKPZ.Internal.WorstCase.Levels
import LQGMetricKPZ.Internal.WorstCase.DyadicCover

/-!
# Worst-case bound for the quantum dimension: the deterministic core
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal.WC

open LQGMetric MeasureTheory Set Finset
open scoped ENNReal

/-- `σ(x) = ξ(Q − √(4 − 2x))` -/
noncomputable def sigQ (γ x : ℝ) : ℝ := xiGamma γ * (Q γ - Real.sqrt (4 - 2 * x))

/-- **Deterministic core of `(1.14)`.** -/
theorem detQ_core {γ x ℓ ζ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) (hξ : 0 < xiGamma γ)
    (d : ContMetric) {X : Set ℂ} (hX : X ⊆ unitSq)
    (hx0 : 0 < x) (hxt : x < thr γ) (hxX : μH[x] X = 0)
    (hℓ1 : qb γ x < ℓ) (hζ : 0 < ζ) (hζ2 : ζ < xiGamma γ * (Q γ - 2))
    (hc1 : ζ ≤ xiGamma γ * Q γ - sigQ γ x)
    (hc2 : ζ ≤ xiGamma γ * (Q γ - ℓ * xiGamma γ) - sigQ γ x)
    (hc3 : ζ * (Q γ / xiGamma γ + 1 + ℓ) ≤ (ℓ * sigQ γ x - x) / 2)
    (hgood : GoodQ d (xiGamma γ) (Q γ) ζ) : dimH (d.pt '' X) ≤ ENNReal.ofReal ℓ := by
  set ξ := xiGamma γ with hξdef
  set σ := sigQ γ x with hσ
  have hp := Q_sub_sqrt_pos hγ0 hγ2 hx0.le
  have hσ0 : 0 ≤ σ := by rw [hσ, sigQ]; exact (mul_pos hξ hp).le
  have hℓ0 : 0 ≤ ℓ := (qb_nonneg hγ0 hγ2 hξ hx0.le).trans hℓ1.le
  have hℓpos : 0 < ℓ := lt_of_le_of_lt (qb_nonneg hγ0 hγ2 hξ hx0.le) hℓ1
  have hxσ : x < ℓ * σ := by
    have := hℓ1
    unfold qb at this
    rw [div_lt_iff₀ (mul_pos hξ hp)] at this
    rw [hσ, sigQ]; linarith
  have hfσ : 2 - aq ξ (Q γ) σ - ℓ * σ = x - ℓ * σ :=
    f_sigma (γ := γ) (ξ := ξ) (x := x) (ℓ := ℓ) hξ (by unfold thr at hxt; nlinarith [sq_nonneg γ])
  set δ : ℝ := (ℓ * σ - x) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  obtain ⟨n₁, hn₁⟩ := hgood
  refine dimH_le_of_levels d hℓpos fun η hη => ?_
  set r : ℝ := (2 : ℝ) ^ (-δ) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  obtain ⟨N, hN⟩ := tail_small (M := (KQ ξ (Q γ) ζ : ℝ) + 1) (by positivity) hr0 hr1 hη
  set n₀ : ℕ := max (max n₁ N) 1 with hn₀
  obtain ⟨T, hTsub, hTempty, hTcov, hTcard⟩ := exists_dyadic_cover hx0 hX hxX n₀
  refine ⟨T, hTcov, ?_⟩
  refine le_trans (ENNReal.tsum_le_tsum (g := fun n =>
    if n₀ ≤ n then ENNReal.ofReal (((KQ ξ (Q γ) ζ : ℝ) + 1) * r ^ n) else 0) fun n => ?_) ?_
  · by_cases hn : n₀ ≤ n
    · simp only [hn, ↓reduceIte]
      have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
      have hn2 : n₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
      obtain ⟨h0, hk⟩ := hn₁ n hn2
      have := level_bound_q (ξ := ξ) (Q := Q γ) (ℓ := ℓ) (x := x) (ζ := ζ) (σ := σ) hξ hℓ0 hζ hζ2
        hσ0 (by linarith) (by linarith) hc3 hxσ hfσ d hn1 h0 hk (T n) (hTsub n) (hTcard n)
      refine this.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 2; ring
    · simp only [hn, ↓reduceIte]; rw [hTempty n (not_le.1 hn)]; simp
  · exact hN n₀ (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) le_rfl)

end LQGMetricKPZ.Internal.WC
