import LQGMetricKPZ.Internal.Sec2.Lem27
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.PSeries

/-!
# Lemma 2.6 (`lem:2.6`), almost sure lattice form

Lattice points `z = (a + i b)/(8n)`, `a, b ∈ ℤ`.  By Lemma 2.7 with `A = n^τ`, `s = 1/n`,
`p = 4/τ`, for each lattice point the lower bound for the annulus distance
`D_h(B̄_{3/(4n)}(z), ∂B_{3/(2n)}(z); B_{2/n}(z)) ≥ n^{-τ} n^{-ξQ} e^{ξ H(1/n, z)}` fails with
probability `≤ C n^{-4}`; there are `O(n²)` lattice points in a ball, so the failure probabilities
`O(n^{-2})` are summable, and Borel–Cantelli gives: almost surely, for every radius `R` there is
`N` such that the bound holds for all `n ≥ N` and all lattice points of norm `≤ R`.

(Deviation from the paper, recorded for the orchestrator: the lattice has spacing `1/(8n)` rather
than `1/n²` and the scale is chosen from the covering ball itself (see `Prop25Core`), so the circle
average continuity estimate (2.21) is not needed; the lattice union bound is polynomial either way.)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal

open LQGMetric LQGMetric.Blueprint Set Metric MeasureTheory Filter
open scoped ENNReal

/-- The lattice point `(a + i b)/(8n)`. -/
noncomputable def latticePt (n : ℕ) (a b : ℤ) : ℂ :=
  ⟨(a : ℝ) / (8 * (n : ℝ)), (b : ℝ) / (8 * (n : ℝ))⟩

/-- The lattice bound at scale `1/n`, centre `z`: with `A = n^τ`. -/
def LatBound (ξ Q τ : ℝ) (Dω : ContMetric) (Hω : ℝ → ℂ → ℝ) (n : ℕ) (z : ℂ) : Prop :=
  ENNReal.ofReal ((((n : ℝ) ^ τ)⁻¹) * ((1 / (n : ℝ)) ^ (ξ * Q) * Real.exp (ξ * Hω (1 / (n : ℝ)) z))) ≤
    DFGPS.setDistIn Dω (closedBall z (3 / 4 * (1 / (n : ℝ)))) (sphere z (3 / 2 * (1 / (n : ℝ))))
      (ball z (2 * (1 / (n : ℝ))))

theorem lem26_prob_summable {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {τ : ℝ} (hτ : 0 < τ) (R : ℕ) :
    ∃ n₁ : ℕ, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistC), IsNormalizedWPGFF h P → ∀ {H : ℝ → ℂ → Ω → ℝ},
      DFGPS.IsCircleAvgVersion h P H → ∃ c : ℝ, 0 ≤ c ∧ ∀ n : ℕ, n₁ ≤ n →
        P (⋃ ab ∈ (Finset.Icc (-(8 * (n : ℤ) * (R + 1))) (8 * (n : ℤ) * (R + 1))) ×ˢ
            (Finset.Icc (-(8 * (n : ℤ) * (R + 1))) (8 * (n : ℤ) * (R + 1))),
          {ω | ¬ LatBound (xiGamma γ) (Q γ) τ (D (h ω)) (fun ε z => H ε z ω) n
            (latticePt n ab.1 ab.2)}) ≤ ENNReal.ofReal (c / (n : ℝ) ^ 2) := by
  obtain ⟨C, A₀, H0⟩ := lem27 hγ0 hγ2 hD (p := 4 / τ) (by positivity)
  have hev : ∀ᶠ n : ℕ in atTop, A₀ < (n : ℝ) ^ τ :=
    (tendsto_rpow_atTop hτ |>.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop A₀
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hev
  refine ⟨max n₀ 1, fun {Ω} _ P _ h hh {H} hH => ⟨289 * ((R : ℝ) + 1) ^ 2 * |C|, by positivity, fun n hn => ?_⟩⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hn0 : n₀ ≤ n := (le_max_left _ _).trans hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hA := hn₀ n hn0
  -- one point
  have h1 : ∀ ab : ℤ × ℤ, P {ω | ¬ LatBound (xiGamma γ) (Q γ) τ (D (h ω)) (fun ε z => H ε z ω) n
      (latticePt n ab.1 ab.2)} ≤ ENNReal.ofReal (|C| / (n : ℝ) ^ 4) := by
    intro ab
    refine (H0 _ hA P h hh hH (1 / (n : ℝ)) (by positivity) (latticePt n ab.1 ab.2)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have : ((n : ℝ) ^ τ) ^ (-(4 / τ)) = ((n : ℝ) ^ 4)⁻¹ := by
      rw [← Real.rpow_mul hnpos.le, show τ * (-(4 / τ)) = -(4 : ℝ) by field_simp,
        Real.rpow_neg hnpos.le]
      norm_cast
    rw [this, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  set K : ℤ := 8 * (n : ℤ) * (R + 1) with hK
  set S := (Finset.Icc (-K) K) ×ˢ (Finset.Icc (-K) K) with hS
  have hcard : (S.card : ℝ) ≤ 289 * (n : ℝ) ^ 2 * ((R : ℝ) + 1) ^ 2 := by
    rw [hS, Finset.card_product, Int.card_Icc]
    have : ((K + 1 - -K).toNat : ℝ) = 16 * n * (R + 1) + 1 := by
      have hK0 : 0 ≤ K := by rw [hK]; positivity
      have h0 : 0 ≤ K + 1 - -K := by omega
      have : ((K + 1 - -K).toNat : ℤ) = K + 1 - -K := Int.toNat_of_nonneg h0
      have h2 : (((K + 1 - -K).toNat : ℤ) : ℝ) = ((K + 1 - -K : ℤ) : ℝ) := by rw [this]
      push_cast at h2 ⊢
      rw [h2, hK]; push_cast; ring
    rw [Nat.cast_mul, ← sq, this]
    have hR : (1 : ℝ) ≤ (R : ℝ) + 1 := by linarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ R)]
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have : 16 * (n : ℝ) * (R + 1) + 1 ≤ 17 * n * (R + 1) := by nlinarith
    calc (16 * (n : ℝ) * (R + 1) + 1) ^ 2 ≤ (17 * n * (R + 1)) ^ 2 := by
          gcongr
      _ = 289 * (n : ℝ) ^ 2 * ((R : ℝ) + 1) ^ 2 := by ring
  calc _ ≤ ∑ ab ∈ S, P {ω | ¬ LatBound (xiGamma γ) (Q γ) τ (D (h ω)) (fun ε z => H ε z ω) n
        (latticePt n ab.1 ab.2)} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _ab ∈ S, ENNReal.ofReal (|C| / (n : ℝ) ^ 4) := Finset.sum_le_sum fun ab _ => h1 ab
    _ = (S.card : ℝ≥0∞) * ENNReal.ofReal (|C| / (n : ℝ) ^ 4) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ENNReal.ofReal ((S.card : ℝ) * (|C| / (n : ℝ) ^ 4)) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        calc (S.card : ℝ) * (|C| / (n : ℝ) ^ 4)
            ≤ (289 * (n : ℝ) ^ 2 * ((R : ℝ) + 1) ^ 2) * (|C| / (n : ℝ) ^ 4) := by gcongr
          _ = 289 * ((R : ℝ) + 1) ^ 2 * |C| / (n : ℝ) ^ 2 := by field_simp

/-- **Lemma 2.6** (lattice form). -/
theorem lem26_ae {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {τ : ℝ} (hτ : 0 < τ) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P)
    {H : ℝ → ℂ → Ω → ℝ} (hH : DFGPS.IsCircleAvgVersion h P H) :
    ∀ᵐ ω ∂P, ∀ R : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ a b : ℤ, ‖latticePt n a b‖ ≤ R →
      LatBound (xiGamma γ) (Q γ) τ (D (h ω)) (fun ε z => H ε z ω) n (latticePt n a b) := by
  rw [ae_all_iff]
  intro R
  obtain ⟨n₁, hn₁⟩ := lem26_prob_summable hγ0 hγ2 hD hτ R
  obtain ⟨c, hc0, hc⟩ := hn₁ P h hh hH
  set s : ℕ → Set Ω := fun n => if n₁ ≤ n then (⋃ ab ∈ (Finset.Icc (-(8 * (n : ℤ) * (R + 1)))
      (8 * (n : ℤ) * (R + 1))) ×ˢ (Finset.Icc (-(8 * (n : ℤ) * (R + 1))) (8 * (n : ℤ) * (R + 1))),
      {ω | ¬ LatBound (xiGamma γ) (Q γ) τ (D (h ω)) (fun ε z => H ε z ω) n
        (latticePt n ab.1 ab.2)}) else ∅ with hs
  have hsum : ∑' n, P (s n) ≠ ∞ := by
    have hle : ∀ n, P (s n) ≤ ENNReal.ofReal (c / (n : ℝ) ^ 2) := by
      intro n
      by_cases hn : n₁ ≤ n
      · simp only [hs, hn, ite_true]; exact hc n hn
      · simp only [hs, hn, ite_false, measure_empty]; exact bot_le
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
    have hsm : Summable fun n : ℕ => c / (n : ℝ) ^ 2 := by
      have := (Real.summable_nat_pow_inv.2 (by norm_num : 1 < 2)).mul_left c
      simpa [div_eq_mul_inv] using this
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsm]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  obtain ⟨N, hN⟩ := eventually_atTop.1 hω
  refine ⟨max N (max n₁ 1), fun n hn a b hab => ?_⟩
  by_contra hcon
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hn1 : n₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn1' : (1 : ℝ) ≤ n := by
    have : 1 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    exact_mod_cast this
  apply hN n hnN
  simp only [hs, hn1, ite_true]
  have hnn : (0 : ℝ) < 8 * (n : ℝ) := by positivity
  have hre := Complex.abs_re_le_norm (latticePt n a b)
  have him := Complex.abs_im_le_norm (latticePt n a b)
  simp only [latticePt] at hre him
  rw [abs_div, abs_of_pos hnn, div_le_iff₀ hnn] at hre him
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have ha := abs_le.1 (hre.trans (mul_le_mul_of_nonneg_right hab hnn.le))
  have hb := abs_le.1 (him.trans (mul_le_mul_of_nonneg_right hab hnn.le))
  simp only [Set.mem_iUnion]
  refine ⟨(a, b), ?_, hcon⟩
  simp only [Finset.mem_product, Finset.mem_Icc]
  have key : ∀ x : ℤ, -((R : ℝ) * (8 * n)) ≤ (x : ℝ) → (x : ℝ) ≤ (R : ℝ) * (8 * n) →
      -(8 * (n : ℤ) * (R + 1)) ≤ x ∧ x ≤ 8 * (n : ℤ) * (R + 1) := by
    intro x h1 h2
    constructor
    · have : ((-(8 * (n : ℤ) * (R + 1)) : ℤ) : ℝ) ≤ (x : ℝ) := by push_cast; nlinarith
      exact_mod_cast this
    · have : (x : ℝ) ≤ ((8 * (n : ℤ) * (R + 1) : ℤ) : ℝ) := by push_cast; nlinarith
      exact_mod_cast this
  exact ⟨key a ha.1 ha.2, key b hb.1 hb.2⟩

end LQGMetricKPZ.Internal
