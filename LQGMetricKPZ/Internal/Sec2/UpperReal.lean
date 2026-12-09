import LQGMetricKPZ.Internal.Sec2.Lem22
import LQGMetricKPZ.Internal.Cor.Params

/-!
# Upper bound of Theorem 1.5: the real-analysis bookkeeping

* `thickUpperBound_lt`: the target value `(ξ(Q-α))⁻¹ max(d - α²/2, 0)` is `< 4 d_γ/γ²` for `d ≤ 2`,
  `α ≤ 2` (the extremal case of S1 P1 closes: `4 d_γ/γ² - (2-α²/2)/(ξ(Q-α)) ∝ (αγ-4)²`).
* `exists_upper_params`: for every `λ` above the target value there are `ζ = 1/(k+1)` (small, so that
  `M_{α,ζ} < Q`, `0 ∉ [m,M]` for `α ≠ 0`, `ζ² < 1/2`), rationals `ℓ ∈ (0, λ)` and `x > d`, and a
  tail exponent `ν` with `x < ξ(Q - M_{α,ζ}) ℓ + ν` (S1 P1, P6b, step 1 and step 11).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal

open LQGMetric Filter Topology

theorem Q_gt_two_upper {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) : 2 < Q γ := by
  unfold Q
  have : 0 < (2 - γ) ^ 2 / (2 * γ) := by
    apply div_pos _ (by positivity); nlinarith
  have e : 2 / γ + γ / 2 - 2 = (2 - γ) ^ 2 / (2 * γ) := by field_simp; ring
  linarith

/-- the target value of the upper bound is below `4 d_γ/γ²` -/
theorem thickUpperBound_lt {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {α d : ℝ} (hα : α ≤ 2)
    (hd : d ≤ 2) :
    (xiGamma γ * (Q γ - α))⁻¹ * max (d - α ^ 2 / 2) 0 < 4 * dGamma γ / γ ^ 2 := by
  have hdG : 2 < dGamma γ := Cor.two_lt_dGamma hγ0 hγ2
  have hQ : 2 < Q γ := Q_gt_two_upper hγ0 hγ2
  have ha : 0 < Q γ - α := by linarith
  have hξ : 0 < xiGamma γ := DG.xiGamma_pos hγ0
  have hB : 0 < 4 * dGamma γ / γ ^ 2 := by positivity
  rcases le_or_gt (d - α ^ 2 / 2) 0 with ht | ht
  · rw [max_eq_right ht, mul_zero]; exact hB
  · rw [max_eq_left ht.le, ← div_eq_inv_mul, div_lt_iff₀ (by positivity)]
    have e1 : 4 * dGamma γ / γ ^ 2 * (xiGamma γ * (Q γ - α)) = 4 * (Q γ - α) / γ := by
      unfold xiGamma; field_simp
    rw [e1]
    have e2 : 4 * (Q γ - α) / γ - (2 - α ^ 2 / 2) = (α * γ - 4) ^ 2 / (2 * γ ^ 2) := by
      unfold Q; field_simp; ring
    have hag : α * γ < 4 := by nlinarith
    have : 0 < (α * γ - 4) ^ 2 / (2 * γ ^ 2) := by
      apply div_pos _ (by positivity)
      have : α * γ - 4 < 0 := by linarith
      nlinarith
    linarith

theorem exists_upper_params {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {α d lam : ℝ} (hα : α ≤ 2)
    (hV : (xiGamma γ * (Q γ - α))⁻¹ * max (d - α ^ 2 / 2) 0 < lam) :
    ∃ (k : ℕ) (ℓ x : ℚ) (ν : ℝ), 0 < (ℓ : ℝ) ∧ (ℓ : ℝ) < lam ∧ d < x ∧
      (1 / ((k : ℝ) + 1)) ^ 2 < 1 / 2 ∧
      (ν = 0 ∨ (0 < mLo α (1 / ((k : ℝ) + 1)) ∧ ν ≤ mLo α (1 / ((k : ℝ) + 1)) ^ 2 / 2) ∨
        (mHi α (1 / ((k : ℝ) + 1)) < 0 ∧ ν ≤ mHi α (1 / ((k : ℝ) + 1)) ^ 2 / 2)) ∧
      (x : ℝ) < xiGamma γ * (Q γ - mHi α (1 / ((k : ℝ) + 1))) * ℓ + ν := by
  have hQ : 2 < Q γ := Q_gt_two_upper hγ0 hγ2
  have hξ : 0 < xiGamma γ := DG.xiGamma_pos hγ0
  have ha0 : 0 < xiGamma γ * (Q γ - α) := mul_pos hξ (by linarith)
  set a₀ := xiGamma γ * (Q γ - α) with ha₀
  set V := a₀⁻¹ * max (d - α ^ 2 / 2) 0 with hVdef
  have hV0 : 0 ≤ V := by positivity
  set l₁ := (V + lam) / 2 with hl₁
  have hl₁0 : 0 < l₁ := by rw [hl₁]; linarith
  have hVl₁ : V < l₁ := by rw [hl₁]; linarith
  have hl₁lam : l₁ < lam := by rw [hl₁]; linarith
  have ht₀ : d < a₀ * l₁ + α ^ 2 / 2 := by
    have h1 : a₀ * V = max (d - α ^ 2 / 2) 0 := by
      rw [hVdef, ← mul_assoc, mul_inv_cancel₀ ha0.ne', one_mul]
    have h2 : a₀ * V < a₀ * l₁ := mul_lt_mul_of_pos_left hVl₁ ha0
    have h3 := le_max_left (d - α ^ 2 / 2) 0
    linarith
  -- the exponent `ν(ζ)`
  set νf : ℝ → ℝ := fun ζ => if α = 0 then 0 else min (mLo α ζ ^ 2) (mHi α ζ ^ 2) / 2 with hνf
  have hνlim : Tendsto νf (𝓝 0) (𝓝 (α ^ 2 / 2)) := by
    by_cases hα0 : α = 0
    · subst hα0
      simp only [hνf, ite_true]
      simp
    · simp only [hνf, hα0, ite_false]
      have := (((tendsto_mLo α).pow 2).min ((tendsto_mHi α).pow 2)).div_const 2
      simpa using this
  set F : ℝ → ℝ := fun ζ => xiGamma γ * (Q γ - mHi α ζ) * l₁ + νf ζ with hF
  have hFlim : Tendsto F (𝓝 0) (𝓝 (a₀ * l₁ + α ^ 2 / 2)) := by
    have h1 : Tendsto (fun ζ => xiGamma γ * (Q γ - mHi α ζ) * l₁) (𝓝 0)
        (𝓝 (xiGamma γ * (Q γ - α) * l₁)) :=
      (((tendsto_mHi α).const_sub (Q γ)).const_mul (xiGamma γ)).mul_const l₁
    exact h1.add hνlim
  have e1 : ∀ᶠ ζ : ℝ in 𝓝 0, d < F ζ := hFlim.eventually (lt_mem_nhds ht₀)
  have e2 : ∀ᶠ ζ : ℝ in 𝓝 0, mHi α ζ < Q γ :=
    (tendsto_mHi α).eventually (gt_mem_nhds (by linarith))
  have e3 : ∀ᶠ ζ : ℝ in 𝓝 0, 0 < α → 0 < mLo α ζ := by
    by_cases hp : 0 < α
    · filter_upwards [(tendsto_mLo α).eventually (lt_mem_nhds hp)] with ζ hζ _ using hζ
    · exact Eventually.of_forall fun ζ h => absurd h hp
  have e4 : ∀ᶠ ζ : ℝ in 𝓝 0, α < 0 → mHi α ζ < 0 := by
    by_cases hp : α < 0
    · filter_upwards [(tendsto_mHi α).eventually (gt_mem_nhds hp)] with ζ hζ _ using hζ
    · exact Eventually.of_forall fun ζ h => absurd h hp
  have e5 : ∀ᶠ ζ : ℝ in 𝓝 0, ζ ^ 2 < 1 / 2 := by
    have : Continuous fun ζ : ℝ => ζ ^ 2 := by fun_prop
    exact (this.tendsto 0).eventually (gt_mem_nhds (by norm_num))
  have hk : ∀ᶠ k : ℕ in atTop, (1 / ((k : ℝ) + 1)) ∈ {ζ : ℝ | d < F ζ ∧ mHi α ζ < Q γ ∧
      (0 < α → 0 < mLo α ζ) ∧ (α < 0 → mHi α ζ < 0) ∧ ζ ^ 2 < 1 / 2} :=
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) (by
      filter_upwards [e1, e2, e3, e4, e5] with ζ a b c d' e using ⟨a, b, c, d', e⟩)
  obtain ⟨k, hk1, hk2, hk3, hk4, hk5⟩ := hk.exists
  set ζ : ℝ := 1 / ((k : ℝ) + 1) with hζ
  obtain ⟨x, hx1, hx2⟩ := exists_rat_btwn hk1
  obtain ⟨ℓ, hℓ1, hℓ2⟩ := exists_rat_btwn hl₁lam
  have hℓ1' : l₁ < ℓ := hℓ1
  refine ⟨k, ℓ, x, νf ζ, by linarith, hℓ2, hx1, hk5, ?_, ?_⟩
  · by_cases hα0 : α = 0
    · left; simp [hνf, hα0]
    · right
      simp only [hνf, hα0, ite_false]
      rcases lt_or_gt_of_ne hα0 with hneg | hpos
      · right; exact ⟨hk4 hneg, by
          have := min_le_right (mLo α ζ ^ 2) (mHi α ζ ^ 2)
          linarith⟩
      · left; exact ⟨hk3 hpos, by
          have := min_le_left (mLo α ζ ^ 2) (mHi α ζ ^ 2)
          linarith⟩
  · have hpos : 0 < xiGamma γ * (Q γ - mHi α ζ) := mul_pos hξ (by linarith)
    have : xiGamma γ * (Q γ - mHi α ζ) * l₁ ≤ xiGamma γ * (Q γ - mHi α ζ) * ℓ :=
      mul_le_mul_of_nonneg_left hℓ1'.le hpos.le
    have h2 : (x : ℝ) < F ζ := hx2
    simp only [hF] at h2
    linarith

end LQGMetricKPZ.Internal
