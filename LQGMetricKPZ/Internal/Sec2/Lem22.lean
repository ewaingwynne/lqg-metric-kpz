import LQGMetricKPZ.Internal.Sec2.Lem21

/-!
# Lemma 2.2 (`lem:2.2`) and the constants (2.3)

`mLo α ζ = (1-ζ²)(α-ζ) - 3√10 ζ` and `mHi α ζ = (1-ζ²)(α+ζ) + 3√10 ζ` are the constants
`m_{α,ζ}` and `M_{α,ζ}`.  On the almost sure event of Lemma 2.3 (with `ρ = ζ²`, supplied as the
hypothesis `hL`) the circle averages at a point within `2r` of a point of `X^{α,ζ}` (here the
block `thickBlock` of Lemma 2.1) satisfy `m ≤ H(r,z)/log r⁻¹ ≤ M` for all small `r`.  The statement is
deterministic given `hL` (S1 §5.3, P4, P6).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal

open LQGMetric Set Filter Topology

/-- `m_{α,ζ}` of (2.3) -/
noncomputable def mLo (α ζ : ℝ) : ℝ := (1 - ζ ^ 2) * (α - ζ) - 3 * Real.sqrt 10 * ζ

/-- `M_{α,ζ}` of (2.3) -/
noncomputable def mHi (α ζ : ℝ) : ℝ := (1 - ζ ^ 2) * (α + ζ) + 3 * Real.sqrt 10 * ζ

theorem tendsto_mLo (α : ℝ) : Tendsto (fun ζ : ℝ => mLo α ζ) (𝓝 0) (𝓝 α) := by
  have : Continuous fun ζ : ℝ => mLo α ζ := by unfold mLo; fun_prop
  simpa [mLo] using this.tendsto 0

theorem tendsto_mHi (α : ℝ) : Tendsto (fun ζ : ℝ => mHi α ζ) (𝓝 0) (𝓝 α) := by
  have : Continuous fun ζ : ℝ => mHi α ζ := by unfold mHi; fun_prop
  simpa [mHi] using this.tendsto 0

/-- The conclusion of Lemma 2.3 for `ρ = ζ²`, in the form consumed by Lemma 2.2. -/
def Lem23Event (H : ℝ → ℂ → ℝ) (ζ : ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ → ∀ z w : ℂ,
    ‖z‖ ≤ R → ‖w‖ ≤ R → ‖z - w‖ ≤ 2 * r →
      |H r w - H (r ^ (1 - ζ ^ 2)) z| ≤ 3 * Real.sqrt (10 * ζ ^ 2) * Real.log r⁻¹

/-- **Lemma 2.2.** -/
theorem lem22 {H : ℝ → ℂ → ℝ} {α ζ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hL : Lem23Event H ζ)
    (X : Set ℂ) (n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ r : ℝ, 0 < r → r < δ → ∀ zc ∈ thickBlock H α ζ n X, ∀ z : ℂ,
      ‖z - zc‖ ≤ 2 * r →
        mLo α ζ * Real.log r⁻¹ ≤ H r z ∧ H r z ≤ mHi α ζ * Real.log r⁻¹ := by
  obtain ⟨δ₂, hδ₂, hδ⟩ := hL ((n : ℝ) + 1) (by positivity)
  have hq : 0 < 1 - ζ ^ 2 := by nlinarith
  set δ₁ : ℝ := ((1 : ℝ) / ((n : ℝ) + 1)) ^ (1 / (1 - ζ ^ 2)) with hδ₁
  have hδ₁0 : 0 < δ₁ := by positivity
  refine ⟨min (min δ₂ δ₁) (1 / 2), lt_min (lt_min hδ₂ hδ₁0) (by norm_num),
    lt_of_le_of_lt (min_le_right _ _) (by norm_num), fun r hr hrδ zc hzc z hz => ?_⟩
  have hr₂ : r < δ₂ := lt_of_lt_of_le hrδ ((min_le_left _ _).trans (min_le_left _ _))
  have hr₁ : r < δ₁ := lt_of_lt_of_le hrδ ((min_le_left _ _).trans (min_le_right _ _))
  have hr12 : r < 1 / 2 := lt_of_lt_of_le hrδ (min_le_right _ _)
  obtain ⟨hzcX, hzcn, hzcH⟩ := hzc
  have hzn : ‖z‖ ≤ (n : ℝ) + 1 := by
    calc ‖z‖ = ‖(z - zc) + zc‖ := by ring_nf
      _ ≤ ‖z - zc‖ + ‖zc‖ := norm_add_le _ _
      _ ≤ 2 * r + n := by linarith
      _ ≤ n + 1 := by linarith
  have hzcn' : ‖zc‖ ≤ (n : ℝ) + 1 := by linarith
  have hsub : ‖zc - z‖ ≤ 2 * r := by rwa [norm_sub_rev]
  have hmain := hδ r hr hr₂ zc z hzcn' hzn hsub
  set r' : ℝ := r ^ (1 - ζ ^ 2) with hr'
  have hr'0 : 0 < r' := Real.rpow_pos_of_pos hr _
  have hr1 : r < 1 := by linarith
  have hr'le : r' ≤ 1 / ((n : ℝ) + 1) := by
    have : r ^ (1 - ζ ^ 2) < δ₁ ^ (1 - ζ ^ 2) := Real.rpow_lt_rpow hr.le hr₁ hq
    have h2 : δ₁ ^ (1 - ζ ^ 2) = 1 / ((n : ℝ) + 1) := by
      rw [hδ₁, ← Real.rpow_mul (by positivity), one_div_mul_cancel hq.ne', Real.rpow_one]
    linarith
  have hL0 : 0 < Real.log r⁻¹ := by
    rw [Real.log_inv]; exact neg_pos.2 (Real.log_neg hr hr1)
  have hL' : Real.log r'⁻¹ = (1 - ζ ^ 2) * Real.log r⁻¹ := by
    rw [Real.log_inv, Real.log_inv, hr', Real.log_rpow hr]; ring
  have hL'0 : 0 < Real.log r'⁻¹ := by rw [hL']; positivity
  obtain ⟨hlo, hhi⟩ := hzcH r' hr'0 hr'le
  rw [le_div_iff₀ hL'0] at hlo
  rw [div_le_iff₀ hL'0] at hhi
  rw [hL'] at hlo hhi
  have hs : Real.sqrt (10 * ζ ^ 2) = Real.sqrt 10 * ζ := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hζ0.le]
  rw [hs] at hmain
  obtain ⟨h1, h2⟩ := abs_le.1 hmain
  unfold mLo mHi
  constructor <;> nlinarith

end LQGMetricKPZ.Internal
