import LQGMetric.Statement.LQGMetric
import LQGMetricKPZ.Internal.WorstCase.RealQ
import LQGMetricKPZ.Internal.KPZ.LowerReal

/-!
# Real arithmetic for the final assembly (Theorems 1.4, 1.5, Corollaries 1.6, 1.7)

With `d = dim_H X ∈ [0, 2]`, `r = √(Q² − 2d)` and `α* = Q − r` we show `0 ≤ α* ≤ γ`,
`d − α*²/2 = r α*`, `kpzF γ (α*/ξ) = d`, and that a number `s ∈ [α*/ξ, d_γ]` with `kpzF γ s ≤ d`
equals `α*/ξ`.  At `d = 2` one gets `α* = γ`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal.Final

open LQGMetric

/-- The radical `r = √(Q² − 2d)`. -/
noncomputable def radQ (γ d : ℝ) : ℝ := Real.sqrt (Q γ ^ 2 - 2 * d)

theorem radQ_sq {γ d : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) (hd : d ≤ 2) :
    radQ γ d ^ 2 = Q γ ^ 2 - 2 * d := by
  have := WC.Q_gt_two hγ0 hγ2
  unfold radQ
  exact Real.sq_sqrt (by nlinarith)

theorem radQ_pos {γ d : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) (hd : d ≤ 2) : 0 < radQ γ d := by
  have := WC.Q_gt_two hγ0 hγ2
  unfold radQ
  exact Real.sqrt_pos.2 (by nlinarith)

theorem radQ_le_Q {γ d : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) (hd0 : 0 ≤ d) (hd : d ≤ 2) :
    radQ γ d ≤ Q γ := by
  have := WC.Q_gt_two hγ0 hγ2
  have h1 := radQ_sq hγ0 hγ2 hd
  have h2 := radQ_pos hγ0 hγ2 hd
  nlinarith

theorem Q_sub_gamma_le_radQ {γ d : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) (hd : d ≤ 2) :
    Q γ - γ ≤ radQ γ d := by
  have hQ := WC.Q_gt_two hγ0 hγ2
  have h1 := radQ_sq hγ0 hγ2 hd
  have h2 := radQ_pos hγ0 hγ2 hd
  have key : (Q γ - γ) ^ 2 = Q γ ^ 2 - 4 := by
    unfold Q; field_simp; ring
  have hpos : 0 < Q γ - γ := by
    have : Q γ - γ = (4 - γ ^ 2) / (2 * γ) := by unfold Q; field_simp; ring
    rw [this]; apply div_pos (by nlinarith) (by positivity)
  apply le_of_sq_le_sq _ h2.le
  rw [key, h1]; nlinarith

/-- `α* = Q − r`. -/
noncomputable def alphaStar (γ d : ℝ) : ℝ := Q γ - radQ γ d

theorem alphaStar_nonneg {γ d : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) (hd0 : 0 ≤ d) (hd : d ≤ 2) :
    0 ≤ alphaStar γ d := sub_nonneg.2 (radQ_le_Q hγ0 hγ2 hd0 hd)

theorem alphaStar_le {γ d : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) (hd : d ≤ 2) :
    alphaStar γ d ≤ γ := by
  have := Q_sub_gamma_le_radQ hγ0 hγ2 hd
  unfold alphaStar; linarith

theorem alphaStar_mem {γ d : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) (hd0 : 0 ≤ d) (hd : d ≤ 2) :
    alphaStar γ d ∈ Set.Icc (-2 : ℝ) 2 :=
  ⟨by linarith [alphaStar_nonneg hγ0 hγ2 hd0 hd], by linarith [alphaStar_le hγ0 hγ2 hd]⟩

theorem sub_sq_eq {γ d : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) (hd : d ≤ 2) :
    d - alphaStar γ d ^ 2 / 2 = radQ γ d * alphaStar γ d := by
  have h1 := radQ_sq hγ0 hγ2 hd
  unfold alphaStar
  nlinarith

theorem sub_sq_nonneg {γ d : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) (hd0 : 0 ≤ d) (hd : d ≤ 2) :
    0 ≤ d - alphaStar γ d ^ 2 / 2 := by
  rw [sub_sq_eq hγ0 hγ2 hd]
  exact mul_nonneg (radQ_pos hγ0 hγ2 hd).le (alphaStar_nonneg hγ0 hγ2 hd0 hd)

/-- the value `(ξ (Q − α*))⁻¹ (d − α*²/2) = α*/ξ`. -/
theorem value_eq {γ d : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) (hd0 : 0 ≤ d) (hd : d ≤ 2) :
    (xiGamma γ * (Q γ - alphaStar γ d))⁻¹ * max (d - alphaStar γ d ^ 2 / 2) 0 =
      alphaStar γ d / xiGamma γ := by
  have hξ : 0 < xiGamma γ := Base.xiGamma_pos hγ0
  have hr := radQ_pos hγ0 hγ2 hd
  have hsub : Q γ - alphaStar γ d = radQ γ d := by unfold alphaStar; ring
  rw [hsub]
  rw [max_eq_left (sub_sq_nonneg hγ0 hγ2 hd0 hd), sub_sq_eq hγ0 hγ2 hd]
  field_simp

/-- `kpzF γ (α*/ξ) = d`. -/
theorem kpzF_alphaStar {γ d : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) (hd : d ≤ 2) :
    kpzF γ (alphaStar γ d / xiGamma γ) = d := by
  have hξ : 0 < xiGamma γ := Base.xiGamma_pos hγ0
  have h1 := radQ_sq hγ0 hγ2 hd
  unfold kpzF alphaStar
  field_simp
  nlinarith

/-- A number `s ∈ [α*/ξ, d_γ]` with `kpzF γ s ≤ d` equals `α*/ξ`. -/
theorem eq_of_kpzF_le {γ d s : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) (hd0 : 0 ≤ d) (hd : d ≤ 2)
    (hs1 : alphaStar γ d / xiGamma γ ≤ s) (hs2 : s ≤ dGamma γ) (hF : kpzF γ s ≤ d) :
    s = alphaStar γ d / xiGamma γ := by
  have hξ : 0 < xiGamma γ := Base.xiGamma_pos hγ0
  have hQ := WC.Q_gt_two hγ0 hγ2
  have hdG : 0 < dGamma γ := DG.dGamma_pos γ
  have hξd : xiGamma γ * dGamma γ = γ := by
    unfold xiGamma; field_simp
  have hF0 := kpzF_alphaStar hγ0 hγ2 hd
  have hα := alphaStar_le hγ0 hγ2 hd
  set u := alphaStar γ d / xiGamma γ with hu
  have huξ : xiGamma γ * u = alphaStar γ d := by rw [hu]; field_simp
  have hsξ : xiGamma γ * s ≤ γ := by nlinarith
  have hfac : kpzF γ s - kpzF γ u =
      xiGamma γ * (s - u) * (Q γ - xiGamma γ * (s + u) / 2) := by unfold kpzF; ring
  have hpos : 0 < Q γ - xiGamma γ * (s + u) / 2 := by nlinarith
  by_contra hne
  have hlt : u < s := lt_of_le_of_ne hs1 (Ne.symm hne)
  have : 0 < xiGamma γ * (s - u) * (Q γ - xiGamma γ * (s + u) / 2) :=
    mul_pos (mul_pos hξ (sub_pos.2 hlt)) hpos
  linarith

/-- At `d = 2` the exponent `α*` is `γ`. -/
theorem alphaStar_two {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) : alphaStar γ 2 = γ := by
  have hQ := WC.Q_gt_two hγ0 hγ2
  have h1 := radQ_sq hγ0 hγ2 (le_refl (2 : ℝ))
  have h2 := radQ_pos hγ0 hγ2 (le_refl (2 : ℝ))
  have hpos : 0 < Q γ - γ := by
    have : Q γ - γ = (4 - γ ^ 2) / (2 * γ) := by unfold Q; field_simp; ring
    rw [this]; apply div_pos (by nlinarith) (by positivity)
  have key : (Q γ - γ) ^ 2 = Q γ ^ 2 - 4 := by
    unfold Q; field_simp; ring
  have : radQ γ 2 = Q γ - γ := by
    refine (sq_eq_sq₀ h2.le hpos.le).1 ?_
    rw [h1, key]; ring
  unfold alphaStar; rw [this]; ring

/-- `γ / ξ = d_γ`. -/
theorem gamma_div_xi {γ : ℝ} (hγ0 : 0 < γ) : γ / xiGamma γ = dGamma γ := by
  have hdG : 0 < dGamma γ := DG.dGamma_pos γ
  unfold xiGamma; field_simp

end LQGMetricKPZ.Internal.Final
