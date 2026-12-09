import LQGMetricKPZ.Internal.Sec2.Lem24

/-!
# Upper bound of Theorem 1.5: the one-ball estimate (S1 F1, F2)

For a normalized whole-plane GFF, `ρ = 2s ≤ 1`, a centre `z` and an event `A` on which
`h_ρ(z) ≤ M log ρ⁻¹` and `λ (h_ρ(z) - h_1(z)) ≥ τ`, we bound
`E[1_A D_h(B_s(z); B_{2s}(z))^ℓ]`.

The repaired factorization (F1): the *increment* `X = h_ρ(z) - h_1(z)` (centred Gaussian of variance
exactly `log ρ⁻¹`) is independent of `e^{-ξ h_ρ(z)} D_h(B_s(z); B_ρ(z))` (base
`indepFun_internalDiam`, reference radius `1`), and Lemma 2.4 bounds the moment of the latter.
The Gaussian tail enters through the Chernoff bound `1_A ≤ e^{λ X - τ}`, with
`E[e^{λ X}] = e^{λ² log ρ⁻¹ / 2}`.  The normalization `h_1(0) = 0` is not used (F2).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal

open LQGMetric LQGMetric.Blueprint MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- **One-ball estimate.** -/
theorem ball_bound {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {ℓ : ℝ} (hℓ0 : 0 < ℓ) (hℓ : ℓ < 4 * dGamma γ / γ ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (h : Ω → DistC), IsNormalizedWPGFF h P →
      ∀ s : ℝ, 0 < s → 2 * s ≤ 1 → ∀ z : ℂ, ∀ (A : Set Ω) (M lam τ : ℝ),
        (∀ ω ∈ A, circleAvg (h ω) (2 * s) z ≤ M * Real.log (2 * s)⁻¹ ∧
          τ ≤ lam * (circleAvg (h ω) (2 * s) z - circleAvg (h ω) 1 z)) →
        ∫⁻ ω, A.indicator (fun ω => internalDiam (D (h ω)) (Metric.ball z s)
            (Metric.ball z (2 * s)) ^ ℓ) ω ∂P ≤
          ENNReal.ofReal (C * s ^ (xiGamma γ * Q γ * ℓ) *
            Real.exp (ℓ * xiGamma γ * M * Real.log (2 * s)⁻¹ +
              lam ^ 2 * Real.log (2 * s)⁻¹ / 2 - τ)) := by
  obtain ⟨C, hC0, hC⟩ := lem_2_4 hγ0 hγ2 hD hℓ0 hℓ
  refine ⟨C, hC0, ?_⟩
  intro Ω _ P _ h hh s hs hs1 z A M lam τ hA
  set ξ := xiGamma γ with hξ
  have hξ0 : 0 < ξ := Base.xiGamma_pos hγ0
  have hρ : 0 < 2 * s := by positivity
  set L : ℝ := Real.log (2 * s)⁻¹ with hL
  have hL0 : 0 ≤ L := by
    rw [hL, Real.log_inv]; exact neg_nonneg.2 (Real.log_nonpos hρ.le hs1)
  set Φ : Ω → ℝ≥0∞ := fun ω => internalDiam (D (h ω)) (Metric.ball z s) (Metric.ball z (2 * s))
    with hΦ
  set Y' : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (-(ξ * circleAvg (h ω) (2 * s) z))) *
    Φ ω with hY'
  set X : Ω → ℝ := fun ω => circleAvg (h ω) (2 * s) z - circleAvg (h ω) 1 z with hX
  have hXm : Measurable X := CircleAvg.measurable_cInc hh.1 (2 * s) z 1 z
  -- independence
  obtain ⟨Y, hYm, hI, hYae⟩ := DFGPS.L319.indepFun_internalDiam (GM.gm_eq1_15 hγ0 hD) hh.1 z
    (r := 1) hρ hs1 (A := Metric.ball z s) (Metric.ball_subset_ball (by linarith))
    (Metric.nonempty_ball.2 hs)
  have hYae' : ∀ᵐ ω ∂P, Y ω = Y' ω := hYae
  -- moment
  obtain ⟨hm, hmom⟩ := hC P h hh s hs z
  -- the pointwise bound
  have hpt : ∀ ω, A.indicator (fun ω => Φ ω ^ ℓ) ω ≤
      ENNReal.ofReal (Real.exp (ℓ * ξ * M * L - τ)) *
        (ENNReal.ofReal (Real.exp (lam * X ω)) * Y' ω ^ ℓ) := by
    intro ω
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      obtain ⟨h1, h2⟩ := hA ω hω
      have hΦe : Φ ω = ENNReal.ofReal (Real.exp (ξ * circleAvg (h ω) (2 * s) z)) * Y' ω := by
        simp only [hY']
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        simp
      have e1 : Φ ω ^ ℓ = ENNReal.ofReal (Real.exp (ℓ * (ξ * circleAvg (h ω) (2 * s) z))) *
          Y' ω ^ ℓ := by
        rw [hΦe, ENNReal.mul_rpow_of_nonneg _ _ hℓ0.le,
          ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hℓ0.le, ← Real.exp_mul, mul_comm ℓ]
      rw [e1]
      have e2 : ℓ * (ξ * circleAvg (h ω) (2 * s) z) ≤ ℓ * ξ * M * L - 0 := by
        have : ξ * circleAvg (h ω) (2 * s) z ≤ ξ * (M * L) := mul_le_mul_of_nonneg_left h1 hξ0.le
        have := mul_le_mul_of_nonneg_left this hℓ0.le
        linarith
      have e3 : ENNReal.ofReal (Real.exp (ℓ * (ξ * circleAvg (h ω) (2 * s) z))) ≤
          ENNReal.ofReal (Real.exp (ℓ * ξ * M * L)) :=
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))
      have e4 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (-τ)) *
          ENNReal.ofReal (Real.exp (lam * X ω)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        have h3 : lam * X ω = lam * (circleAvg (h ω) (2 * s) z - circleAvg (h ω) 1 z) := rfl
        have : 0 ≤ -τ + lam * X ω := by linarith
        calc (1 : ℝ≥0∞) = ENNReal.ofReal (Real.exp 0) := by simp
          _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 this)
      have e5 : ENNReal.ofReal (Real.exp (ℓ * ξ * M * L - τ)) =
          ENNReal.ofReal (Real.exp (ℓ * ξ * M * L)) * ENNReal.ofReal (Real.exp (-τ)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2
      rw [e5]
      calc ENNReal.ofReal (Real.exp (ℓ * (ξ * circleAvg (h ω) (2 * s) z))) * Y' ω ^ ℓ
          ≤ ENNReal.ofReal (Real.exp (ℓ * ξ * M * L)) * Y' ω ^ ℓ := by gcongr
        _ = ENNReal.ofReal (Real.exp (ℓ * ξ * M * L)) * (1 * Y' ω ^ ℓ) := by rw [one_mul]
        _ ≤ ENNReal.ofReal (Real.exp (ℓ * ξ * M * L)) *
            ((ENNReal.ofReal (Real.exp (-τ)) * ENNReal.ofReal (Real.exp (lam * X ω))) *
              Y' ω ^ ℓ) := by gcongr
        _ = _ := by ring
    · rw [Set.indicator_of_notMem hω]; exact bot_le
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  -- replace `Y'` by `Y`
  have hfac : ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * X ω)) * Y' ω ^ ℓ ∂P =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * X ω)) * Y ω ^ ℓ ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hYae'] with ω hω
    rw [hω]
  rw [hfac]
  have hmf : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (lam * x)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul measurable_id))
  have hI' : IndepFun (fun ω => ENNReal.ofReal (Real.exp (lam * X ω))) (fun ω => Y ω ^ ℓ) P :=
    hI.comp hmf (Measurable.pow_const measurable_id ℓ)
  have hmul : ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * X ω)) * Y ω ^ ℓ ∂P =
      (∫⁻ ω, ENNReal.ofReal (Real.exp (lam * X ω)) ∂P) * ∫⁻ ω, Y ω ^ ℓ ∂P :=
    lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
      (f := fun ω => ENNReal.ofReal (Real.exp (lam * X ω))) (g := fun ω => Y ω ^ ℓ)
      (hmf.comp hXm).aemeasurable (hYm.pow_const ℓ).aemeasurable hI'
  rw [hmul]
  -- the Gaussian factor
  obtain ⟨hmap, -⟩ := CircleAvg.map_cInc hh.1 hρ one_pos z z
  rw [DFGPS.L319.incCov_center hρ hs1] at hmap
  have hG : ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * X ω)) ∂P =
      ENNReal.ofReal (Real.exp (L * lam ^ 2 / 2)) := by
    rw [DFGPS.L319.lintegral_exp_of_map hXm hmap, Real.coe_toNNReal _ (by
      linarith [Real.log_le_log hρ hs1, Real.log_one])]
    have : Real.log 1 - Real.log (2 * s) = L := by
      rw [hL, Real.log_inv, Real.log_one]; ring
    rw [this]
  rw [hG]
  -- the moment factor
  have hYm' : ∫⁻ ω, Y ω ^ ℓ ∂P ≤ ENNReal.ofReal (s ^ (ξ * Q γ * ℓ) * C) := by
    rw [lintegral_congr_ae (hYae'.mono fun ω hω => by rw [hω])]
    exact hmom
  calc ENNReal.ofReal (Real.exp (ℓ * ξ * M * L - τ)) *
        (ENNReal.ofReal (Real.exp (L * lam ^ 2 / 2)) * ∫⁻ ω, Y ω ^ ℓ ∂P)
      ≤ ENNReal.ofReal (Real.exp (ℓ * ξ * M * L - τ)) *
        (ENNReal.ofReal (Real.exp (L * lam ^ 2 / 2)) * ENNReal.ofReal (s ^ (ξ * Q γ * ℓ) * C)) := by
        gcongr
    _ = ENNReal.ofReal (C * s ^ (ξ * Q γ * ℓ) *
          Real.exp (ℓ * ξ * M * L + lam ^ 2 * L / 2 - τ)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        congr 1
        have : Real.exp (ℓ * ξ * M * L - τ) * (Real.exp (L * lam ^ 2 / 2) *
            (s ^ (ξ * Q γ * ℓ) * C)) =
            Real.exp (ℓ * ξ * M * L - τ) * Real.exp (L * lam ^ 2 / 2) *
            (s ^ (ξ * Q γ * ℓ) * C) := by ring
        rw [this, ← Real.exp_add]
        have e : ℓ * ξ * M * L - τ + L * lam ^ 2 / 2 =
            ℓ * ξ * M * L + lam ^ 2 * L / 2 - τ := by ring
        rw [e]; ring

end LQGMetricKPZ.Internal
