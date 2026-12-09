import LQGMetricKPZ.Internal.Sec2.UpperBall
import LQGMetricKPZ.Internal.Sec2.Lem22

/-!
# Upper bound of Theorem 1.5: the one-ball estimate on the thick-point event

The event of Lemma 2.2 / (2.14)–(2.15), repaired as in S1 F1/F2: for a ball `B_s(z)`, `ρ = 2s`,
`L = log ρ⁻¹`,
`A = {m L ≤ h_ρ(z) ≤ M L, |h_1(z)| ≤ K}`.
On `A` the Gaussian increment `X = h_ρ(z) - h_1(z)` lies in `[m L - K, M L + K]`; for
`0 ∉ [m, M]` the Chernoff bound with `λ = m` (resp. `λ = M`) gives the tail exponent
`min(m², M²)/2` up to a constant depending on `K` only.  The result is
`E[1_A D_h(B_s(z); B_{2s}(z))^ℓ] ≤ C₂ s^{ξ(Q-M)ℓ + ν}` for all `s ≤ 1/2`, uniformly in `z`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal

open LQGMetric LQGMetric.Blueprint MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The event `A` of the one-ball estimate. -/
def ballEvent {Ω : Type} (h : Ω → DistC) (m M K s : ℝ) (z : ℂ) : Set Ω :=
  {ω | m * Real.log (2 * s)⁻¹ ≤ circleAvg (h ω) (2 * s) z ∧
    circleAvg (h ω) (2 * s) z ≤ M * Real.log (2 * s)⁻¹ ∧ |circleAvg (h ω) 1 z| ≤ K}

theorem measurableSet_ballEvent {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}
    (hh : IsWholePlaneGFF h P) (m M K s : ℝ) (z : ℂ) : MeasurableSet (ballEvent h m M K s z) := by
  have h1 : Measurable fun ω => circleAvg (h ω) (2 * s) z :=
    (measurable_circleAvg_left (2 * s) z).comp hh.measurable
  have h2 : Measurable fun ω => circleAvg (h ω) 1 z :=
    (measurable_circleAvg_left 1 z).comp hh.measurable
  unfold ballEvent
  refine MeasurableSet.inter (measurableSet_le measurable_const h1) (MeasurableSet.inter
    (measurableSet_le h1 measurable_const) ?_)
  exact measurableSet_le (continuous_abs.measurable.comp h2) measurable_const

theorem exp_mul_log_inv {s : ℝ} (hs : 0 < 2 * s) (c : ℝ) :
    Real.exp (c * Real.log (2 * s)⁻¹) = (2 * s) ^ (-c) := by
  rw [Real.rpow_def_of_pos hs, Real.log_inv]; congr 1; ring

/-- The one-ball estimate with a free linear Chernoff parameter. -/
theorem ball_event_pow {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {ℓ : ℝ} (hℓ0 : 0 < ℓ) (hℓ : ℓ < 4 * dGamma γ / γ ^ 2)
    (m M K lam t₁ t₀ : ℝ)
    (hev : ∀ (Ω : Type) (h : Ω → DistC) (s : ℝ) (z : ℂ) (ω : Ω),
      m * Real.log (2 * s)⁻¹ ≤ circleAvg (h ω) (2 * s) z →
      circleAvg (h ω) (2 * s) z ≤ M * Real.log (2 * s)⁻¹ → |circleAvg (h ω) 1 z| ≤ K →
      t₁ * Real.log (2 * s)⁻¹ + t₀ ≤
        lam * (circleAvg (h ω) (2 * s) z - circleAvg (h ω) 1 z)) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (h : Ω → DistC), IsNormalizedWPGFF h P →
      ∀ s : ℝ, 0 < s → s ≤ 1 / 2 → ∀ z : ℂ,
        ∫⁻ ω, (ballEvent h m M K s z).indicator (fun ω => internalDiam (D (h ω))
            (Metric.ball z s) (Metric.ball z (2 * s)) ^ ℓ) ω ∂P ≤
          ENNReal.ofReal (C₂ * s ^ (xiGamma γ * Q γ * ℓ - (ℓ * xiGamma γ * M + lam ^ 2 / 2 - t₁))) := by
  obtain ⟨C, hC0, hC⟩ := ball_bound hγ0 hγ2 hD hℓ0 hℓ
  set ξ := xiGamma γ with hξ
  set e : ℝ := ℓ * ξ * M + lam ^ 2 / 2 - t₁ with he
  refine ⟨C * Real.exp (-t₀) * 2 ^ (-e), by positivity, ?_⟩
  intro Ω _ P _ h hh s hs hs2 z
  have hρ : 0 < 2 * s := by positivity
  refine (hC P h hh s hs (by linarith) z (ballEvent h m M K s z) M lam
    (t₁ * Real.log (2 * s)⁻¹ + t₀) ?_).trans ?_
  · intro ω ⟨h1, h2, h3⟩
    exact ⟨h2, hev Ω h s z ω h1 h2 h3⟩
  · apply ENNReal.ofReal_le_ofReal
    have : ℓ * ξ * M * Real.log (2 * s)⁻¹ + lam ^ 2 * Real.log (2 * s)⁻¹ / 2 -
        (t₁ * Real.log (2 * s)⁻¹ + t₀) = e * Real.log (2 * s)⁻¹ + -t₀ := by rw [he]; ring
    rw [this, Real.exp_add, exp_mul_log_inv hρ, Real.mul_rpow (by norm_num) hs.le,
      show ξ * Q γ * ℓ - e = ξ * Q γ * ℓ + -e by ring, Real.rpow_add hs]
    apply le_of_eq
    ring

/-- The local internal diameter is a.e. measurable (G11), from Lemma 2.4. -/
theorem aemeasurable_internalDiam_ball {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2)
    {D : DistC → ContMetric} (hD : IsStrongLQGMetric γ D) {ℓ : ℝ} (hℓ0 : 0 < ℓ)
    (hℓ : ℓ < 4 * dGamma γ / γ ^ 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (h : Ω → DistC) (hh : IsNormalizedWPGFF h P) {s : ℝ} (hs : 0 < s)
    (z : ℂ) :
    AEMeasurable (fun ω => internalDiam (D (h ω)) (Metric.ball z s) (Metric.ball z (2 * s))) P := by
  obtain ⟨C, -, hC⟩ := lem_2_4 hγ0 hγ2 hD hℓ0 hℓ
  obtain ⟨hm, -⟩ := hC P h hh s hs z
  have hAm : Measurable fun ω => circleAvg (h ω) (2 * s) z :=
    (measurable_circleAvg_left (2 * s) z).comp hh.1.measurable
  have hEm : Measurable fun ω => ENNReal.ofReal (Real.exp (xiGamma γ * circleAvg (h ω) (2 * s) z)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul hAm))
  refine (hEm.aemeasurable.mul hm).congr (Filter.Eventually.of_forall fun ω => ?_)
  show ENNReal.ofReal (Real.exp (xiGamma γ * circleAvg (h ω) (2 * s) z)) *
    (ENNReal.ofReal (Real.exp (-(xiGamma γ * circleAvg (h ω) (2 * s) z))) *
      internalDiam (D (h ω)) (Metric.ball z s) (Metric.ball z (2 * s))) = _
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  simp

/-- **One-ball estimate on the thick-point event** (tail exponent `ν`). -/
theorem ball_event_bound {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {ℓ : ℝ} (hℓ0 : 0 < ℓ) (hℓ : ℓ < 4 * dGamma γ / γ ^ 2)
    (m M K ν : ℝ) (hν : ν = 0 ∨ (0 < m ∧ ν ≤ m ^ 2 / 2) ∨ (M < 0 ∧ ν ≤ M ^ 2 / 2)) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (h : Ω → DistC), IsNormalizedWPGFF h P →
      ∀ s : ℝ, 0 < s → s ≤ 1 / 2 → ∀ z : ℂ,
        ∫⁻ ω, (ballEvent h m M K s z).indicator (fun ω => internalDiam (D (h ω))
            (Metric.ball z s) (Metric.ball z (2 * s)) ^ ℓ) ω ∂P ≤
          ENNReal.ofReal (C₂ * s ^ (xiGamma γ * (Q γ - M) * ℓ + ν)) := by
  set ξ := xiGamma γ with hξ
  have key : ∀ (lam t₁ t₀ : ℝ),
      (∀ (Ω : Type) (h : Ω → DistC) (s : ℝ) (z : ℂ) (ω : Ω),
      m * Real.log (2 * s)⁻¹ ≤ circleAvg (h ω) (2 * s) z →
      circleAvg (h ω) (2 * s) z ≤ M * Real.log (2 * s)⁻¹ → |circleAvg (h ω) 1 z| ≤ K →
      t₁ * Real.log (2 * s)⁻¹ + t₀ ≤
        lam * (circleAvg (h ω) (2 * s) z - circleAvg (h ω) 1 z)) →
      ξ * (Q γ - M) * ℓ + ν ≤ ξ * Q γ * ℓ - (ℓ * ξ * M + lam ^ 2 / 2 - t₁) →
      ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (h : Ω → DistC), IsNormalizedWPGFF h P →
      ∀ s : ℝ, 0 < s → s ≤ 1 / 2 → ∀ z : ℂ,
        ∫⁻ ω, (ballEvent h m M K s z).indicator (fun ω => internalDiam (D (h ω))
            (Metric.ball z s) (Metric.ball z (2 * s)) ^ ℓ) ω ∂P ≤
          ENNReal.ofReal (C₂ * s ^ (ξ * (Q γ - M) * ℓ + ν)) := by
    intro lam t₁ t₀ hev hexp
    obtain ⟨C₂, hC₂, hC⟩ := ball_event_pow hγ0 hγ2 hD hℓ0 hℓ m M K lam t₁ t₀ hev
    refine ⟨C₂, hC₂, fun {Ω} _ P _ h hh s hs hs2 z => (hC P h hh s hs hs2 z).trans ?_⟩
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hs (by linarith) hexp) hC₂
  rcases hν with hν | ⟨hm, hν⟩ | ⟨hM, hν⟩
  · subst hν
    refine key 0 0 0 (fun Ω h s z ω _ _ _ => by simp) ?_
    nlinarith
  · refine key m (m ^ 2) (-(m * K)) (fun Ω h s z ω h1 h2 h3 => ?_) ?_
    · have h4 : -K ≤ circleAvg (h ω) 1 z := (abs_le.1 h3).1.trans' le_rfl
      have h5 : (-K) ≤ circleAvg (h ω) 1 z := (abs_le.1 h3).1
      have h6 : circleAvg (h ω) 1 z ≤ K := (abs_le.1 h3).2
      nlinarith [mul_le_mul_of_nonneg_left h1 hm.le, mul_le_mul_of_nonneg_left h6 hm.le]
    · nlinarith
  · refine key M (M ^ 2) (M * K) (fun Ω h s z ω h1 h2 h3 => ?_) ?_
    · have h5 : (-K) ≤ circleAvg (h ω) 1 z := (abs_le.1 h3).1
      nlinarith [mul_le_mul_of_nonpos_left h2 hM.le, mul_le_mul_of_nonpos_left h5 hM.le]
    · nlinarith

end LQGMetricKPZ.Internal
