import LQGMetricKPZ.Internal.Thick.BMEvents

/-!
# Packet T1: Cameron--Martin tilt of a Brownian motion by a drift on `[0, T]`

From the base `QuantumZipper.CameronMartin` (tilt by `exp(-ν B_T - ν² T/2)`): the probability that
`t ↦ B_t - ν min(t, T)` lies in a measurable set `Φ` of paths is at least
`exp(κ - ν² T/2)` times the probability that `B ∈ Φ`, whenever `-ν x_T ≥ κ` on `Φ`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open QuantumZipper.CameronMartin

namespace LQGMetricKPZ.Internal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

lemma comb_single (c : ℝ) (T : ℝ≥0) (ω : Ω) :
    comb B (Finsupp.single T c) ω = c * B T ω := by
  by_cases hc : c = 0
  · simp [hc, comb]
  · simp [comb, Finsupp.support_single_ne_zero _ hc]

lemma covShift_single (hB : CtsBM B P) (c : ℝ) (T j : ℝ≥0) :
    covShift B P (Finsupp.single T c) j = c * min (j : ℝ) T := by
  by_cases hc : c = 0
  · simp [hc, covShift]
  · simp [covShift, Finsupp.support_single_ne_zero _ hc, covK, hB.bm.covariance_eval]

lemma covNorm_single (hB : CtsBM B P) (c : ℝ) (T : ℝ≥0) :
    covNorm B P (Finsupp.single T c) = c ^ 2 * T := by
  by_cases hc : c = 0
  · simp [hc, covNorm]
  · simp [covNorm, Finsupp.support_single_ne_zero _ hc, covShift_single hB]
    ring

theorem CtsBM.tilt_ge (hB : CtsBM B P) (ν : ℝ) (T : ℝ≥0) {Φ : Set (ℝ≥0 → ℝ)}
    (hΦ : MeasurableSet Φ) (κ : ℝ) (hκ : ∀ x ∈ Φ, κ ≤ -ν * x T) :
    ENNReal.ofReal (Real.exp (κ - ν ^ 2 * T / 2)) * P {ω | (fun t => B t ω) ∈ Φ} ≤
      P {ω | (fun t => B t ω - ν * min (t : ℝ) T) ∈ Φ} := by
  have := hB.isProb
  have hpm : Measurable fun ω (j : ℝ≥0) => B j ω := measurable_pi_iff.2 hB.meas
  set σ : ℝ≥0 →₀ ℝ := Finsupp.single T (-ν) with hσ
  have hcm := integral_mul_tiltDensity hB.bm.isGaussianProcess hB.meas hB.bm.integral_eval
    σ (Φ.indicator 1) (measurable_one.indicator hΦ)
  have hDint := (tiltDensity_integral hB.bm.isGaussianProcess hB.meas hB.bm.integral_eval σ).1
  have hDform : ∀ ω, tiltDensity B P σ ω = Real.exp (-ν * B T ω - ν ^ 2 * T / 2) := by
    intro ω
    simp only [tiltDensity, hσ, comb_single, covNorm_single hB]
    congr 1; ring
  set A : Set Ω := {ω | (fun t => B t ω) ∈ Φ} with hAdef
  have hA : MeasurableSet A := hpm hΦ
  set A' : Set Ω := {ω | (fun t => B t ω - ν * min (t : ℝ) T) ∈ Φ} with hA'def
  have hshift : Measurable fun ω (j : ℝ≥0) => B j ω - ν * min (j : ℝ) T :=
    measurable_pi_iff.2 fun j => (hB.meas j).sub_const _
  have hA' : MeasurableSet A' := hshift hΦ
  have hl : ∫ ω, (Φ.indicator 1 (fun j => B j ω)) * tiltDensity B P σ ω ∂P =
      ∫ ω in A, tiltDensity B P σ ω ∂P := by
    rw [← integral_indicator hA]
    congr 1; ext ω
    by_cases hω : (fun j => B j ω) ∈ Φ
    · have hωA : ω ∈ A := hω
      rw [Set.indicator_of_mem hωA, Set.indicator_of_mem hω]; simp
    · have hωA : ω ∉ A := hω
      rw [Set.indicator_of_notMem hωA, Set.indicator_of_notMem hω]; simp
  have hr : ∫ ω, Φ.indicator 1 (fun j => B j ω + covShift B P σ j) ∂P = P.real A' := by
    have : (fun ω => Φ.indicator (1 : (ℝ≥0 → ℝ) → ℝ) (fun j => B j ω + covShift B P σ j)) =
        A'.indicator 1 := by
      ext ω
      have hcs : ∀ j, covShift B P σ j = -ν * min (j : ℝ) T := covShift_single hB (-ν) T
      simp only [hcs, hA'def, Set.indicator, Set.mem_setOf_eq, Pi.one_apply]
      congr 2
      funext j; rw [hcs]; ring
    rw [this, integral_indicator_one hA']
  rw [hl, hr] at hcm
  have hge : Real.exp (κ - ν ^ 2 * T / 2) * P.real A ≤ ∫ ω in A, tiltDensity B P σ ω ∂P := by
    have := setIntegral_ge_of_const_le (c := Real.exp (κ - ν ^ 2 * T / 2)) hA
      (measure_ne_top _ _) (fun ω hω => ?_) hDint.integrableOn
    · simpa [smul_eq_mul, mul_comm] using this
    · rw [hDform]
      refine Real.exp_le_exp.2 ?_
      have := hκ _ hω
      linarith
  rw [hcm] at hge
  rw [← ENNReal.ofReal_toReal (measure_ne_top P A), ← ENNReal.ofReal_toReal (measure_ne_top P A'),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal hge

end LQGMetricKPZ.Internal
