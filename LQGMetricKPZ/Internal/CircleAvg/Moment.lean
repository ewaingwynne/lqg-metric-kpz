import BrownianMotion.Continuity.KolmogorovChentsovInequality
import LQGMetric.Papers.DFGPS.L2_3Tail

/-!
# Packet G1, step 1: Gaussian increment moments of the circle-average process

Internal helpers for the circle-average continuity modulus (GHM15 Lemma 3.13). For a whole-plane GFF
`h` and a version `H` of its circle averages, `H r z - H s w` is a centred Gaussian with variance
`<= 2 (|r-s| + |z-w|) / min r s` (base lemma `CircleAvg.incCov_self_le`), hence its `2m`-th absolute
moment is at most `c_m ((|r-s|+|z-w|)/min r s)^m`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace LQGMetricKPZ.Internal

/-- The even absolute moment `E|N|^(2m)` of a standard Gaussian. -/
def gaussMom (m : ℕ) : ℝ := ∫ x, |x| ^ (2 * m) ∂gaussianReal 0 1

lemma gaussMom_nonneg (m : ℕ) : 0 ≤ gaussMom m :=
  integral_nonneg fun x => pow_nonneg (abs_nonneg x) _

lemma integrable_abs_pow_gaussianReal (v : ℝ≥0) (n : ℕ) :
    Integrable (fun x : ℝ => |x| ^ n) (gaussianReal 0 v) := by
  have hmem : MemLp (fun x : ℝ => x) (n : ℝ≥0) (gaussianReal 0 v) := memLp_id_gaussianReal n
  have hint : Integrable (fun x : ℝ => ‖x‖ ^ n) (gaussianReal 0 v) := hmem.integrable_norm_pow'
  simpa [Real.norm_eq_abs] using hint

lemma gaussianReal_eq_map_sqrt (v : ℝ≥0) :
    gaussianReal (0 : ℝ) v = (gaussianReal (0 : ℝ) 1).map (fun x => Real.sqrt v * x) := by
  rw [gaussianReal_map_const_mul]
  congr 1
  · ring
  · apply NNReal.eq
    push_cast
    rw [Real.sq_sqrt v.coe_nonneg]
    ring

lemma integral_abs_pow_gaussianReal (v : ℝ≥0) (m : ℕ) :
    ∫ x, |x| ^ (2 * m) ∂gaussianReal 0 v = (v : ℝ) ^ m * gaussMom m := by
  rw [gaussianReal_eq_map_sqrt v, integral_map (by fun_prop) (by fun_prop)]
  have hpt : ∀ x : ℝ, |Real.sqrt v * x| ^ (2 * m) = (v : ℝ) ^ m * |x| ^ (2 * m) := by
    intro x
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, pow_mul, Real.sq_sqrt v.coe_nonneg]
  simp_rw [hpt]
  rw [integral_const_mul]
  rfl

/-- The `2m`-th moment of a centred Gaussian, in lower-integral form. -/
lemma lintegral_abs_pow_of_map_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {U : Ω → ℝ} (hU : Measurable U) {v : ℝ≥0} (hlaw : P.map U = gaussianReal 0 v) (m : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (|U ω| ^ (2 * m)) ∂P =
      ENNReal.ofReal ((v : ℝ) ^ m * gaussMom m) := by
  have hi := integrable_abs_pow_gaussianReal v (2 * m)
  rw [← hlaw] at hi
  rw [← integral_abs_pow_gaussianReal, ← hlaw,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => by positivity)]
  exact (lintegral_map (f := fun x : ℝ => ENNReal.ofReal (|x| ^ (2 * m)))
    (Measurable.ennreal_ofReal (by fun_prop)) hU).symm


open LQGMetric LQGMetric.DFGPS

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {h : Ω → DistC}
  {H : ℝ → ℂ → Ω → ℝ}

/-- The law of the (measurable) circle-average increment `cInc`: centred Gaussian with variance
`v ≤ 2 (|r-s|+‖z-w‖)/min r s`. -/
lemma cInc_law (hh : IsWholePlaneGFF h P)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (z w : ℂ) :
    ∃ v : ℝ≥0, (v : ℝ) ≤ 2 * ((|r - s| + ‖z - w‖) / min r s) ∧
      P.map (CircleAvg.cInc h r z s w) = gaussianReal 0 v := by
  refine ⟨(CircleAvg.incCov z r w s z r w s).toNNReal, ?_,
    (CircleAvg.map_cInc hh hr hs z w).1⟩
  have := CircleAvg.incCov_self_le hr hs z w
  have h0 : 0 ≤ 2 * ((|r - s| + ‖z - w‖) / min r s) := by
    have : 0 < min r s := lt_min hr hs
    positivity
  rw [Real.coe_toNNReal']
  exact max_le this h0

/-- Moments of the measurable increment `cInc`. -/
theorem lintegral_cInc_moment (hh : IsWholePlaneGFF h P)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (z w : ℂ) (m : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (|CircleAvg.cInc h r z s w ω| ^ (2 * m)) ∂P ≤
      ENNReal.ofReal (gaussMom m * (2 * ((|r - s| + ‖z - w‖) / min r s)) ^ m) := by
  obtain ⟨v, hv, hlaw⟩ := cInc_law hh hr hs z w
  rw [lintegral_abs_pow_of_map_eq (CircleAvg.measurable_cInc hh r z s w) hlaw]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ v.coe_nonneg hv m) (gaussMom_nonneg m)

/-- **Step 1** (increment moments). `E|H_r(z) - H_s(w)|^(2m) ≤ c_m ((|r-s|+‖z-w‖)/min r s)^m`
(with `c_m = E N^(2m) 2^m`). -/
theorem circleAvg_increment_moment (hh : IsWholePlaneGFF h P) (hH : IsCircleAvgVersion h P H)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (z w : ℂ) (m : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (|H r z ω - H s w ω| ^ (2 * m)) ∂P ≤
      ENNReal.ofReal (gaussMom m * (2 * ((|r - s| + ‖z - w‖) / min r s)) ^ m) := by
  have e : ∫⁻ ω, ENNReal.ofReal (|H r z ω - H s w ω| ^ (2 * m)) ∂P =
      ∫⁻ ω, ENNReal.ofReal (|CircleAvg.cInc h r z s w ω| ^ (2 * m)) ∂P :=
    lintegral_congr_ae ((hH.sub_ae_eq hr hs z w).mono fun ω hω => by simp only at hω ⊢; rw [hω])
  rw [e]
  exact lintegral_cInc_moment hh hr hs z w m

end LQGMetricKPZ.Internal
