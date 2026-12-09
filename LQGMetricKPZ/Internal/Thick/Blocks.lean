import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.BrownianMotion.Basic

/-!
# Packet T1: independent blocks of a Gaussian process

A jointly Gaussian family `X k s` indexed by blocks `k` whose cross-covariances vanish is
independent block by block (mathlib `IsGaussianProcess.iIndepFun_of_covariance_eq_zero`).  We
record the product formula for the probability of an intersection of block events
`{ω | (fun s => X k s ω) ∈ M k}` with `M k` measurable in the product σ-algebra.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory

namespace LQGMetricKPZ.Internal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Independent blocks of a jointly Gaussian family with vanishing cross-covariances. -/
theorem gauss_blocks_iIndepFun {κ : Type*} {S : κ → Type*} {X : (k : κ) → S k → Ω → ℝ}
    (hX : IsGaussianProcess (fun p : (k : κ) × S k ↦ X p.1 p.2) P)
    (mX : ∀ k s, AEMeasurable (X k s) P)
    (hcov : ∀ k k', k ≠ k' → ∀ s s', cov[X k s, X k' s'; P] = 0) :
    iIndepFun (fun k ω s ↦ X k s ω) P :=
  hX.iIndepFun_of_covariance_eq_zero mX hcov

/-- Product formula for an intersection of block events. -/
theorem gauss_blocks_meas_biInter {κ : Type*} {S : κ → Type*} {X : (k : κ) → S k → Ω → ℝ}
    (hX : IsGaussianProcess (fun p : (k : κ) × S k ↦ X p.1 p.2) P)
    (mX : ∀ k s, AEMeasurable (X k s) P)
    (hcov : ∀ k k', k ≠ k' → ∀ s s', cov[X k s, X k' s'; P] = 0)
    (M : (k : κ) → Set (S k → ℝ)) (hM : ∀ k, MeasurableSet (M k)) (I : Finset κ) :
    P (⋂ k ∈ I, {ω | (fun s ↦ X k s ω) ∈ M k}) = ∏ k ∈ I, P {ω | (fun s ↦ X k s ω) ∈ M k} :=
  (gauss_blocks_iIndepFun hX mX hcov).meas_biInter fun k _ ↦ ⟨M k, hM k, rfl⟩

end LQGMetricKPZ.Internal
