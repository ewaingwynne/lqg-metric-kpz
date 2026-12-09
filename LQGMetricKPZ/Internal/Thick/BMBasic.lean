import LQGMetricKPZ.Internal.Thick.Blocks
import QuantumZipper.Proofs.Probability.CameronMartin
import QuantumZipper.Proofs.LQG.WedgeMeasurable

/-!
# Packet T1: Brownian motions with measurable coordinates and continuous paths

`CtsBM B P`: `B` is a pre-Brownian motion with measurable coordinates and continuous paths for
every `ω`.  Closure under negation, Brownian scaling and shifting, the construction from a
pre-Brownian motion with continuous paths and merely a.e.-measurable coordinates (via the
continuous modification of the base `BrownianMotion` library), the equality of path laws, and the
Cameron--Martin tilt of the base (`QuantumZipper.CameronMartin`) for a drift on `[0,T]`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace LQGMetricKPZ.Internal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- A Brownian motion with measurable coordinates and continuous paths (for every `ω`). -/
structure CtsBM (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop where
  bm : IsPreBrownianReal B P
  meas : ∀ t, Measurable (B t)
  cont : ∀ ω, Continuous fun t => B t ω

lemma CtsBM.isProb (hB : CtsBM B P) : IsProbabilityMeasure P :=
  hB.bm.isGaussianProcess.isProbabilityMeasure

lemma CtsBM.neg (hB : CtsBM B P) : CtsBM (fun t ω => -B t ω) P where
  bm := hB.bm.neg
  meas t := (hB.meas t).neg
  cont ω := (hB.cont ω).neg

lemma CtsBM.shift (hB : CtsBM B P) (t₀ : ℝ≥0) :
    CtsBM (fun t ω => B (t₀ + t) ω - B t₀ ω) P where
  bm := hB.bm.shift t₀
  meas t := ((hB.meas _).sub (hB.meas _))
  cont ω := by have := hB.cont ω; fun_prop

lemma CtsBM.scale (hB : CtsBM B P) {c : ℝ≥0} (hc : c ≠ 0) :
    CtsBM (fun t ω => (Real.sqrt c)⁻¹ * B (c * t) ω) P where
  bm := hB.bm.smul hc
  meas t := ((hB.meas _).const_mul _)
  cont ω := by have := hB.cont ω; fun_prop

/-- A pre-Brownian motion with continuous paths is indistinguishable from a `CtsBM`. -/
theorem exists_ctsBM_of_cont {X : ℝ≥0 → Ω → ℝ} (hX : IsPreBrownianReal X P)
    (hc : ∀ ω, Continuous fun t => X t ω) :
    ∃ Y : ℝ≥0 → Ω → ℝ, CtsBM Y P ∧ ∀ᵐ ω ∂P, ∀ t, Y t ω = X t ω := by
  obtain ⟨G, hGm, hG0, -, hGi⟩ :=
    QuantumZipper.WedgeMeas.exists_good_version (fun t => hX.aemeasurable t)
      (ae_of_all _ hc)
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := by
    exact hG0
  refine ⟨fun t => G.indicator (X t), ⟨?_, hGi, fun ω => ?_⟩, ?_⟩
  · refine hX.congr fun t => ?_
    filter_upwards [hGae] with ω hω
    simp [Set.indicator_of_mem hω]
  · by_cases hω : ω ∈ G
    · simpa [Set.indicator_of_mem hω] using hc ω
    · simpa [Set.indicator_of_notMem hω] using continuous_const
  · filter_upwards [hGae] with ω hω t
    simp [Set.indicator_of_mem hω]

end LQGMetricKPZ.Internal
