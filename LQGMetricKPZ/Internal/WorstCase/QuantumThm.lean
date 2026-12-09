import LQGMetricKPZ.Internal.WorstCase.ReduceQ

/-!
# Theorem 1.8, `(1.14)`, first conjunct (worst-case upper bound for the quantum dimension)

`LQGMetricKPZ.Internal.thm_1_8_quantum_lt`: for `dim_H X < 2 − γ²/2`, almost surely and for all
Borel `X` simultaneously, `dim^γ X ≤ dim_H X / (ξ (Q − √(4 − 2 dim_H X)))`.

Route: normalization (`exists_normalized_ae_dimQ_eq`), reduction to `X ⊆ [0,1]²` by lattice
translations (`WorstCase/Translate.lean`, `Decomp.lean`), the Step-1 events of Lemma 4.1 with
`ζ = ζ_j` (Borel–Cantelli, `QuantumProb.lean`) and the deterministic worst-case bound with the
S2 F1 repair (`Classes.lean`, `QuantumLevel.lean`, `QuantumCore.lean`, `QuantumDet.lean`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal

open LQGMetric MeasureTheory
open scoped ENNReal

/-- **Theorem 1.8, (1.14), first conjunct.** -/
theorem thm_1_8_quantum_lt {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsGFFPlusCont h P) :
    ∀ᵐ ω ∂P, ∀ X : Set ℂ, MeasurableSet X → dimH X < ENNReal.ofReal (2 - γ ^ 2 / 2) →
      dimQ (D (h ω)) X ≤ ENNReal.ofReal ((dimH X).toReal /
        (xiGamma γ * (Q γ - Real.sqrt (4 - 2 * (dimH X).toReal)))) := by
  obtain ⟨g, hg, hdim⟩ := exists_normalized_ae_dimQ_eq hD hh
  filter_upwards [hdim, WC.quantum_lt_normalized hγ0 hγ2 hD P hg] with ω hω1 hω2 X _ hX
  rw [hω1 X]
  exact hω2 X hX

end LQGMetricKPZ.Internal
