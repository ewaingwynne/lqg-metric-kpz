import LQGMetricKPZ.Internal.CircleAvg.Lem315

/-!
# Packet G2: paper Lemma 2.3 (`lem:2.3`)

Almost surely, for every `R > 0` there is `δ > 0` such that for all `r ∈ (0, δ)` and `z, w` in the
closed ball of radius `R` with `‖z - w‖ ≤ 2 r`,
`|H r w - H (r^(1-ρ)) z| ≤ 3 √(10 ρ) log r⁻¹`, for a fixed `ρ ∈ (0, 1/2)`.
Proof (`lem:2.3#as-from-prob`): the events `C_ε(n, ρ)` increase as `ε ↓ 0`, and their failure
probabilities tend to `0` (`circleAvg_cEvent_tendsto`), so a.s. some `C_ε(n, ρ)` holds; take `n ∈ ℕ`
with `n ≥ R`.  The statement only involves increments of circle averages, so the additive
normalization of the whole-plane GFF is irrelevant.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory LQGMetric LQGMetric.DFGPS Filter Topology
open scoped NNReal ENNReal

namespace LQGMetricKPZ.Internal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {h : Ω → DistC}
  {H : ℝ → ℂ → Ω → ℝ}

/-- For fixed `R, r`, almost surely `C_ε(R, r)` holds for some `ε > 0`. -/
theorem ae_exists_cEvent (hh : IsWholePlaneGFF h P) (hH : IsCircleAvgVersion h P H)
    {R r : ℝ} (hR : 0 < R) (hr0 : 0 < r) (hr1 : r < 1) :
    ∀ᵐ ω ∂P, ∃ ε : ℝ, 0 < ε ∧ CEvent H R r ε ω := by
  rw [ae_iff]
  have hsub : ∀ η : ℝ, 0 < η → P {ω | ¬ ∃ ε : ℝ, 0 < ε ∧ CEvent H R r ε ω} ≤ ENNReal.ofReal η := by
    intro η hη
    obtain ⟨ε, hε, hP⟩ := cEvent_prob hh hH hR hr0 hr1 hη
    refine le_trans (measure_mono ?_) (hP ε hε le_rfl)
    intro ω hω hC
    exact hω ⟨ε, hε, hC⟩
  refine nonpos_iff_eq_zero.1 ?_
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  rw [zero_add]
  have := hsub η (by exact_mod_cast hη)
  rwa [ENNReal.ofReal_coe_nnreal] at this

/-- **Paper Lemma 2.3** (`lem:2.3`, from GHM15 Lemma 3.15 by the pair-free route). -/
theorem lem23_circleAvg_continuity (hh : IsWholePlaneGFF h P) (hH : IsCircleAvgVersion h P H)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 2) :
    ∀ᵐ ω ∂P, ∀ R : ℝ, 0 < R → ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ → ∀ z w : ℂ,
      ‖z‖ ≤ R → ‖w‖ ≤ R → ‖z - w‖ ≤ 2 * r →
        |H r w ω - H (r ^ (1 - ρ)) z ω| ≤ 3 * Real.sqrt (10 * ρ) * Real.log r⁻¹ := by
  have hall : ∀ᵐ ω ∂P, ∀ n : ℕ, ∃ ε : ℝ, 0 < ε ∧ CEvent H (n + 1 : ℝ) ρ ε ω :=
    ae_all_iff.2 fun n => ae_exists_cEvent hh hH (by positivity) hρ0 (by linarith)
  filter_upwards [hall] with ω hω R hR
  obtain ⟨n, hn⟩ := exists_nat_ge R
  obtain ⟨ε, hε, hC⟩ := hω n
  refine ⟨ε, hε, fun r hr0 hrε z w hz hw hzw => ?_⟩
  exact hC r hr0 hrε.le z w (by linarith) (by linarith) hzw

end LQGMetricKPZ.Internal
