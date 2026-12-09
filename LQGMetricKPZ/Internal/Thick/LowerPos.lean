import LQGMetricKPZ.Internal.Thick.LowerPosAbs
import LQGMetricKPZ.Internal.Thick.NullMeas
import LQGMetricKPZ.Infrastructure.Frostman.Compact
import LQGMetricKPZ.Infrastructure.Energy.Method

/-!
# Packet T3a: GHM15 Theorem 4.1, lower bound with positive probability

`exists_positive_event_dimH_thick`: for the whole-plane GFF `h`, a version `H`, a compact
`K ⊆ [0,1)²` with `μH[d] K ≠ 0`, `α ∈ (0, 2]` and `b < d - α²/2`, there is a measurable event `G` of
positive probability such that **for every `ω ∈ G`** (a deterministic implication in the path)
`b ≤ dim_H (K ∩ T^α_{H(·,·,ω)})`.

Proof: choose `η` with `α²/2 + η + b < d`, a Frostman probability measure `μ` on `K`; apply
`exists_event_perfect_measure` on the completed probability space (the events `E^n(z)` are only null
measurable), take a measurable subset of full measure of the resulting null measurable event; then
`perfectPts ⊆ K ∩ thickPts` (pathwise) and the energy method give the dimension bound.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped ENNReal NNReal
open LQGMetric

namespace LQGMetricKPZ

open Internal

/-- **GHM15 Thm 4.1, lower bound, with positive probability** (G-A6b, G-A7, G-A8, G-A9). -/
theorem exists_positive_event_dimH_thick {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DistC} {H : ℝ → ℂ → Ω → ℝ} (hh : IsWholePlaneGFF h P)
    (hH : DFGPS.IsCircleAvgVersion h P H) {K : Set ℂ} (hK : IsCompact K)
    (hKsq : K ⊆ perfUnitHalfOpen) {d : ℝ} (hd : 0 < d) (hμH : μH[d] K ≠ 0) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) {b : ℝ} (hb : b < d - α ^ 2 / 2) :
    ∃ G : Set Ω, MeasurableSet G ∧ 0 < P G ∧
      ∀ ω ∈ G, ENNReal.ofReal b ≤ dimH (K ∩ thickPts (fun ε z => H ε z ω) α) := by
  have hPprob := hh.gaussian.isProbabilityMeasure
  by_cases hb0 : b ≤ 0
  · refine ⟨univ, MeasurableSet.univ, by simp, fun ω _ => ?_⟩
    rw [ENNReal.ofReal_of_nonpos hb0]; exact zero_le
  push_neg at hb0
  set η : ℝ := (d - α ^ 2 / 2 - b) / 2 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  have hα : α ∈ Icc (0 : ℝ) 2 := ⟨hα0.le, hα2⟩
  set c : ℝ := α ^ 2 / 2 + η with hc
  have hc0 : 0 < c := by rw [hc]; positivity
  have hcb : c + b < d := by rw [hc, hη]; linarith
  obtain ⟨C, hC, N, hN⟩ := perfEn_pair_kernel_le hh hH hα hη0
  -- a Frostman probability measure on `K`
  obtain ⟨μ0, hfin, hμ0K, hμ0Kne, Cμ, hCμ⟩ := frostman_compact hK hd hμH
  set m : ℝ≥0∞ := μ0 univ with hm
  have hm0 : m ≠ 0 := fun h0 => hμ0Kne (le_antisymm (h0 ▸ measure_mono (subset_univ K)) zero_le)
  have hmt : m ≠ ⊤ := measure_ne_top _ _
  set μ : Measure ℂ := m⁻¹ • μ0 with hμdef
  haveI : IsProbabilityMeasure μ :=
    ⟨by simp only [hμdef, Measure.smul_apply, smul_eq_mul, ← hm]; exact ENNReal.inv_mul_cancel hm0 hmt⟩
  have hμK : μ Kᶜ = 0 := by simp [hμdef, hμ0K]
  have hmi : m⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hm0
  have hμF : ∀ (x : ℂ) (r : ℝ), 0 < r → μ (closedBall x r) ≤
      ((m⁻¹).toNNReal * Cμ : ℝ≥0) * ENNReal.ofReal r ^ d := by
    intro x r hr
    simp only [hμdef, Measure.smul_apply, smul_eq_mul]
    calc m⁻¹ * μ0 (closedBall x r) ≤ m⁻¹ * (Cμ * ENNReal.ofReal r ^ d) := by
          gcongr; exact hCμ x r hr
      _ = _ := by
          rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hmi, mul_assoc]
  -- the completed probability space
  haveI : IsProbabilityMeasure (P.completion) :=
    ⟨(Measure.completion_apply P univ).trans measure_univ⟩
  have hcomp : ∀ s : Set (NullMeasurableSpace Ω P), P.completion s = P s :=
    fun s => Measure.completion_apply P s
  let H' : ℝ → ℂ → NullMeasurableSpace Ω P → ℝ := H
  obtain ⟨G, hGm, hGP, hG⟩ := exists_event_perfect_measure (Ω := NullMeasurableSpace Ω P)
    (P := P.completion) (H := H') (α := α) hK hKsq (μ := μ) hμK hμF hc0 hb0 hcb hC (N := N)
    (fun n z => nullMeasurableSet_perfEn hh hH α n z)
    (fun n hn z => ((hN n hn).1 z).trans (hcomp (perfEn H' α n z)).ge)
    (fun n hn z hz w hw x hx y hy => by
      rw [hcomp, hcomp, hcomp]
      exact (hN n hn).2 z hz w hw x hx y hy)
  obtain ⟨t, htG, htm, htae⟩ := @NullMeasurableSet.exists_measurable_subset_ae_eq Ω _ P G hGm
  refine ⟨t, htm, ?_, fun ω hω => ?_⟩
  · rw [measure_congr htae, ← hcomp]; exact hGP
  · obtain ⟨π, hπ, hπK, hπP, hπE⟩ := hG ω (htG hω)
    have hsub := perfectPts_subset_thick α hK.isClosed ω (hH.cont ω)
    refine ofReal_le_dimH_of_energy_lt_top (ν := π) ?_ hπE
    intro h0
    have : π (perfectPts H α K ω) = 0 := measure_mono_null hsub h0
    exact one_ne_zero (hπP.symm.trans this)

end LQGMetricKPZ
