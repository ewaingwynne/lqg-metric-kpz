import LQGMetricKPZ.Internal.Thick.LowerPos

/-!
# Packet T3b: positive probability from the events alone

`exists_event_dimH_thick_of_events` is the argument of `exists_positive_event_dimH_thick` with the
Gaussian-field input replaced by its consequences: null measurability of the events `E^n(z)`, the
one-point bound and the kernel pair bound.  The version `H` is only assumed jointly continuous for
every sample point; the probability space is arbitrary.  `α` is arbitrary (`α = 0` allowed).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped ENNReal NNReal

namespace LQGMetricKPZ

open Internal

theorem exists_event_dimH_thick_of_events {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : ℝ → ℂ → Ω → ℝ}
    (hcont : ∀ ω, ContinuousOn (fun p : ℝ × ℂ => H p.1 p.2 ω) (Ioi 0 ×ˢ univ))
    {K : Set ℂ} (hK : IsCompact K) (hKsq : K ⊆ perfUnitHalfOpen) {d : ℝ} (hd : 0 < d)
    (hμH : μH[d] K ≠ 0) {α b η C : ℝ} (hb0 : 0 < b) (hη0 : 0 < η) (hcb : α ^ 2 / 2 + η + b < d)
    (hC : 0 < C) {N : ℕ}
    (hEm : ∀ n z, NullMeasurableSet (perfEn H α n z) P)
    (hone : ∀ n ≥ N, ∀ z, ENNReal.ofReal (perfEps n ^ (α ^ 2 / 2 + η)) ≤ P (perfEn H α n z))
    (hpair : ∀ n ≥ N, ∀ z ∈ perfGrid n, ∀ w ∈ perfGrid n, ∀ x ∈ perfSqC n z, ∀ y ∈ perfSqC n w,
      P (perfEn H α n z ∩ perfEn H α n w) ≤
        ENNReal.ofReal C * (rieszKernel (α ^ 2 / 2 + η) (x - y) + 1) *
          (P (perfEn H α n z) * P (perfEn H α n w))) :
    ∃ G : Set Ω, MeasurableSet G ∧ 0 < P G ∧
      ∀ ω ∈ G, ENNReal.ofReal b ≤ dimH (K ∩ thickPts (fun ε z => H ε z ω) α) := by
  set c : ℝ := α ^ 2 / 2 + η with hc
  have hc0 : 0 < c := by rw [hc]; positivity
  have hcb' : c + b < d := by rw [hc]; exact hcb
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
  haveI : IsProbabilityMeasure (P.completion) :=
    ⟨(Measure.completion_apply P univ).trans measure_univ⟩
  have hcomp : ∀ s : Set (NullMeasurableSpace Ω P), P.completion s = P s :=
    fun s => Measure.completion_apply P s
  let H' : ℝ → ℂ → NullMeasurableSpace Ω P → ℝ := H
  obtain ⟨G, hGm, hGP, hG⟩ := exists_event_perfect_measure (Ω := NullMeasurableSpace Ω P)
    (P := P.completion) (H := H') (α := α) hK hKsq (μ := μ) hμK hμF hc0 hb0 hcb' hC (N := N)
    (fun n z => hEm n z)
    (fun n hn z => (hone n hn z).trans (hcomp (perfEn H' α n z)).ge)
    (fun n hn z hz w hw x hx y hy => by
      rw [hcomp, hcomp, hcomp]
      exact hpair n hn z hz w hw x hx y hy)
  obtain ⟨t, htG, htm, htae⟩ := @NullMeasurableSet.exists_measurable_subset_ae_eq Ω _ P G hGm
  refine ⟨t, htm, ?_, fun ω hω => ?_⟩
  · rw [measure_congr htae, ← hcomp]; exact hGP
  · obtain ⟨π, hπ, hπK, hπP, hπE⟩ := hG ω (htG hω)
    have hsub := perfectPts_subset_thick α hK.isClosed ω (hcont ω)
    refine ofReal_le_dimH_of_energy_lt_top (ν := π) ?_ hπE
    intro h0
    have : π (perfectPts H α K ω) = 0 := measure_mono_null hsub h0
    exact one_ne_zero (hπP.symm.trans this)

end LQGMetricKPZ
