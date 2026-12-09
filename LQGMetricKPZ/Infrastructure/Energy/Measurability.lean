import LQGMetricKPZ.Infrastructure.Energy.Basic

/-!
# Measurability of the energy along a measurable family of finite measures

If `ν : Ω → Measure ℂ` is measurable (for the Giry σ-algebra) with finite values, then
`ω ↦ energy b (ν ω)` is measurable.  The kernel is s-finite since it has finite values
(split `Ω` according to `⌊ν ω univ⌋`).
-/

open MeasureTheory Metric ENNReal NNReal Filter Topology ProbabilityTheory

namespace LQGMetricKPZ

section meas
variable {Ω : Type*} [MeasurableSpace Ω]

/-- A kernel into `ℂ` with finite measures is s-finite. -/
lemma isSFiniteKernel_of_isFiniteMeasure (κ : Kernel Ω ℂ) (h : ∀ ω, IsFiniteMeasure (κ ω)) :
    IsSFiniteKernel κ := by
  let B : ℕ → Set Ω := fun m => {ω | ((m : ℝ≥0∞) ≤ κ ω Set.univ) ∧ κ ω Set.univ < m + 1}
  have hmeasU : Measurable fun ω => κ ω Set.univ := Kernel.measurable_coe κ MeasurableSet.univ
  have hB : ∀ m, MeasurableSet (B m) := fun m =>
    (measurableSet_le measurable_const hmeasU).inter (measurableSet_lt hmeasU measurable_const)
  let κs : ℕ → Kernel Ω ℂ := fun m => Kernel.piecewise (hB m) κ 0
  have hfin : ∀ m, IsFiniteKernel (κs m) := fun m => by
    refine ⟨⟨m + 1, ENNReal.add_lt_top.2 ⟨ENNReal.natCast_lt_top m, one_lt_top⟩, fun ω => ?_⟩⟩
    simp only [κs, Kernel.piecewise_apply]
    split_ifs with hω
    · exact hω.2.le
    · simp
  refine ⟨⟨κs, hfin, ?_⟩⟩
  ext ω s hs
  rw [Kernel.sum_apply, Measure.sum_apply _ hs]
  have hex : ∃ m : ℕ, ω ∈ B m := by
    have hne : κ ω Set.univ ≠ ⊤ := measure_ne_top _ _
    lift κ ω Set.univ to ℝ≥0 using hne with q hq
    refine ⟨⌊q⌋₊, ?_, ?_⟩
    · rw [← hq]; exact_mod_cast Nat.floor_le q.2
    · rw [← hq]; exact_mod_cast Nat.lt_floor_add_one q
  obtain ⟨m, hm⟩ := hex
  have hdisj : ∀ m', m' ≠ m → ω ∉ B m' := by
    intro m' hm' hm''
    apply hm'
    have h1 : (m' : ℝ≥0∞) < m + 1 := lt_of_le_of_lt hm''.1 hm.2
    have h2 : (m : ℝ≥0∞) < m' + 1 := lt_of_le_of_lt hm.1 hm''.2
    have h1' : m' < m + 1 := by exact_mod_cast h1
    have h2' : m < m' + 1 := by exact_mod_cast h2
    omega
  rw [tsum_eq_single m]
  · simp [κs, Kernel.piecewise_apply, hm]
  · intro m' hm'
    simp [κs, Kernel.piecewise_apply, hdisj m' hm']


/-- If `ω ↦ ν ω` is measurable with finite values, then `ω ↦ energy b (ν ω)` is measurable. -/
theorem measurable_energy (b : ℝ) (ν : Ω → Measure ℂ) (hν : Measurable ν)
    (hfin : ∀ ω, IsFiniteMeasure (ν ω)) : Measurable fun ω => energy b (ν ω) := by
  let κ : Kernel Ω ℂ := ⟨ν, hν⟩
  have : IsSFiniteKernel κ := isSFiniteKernel_of_isFiniteMeasure κ hfin
  have hk : Measurable fun p : ℂ × ℂ => rieszKernel b (p.1 - p.2) :=
    (measurable_rieszKernel b).comp (measurable_fst.sub measurable_snd)
  have h1 : Measurable fun q : Ω × ℂ => ∫⁻ y, rieszKernel b (q.2 - y) ∂ν q.1 := by
    have := Measurable.lintegral_kernel_prod_right'
      (κ := κ.comap Prod.fst measurable_fst)
      (f := fun r : (Ω × ℂ) × ℂ => rieszKernel b (r.1.2 - r.2))
      (hk.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact this
  exact Measurable.lintegral_kernel_prod_right (κ := κ)
    (f := fun ω x => ∫⁻ y, rieszKernel b (x - y) ∂ν ω) h1

end meas
end LQGMetricKPZ
