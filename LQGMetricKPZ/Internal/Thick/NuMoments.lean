import LQGMetricKPZ.Internal.Thick.Nu
import LQGMetricKPZ.Internal.Thick.NuGeom
import LQGMetricKPZ.Internal.Thick.PairBound

/-!
# Packet T3a: the measures `ν_n` for perfect points and their moments (G-A6b)

`perfNu H α P μ K n = Σ_{z ∈ 𝒟_n} 1_{E^n(z)} / P(E^n(z)) • μ.restrict S_n(z)` (half-open squares).
Under the one-point lower bound `P(E^n(z)) ≥ ε_n^c` and the pair bound in kernel form
(`perfEn_pair_kernel_le`) for `n ≥ N`, and a Frostman probability measure `μ` on a compact
`K ⊆ [0,1)²` with `c + b < d`:

* `E ν_n(ℂ) = 1`, `E ν_n(ℂ)² ≤ M`, `E I_b(ν_n) ≤ M` (`perfNu_moments`);
* `ν_n` is finite, measurable in `ω`, supported in `K` and in the random closed set
  `perfFj k ω = closure ⋃_{m ≥ k} ⋃_{z ∈ 𝒟*_m(ω)} S_m(z)` for `n ≥ k`.

The probabilistic input enters only through the two hypotheses, so the statements can be used on the
completed probability space (events are only null measurable for a version `H`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal NNReal

namespace LQGMetricKPZ

open Internal

section kernel

lemma rieszKernel_zero_of_pos {c : ℝ} (hc : 0 < c) : rieszKernel c 0 = ⊤ := by
  unfold rieszKernel
  simp only [nnnorm_zero, ENNReal.coe_zero]
  exact ENNReal.zero_rpow_of_neg (by linarith)

lemma rieszKernel_mul_rieszKernel {c b : ℝ} (hc : 0 < c) (hb : 0 < b) (u : ℂ) :
    rieszKernel c u * rieszKernel b u = rieszKernel (c + b) u := by
  by_cases hu : u = 0
  · subst hu
    rw [rieszKernel_zero_of_pos hc, rieszKernel_zero_of_pos hb,
      rieszKernel_zero_of_pos (add_pos hc hb)]
    simp
  · rw [rieszKernel_eq_ofReal c hu, rieszKernel_eq_ofReal b hu, rieszKernel_eq_ofReal _ hu,
      ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (norm_pos_iff.2 hu), neg_add]

end kernel

variable {Ω : Type*} [MeasurableSpace Ω]

/-- the random measure `ν_n` of GHM §4 / HMP §3 for the compact set `K` and the measure `μ` -/
def perfNu (H : ℝ → ℂ → Ω → ℝ) (α : ℝ) (P : Measure Ω) (μ : Measure ℂ) (K : Set ℂ) (n : ℕ) :
    Ω → Measure ℂ :=
  nuMeasure P (perfEn H α n) (perfSqH n) (perfDfin K n) μ

/-- the random closed sets `F_k(ω) = closure ⋃_{m ≥ k} ⋃_{z ∈ 𝒟*_m(ω)} S_m(z)` -/
def perfFj (H : ℝ → ℂ → Ω → ℝ) (α : ℝ) (K : Set ℂ) (k : ℕ) (ω : Ω) : Set ℂ :=
  closure (⋃ m ∈ Ici k, ⋃ z ∈ perfDstar H α K m ω, perfSqC m z)

lemma isClosed_perfFj (H : ℝ → ℂ → Ω → ℝ) (α : ℝ) (K : Set ℂ) (k : ℕ) (ω : Ω) :
    IsClosed (perfFj H α K k ω) := isClosed_closure

section props

variable {H : ℝ → ℂ → Ω → ℝ} {α : ℝ} {P : Measure Ω} {μ : Measure ℂ} {K : Set ℂ} {n : ℕ}

lemma measurable_perfNu (hEm : ∀ z, MeasurableSet (perfEn H α n z)) :
    Measurable (perfNu H α P μ K n) :=
  measurable_nuMeasure (fun z _ => hEm z) (fun z _ => measurableSet_perfSqH n z)

lemma isFiniteMeasure_perfNu [IsFiniteMeasure μ] (hP : ∀ z, P (perfEn H α n z) ≠ 0) (ω : Ω) :
    IsFiniteMeasure (perfNu H α P μ K n ω) :=
  isFiniteMeasure_nuMeasure (fun z _ => hP z) (fun z _ => measurableSet_perfSqH n z) ω

lemma perfNu_compl_eq_zero (hKm : MeasurableSet K) (hμ : μ Kᶜ = 0) (ω : Ω) :
    perfNu H α P μ K n ω Kᶜ = 0 :=
  nuMeasure_compl_eq_zero_of_null (fun z _ => measurableSet_perfSqH n z) hKm hμ ω

lemma perfNu_compl_perfFj (hEm : ∀ z, MeasurableSet (perfEn H α n z)) {k : ℕ} (hk : k ≤ n)
    (ω : Ω) : perfNu H α P μ K n ω (perfFj H α K k ω)ᶜ = 0 := by
  refine nuMeasure_compl_eq_zero_of_support (fun z _ => hEm z)
    (fun z _ => measurableSet_perfSqH n z) (isClosed_perfFj H α K k ω).measurableSet ω ?_
  intro z hz hω
  have hsub : perfSqH n z ⊆ perfFj H α K k ω := by
    intro x hx
    apply subset_closure
    simp only [mem_iUnion]
    exact ⟨n, mem_Ici.2 hk, z, ⟨mem_perfDfin.1 hz, hω⟩, perfSqH_subset_perfSqC n z hx⟩
  have : (perfFj H α K k ω)ᶜ ∩ perfSqH n z = ∅ :=
    eq_empty_of_subset_empty fun x hx => hx.1 (hsub hx.2)
  rw [this]; simp

lemma lintegral_perfNu_univ [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    (hEm : ∀ z, MeasurableSet (perfEn H α n z)) (hP : ∀ z, P (perfEn H α n z) ≠ 0)
    (hK : K ⊆ perfUnitHalfOpen) (hμ : μ Kᶜ = 0) :
    ∫⁻ ω, perfNu H α P μ K n ω univ ∂P = 1 := by
  have hS : ∀ z ∈ perfDfin K n, MeasurableSet (perfSqH n z) := fun z _ => measurableSet_perfSqH n z
  unfold perfNu
  rw [lintegral_nuMeasure_univ (fun z _ => hEm z) hS (fun z _ => hP z)]
  rw [sum_measure_eq_of_cover hS (perfDfin_pairwiseDisjoint K n)]
  · simp
  · exact measure_mono_null (compl_subset_compl.2 (subset_biUnion_perfSqH hK n)) hμ

end props

section moments

variable {H : ℝ → ℂ → Ω → ℝ} {α : ℝ} {P : Measure Ω} {μ : Measure ℂ} {K : Set ℂ} {n : ℕ}
  {c C : ℝ}

/-- the pair bound in the form needed by `lintegral_nuMeasure_double_le` -/
lemma perfNu_double_le [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    (hEm : ∀ z, MeasurableSet (perfEn H α n z)) (hP : ∀ z, P (perfEn H α n z) ≠ 0)
    (hpair : ∀ z ∈ perfGrid n, ∀ w ∈ perfGrid n, ∀ x ∈ perfSqC n z, ∀ y ∈ perfSqC n w,
      P (perfEn H α n z ∩ perfEn H α n w) ≤
        ENNReal.ofReal C * (rieszKernel c (x - y) + 1) * (P (perfEn H α n z) * P (perfEn H α n w)))
    {g : ℂ → ℂ → ℝ≥0∞} (hg : Measurable (Function.uncurry g)) :
    ∫⁻ ω, ∫⁻ x, ∫⁻ y, g x y ∂(perfNu H α P μ K n ω) ∂(perfNu H α P μ K n ω) ∂P ≤
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal C * (rieszKernel c (x - y) + 1) * g x y ∂μ ∂μ := by
  have hBm : Measurable (Function.uncurry fun x y : ℂ =>
      ENNReal.ofReal C * (rieszKernel c (x - y) + 1)) :=
    (((measurable_rieszKernel c).comp (measurable_fst.sub measurable_snd)).add_const 1).const_mul _
  refine lintegral_nuMeasure_double_le (B := fun x y => ENNReal.ofReal C * (rieszKernel c (x - y) + 1))
    (fun z _ => hEm z) (fun z _ => measurableSet_perfSqH n z) (perfDfin_pairwiseDisjoint K n)
    (fun z _ => hP z) hg (hBm.mul hg) ?_
  intro z hz w hw x hx y hy
  exact hpair z (mem_perfDfin.1 hz).1 w (mem_perfDfin.1 hw).1 x (perfSqH_subset_perfSqC n z hx) y
    (perfSqH_subset_perfSqC n w hy)

/-- `E ν_n(ℂ)² ≤ C (energy_c μ + 1)` -/
theorem perfNu_second_moment_le [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    (hEm : ∀ z, MeasurableSet (perfEn H α n z)) (hP : ∀ z, P (perfEn H α n z) ≠ 0)
    (hpair : ∀ z ∈ perfGrid n, ∀ w ∈ perfGrid n, ∀ x ∈ perfSqC n z, ∀ y ∈ perfSqC n w,
      P (perfEn H α n z ∩ perfEn H α n w) ≤
        ENNReal.ofReal C * (rieszKernel c (x - y) + 1) * (P (perfEn H α n z) * P (perfEn H α n w))) :
    ∫⁻ ω, (perfNu H α P μ K n ω univ) ^ 2 ∂P ≤ ENNReal.ofReal C * (energy c μ + 1) := by
  have h := perfNu_double_le (K := K) (μ := μ) hEm hP hpair (g := fun _ _ => 1) measurable_const
  have e1 : ∀ ω, ∫⁻ x, ∫⁻ y, (1 : ℝ≥0∞) ∂(perfNu H α P μ K n ω) ∂(perfNu H α P μ K n ω) =
      (perfNu H α P μ K n ω univ) ^ 2 := by
    intro ω
    simp [lintegral_const, sq]
  simp_rw [e1] at h
  refine h.trans (le_of_eq ?_)
  have hk : ∀ x : ℂ, Measurable fun y : ℂ => rieszKernel c (x - y) := fun x =>
    (measurable_rieszKernel c).comp (measurable_const.sub measurable_id)
  have e2 : ∀ x : ℂ, ∫⁻ y, ENNReal.ofReal C * (rieszKernel c (x - y) + 1) * 1 ∂μ =
      ENNReal.ofReal C * (∫⁻ y, rieszKernel c (x - y) ∂μ + 1) := by
    intro x
    simp_rw [mul_one]
    rw [lintegral_const_mul _ ((hk x).add_const 1), lintegral_add_right _ measurable_const]
    simp
  simp_rw [e2]
  rw [lintegral_const_mul _ (by
    have := (measurable_rieszKernel c).comp (measurable_fst.sub measurable_snd)
    exact (this.lintegral_prod_right' (ν := μ)).add_const 1), lintegral_add_right _ measurable_const]
  simp [energy]

/-- `E I_b(ν_n) ≤ C (energy_{c+b} μ + energy_b μ)` -/
theorem perfNu_energy_le [IsProbabilityMeasure P] [IsProbabilityMeasure μ] {b : ℝ}
    (hb : 0 < b) (hc : 0 < c)
    (hEm : ∀ z, MeasurableSet (perfEn H α n z)) (hP : ∀ z, P (perfEn H α n z) ≠ 0)
    (hpair : ∀ z ∈ perfGrid n, ∀ w ∈ perfGrid n, ∀ x ∈ perfSqC n z, ∀ y ∈ perfSqC n w,
      P (perfEn H α n z ∩ perfEn H α n w) ≤
        ENNReal.ofReal C * (rieszKernel c (x - y) + 1) * (P (perfEn H α n z) * P (perfEn H α n w))) :
    ∫⁻ ω, energy b (perfNu H α P μ K n ω) ∂P ≤
      ENNReal.ofReal C * (energy (c + b) μ + energy b μ) := by
  have hgm : Measurable (Function.uncurry fun x y : ℂ => rieszKernel b (x - y)) :=
    (measurable_rieszKernel b).comp (measurable_fst.sub measurable_snd)
  have h := perfNu_double_le (K := K) (μ := μ) hEm hP hpair hgm
  refine h.trans (le_of_eq ?_)
  have hk : ∀ (a : ℝ) (x : ℂ), Measurable fun y : ℂ => rieszKernel a (x - y) := fun a x =>
    (measurable_rieszKernel a).comp (measurable_const.sub measurable_id)
  have e1 : ∀ x y : ℂ, ENNReal.ofReal C * (rieszKernel c (x - y) + 1) * rieszKernel b (x - y) =
      ENNReal.ofReal C * (rieszKernel (c + b) (x - y) + rieszKernel b (x - y)) := by
    intro x y
    rw [mul_assoc, add_mul, rieszKernel_mul_rieszKernel hc hb, one_mul]
  simp_rw [e1]
  have e2 : ∀ x : ℂ, ∫⁻ y, ENNReal.ofReal C * (rieszKernel (c + b) (x - y) +
      rieszKernel b (x - y)) ∂μ = ENNReal.ofReal C * (∫⁻ y, rieszKernel (c + b) (x - y) ∂μ +
      ∫⁻ y, rieszKernel b (x - y) ∂μ) := by
    intro x
    have hsum : Measurable fun y : ℂ => rieszKernel (c + b) (x - y) + rieszKernel b (x - y) :=
      (hk _ x).add (hk b x)
    rw [lintegral_const_mul _ hsum, lintegral_add_left (hk _ x)]
  simp_rw [e2]
  have hm : ∀ a : ℝ, Measurable fun x : ℂ => ∫⁻ y, rieszKernel a (x - y) ∂μ := fun a =>
    ((measurable_rieszKernel a).comp (measurable_fst.sub measurable_snd)).lintegral_prod_right'
  have hsum : Measurable fun x : ℂ => ∫⁻ y, rieszKernel (c + b) (x - y) ∂μ +
      ∫⁻ y, rieszKernel b (x - y) ∂μ := (hm _).add (hm b)
  rw [lintegral_const_mul _ hsum, lintegral_add_left (hm _)]
  rfl

end moments

end LQGMetricKPZ
