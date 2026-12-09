import LQGMetricKPZ.Infrastructure.Energy.Basic
import LQGMetricKPZ.Infrastructure.Energy.Measurability

/-!
# Packet T3a: the random measures `ν_n`, abstract form (G-A6b)

For a probability space `(Ω, P)`, events `E z` (`z ∈ D`, a finite family of "centres"), disjoint
measurable cells `S z ⊆ ℂ` and a finite measure `μ` on `ℂ`,
`nuMeasure P E S D μ ω = Σ_{z ∈ D} 1_{E z}(ω) / P(E z) • μ.restrict (S z)`.
Here we prove, from measurability of the events and `P (E z) ≠ 0`:

* finiteness and measurability in `ω` (for the Giry σ-algebra);
* support properties;
* the mean `E ν(ℂ) = μ(⋃ S z)`;
* the second-moment formula `E ∫∫ g dν dν = Σ_{z,w} (P(E z) P(E w))⁻¹ P(E z ∩ E w) ∫_{S z}∫_{S w} g`
  and the bound `E ∫∫ g dν dν ≤ ∫∫ B g dμ dμ` when `P(E z ∩ E w) ≤ B(x,y) P(E z) P(E w)` for `x ∈ S z`,
  `y ∈ S w`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ENNReal NNReal Set

namespace LQGMetricKPZ

variable {Ω : Type*} [MeasurableSpace Ω]

/-- the weight `1_{E z}(ω) / P(E z)` -/
def nuCoeff (P : Measure Ω) (E : ℂ → Set Ω) (z : ℂ) (ω : Ω) : ℝ≥0∞ :=
  (E z).indicator (fun _ => (P (E z))⁻¹) ω

/-- the random measure `ν = Σ_{z ∈ D} 1_{E z} / P(E z) • μ.restrict (S z)` -/
def nuMeasure (P : Measure Ω) (E : ℂ → Set Ω) (S : ℂ → Set ℂ) (D : Finset ℂ) (μ : Measure ℂ)
    (ω : Ω) : Measure ℂ :=
  ∑ z ∈ D, nuCoeff P E z ω • μ.restrict (S z)

section basic

variable {P : Measure Ω} {E : ℂ → Set Ω} {S : ℂ → Set ℂ} {D : Finset ℂ} {μ : Measure ℂ}

lemma measurable_nuCoeff (hE : ∀ z ∈ D, MeasurableSet (E z)) {z : ℂ} (hz : z ∈ D) :
    Measurable (nuCoeff P E z) :=
  measurable_const.indicator (hE z hz)

lemma nuCoeff_ne_top (hP : ∀ z ∈ D, P (E z) ≠ 0) {z : ℂ} (hz : z ∈ D) (ω : Ω) :
    nuCoeff P E z ω ≠ ⊤ := by
  unfold nuCoeff
  by_cases h : ω ∈ E z
  · rw [indicator_of_mem h]; exact ENNReal.inv_ne_top.2 (hP z hz)
  · rw [indicator_of_notMem h]; simp

lemma nuMeasure_apply (ω : Ω) {s : Set ℂ} (hs : MeasurableSet s)
    (hS : ∀ z ∈ D, MeasurableSet (S z)) :
    nuMeasure P E S D μ ω s = ∑ z ∈ D, nuCoeff P E z ω * μ (s ∩ S z) := by
  unfold nuMeasure
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [Measure.smul_apply, Measure.restrict_apply hs, smul_eq_mul]

lemma isFiniteMeasure_nuMeasure [IsFiniteMeasure μ] (hP : ∀ z ∈ D, P (E z) ≠ 0)
    (hS : ∀ z ∈ D, MeasurableSet (S z)) (ω : Ω) : IsFiniteMeasure (nuMeasure P E S D μ ω) := by
  refine ⟨?_⟩
  rw [nuMeasure_apply ω MeasurableSet.univ hS]
  refine ENNReal.sum_lt_top.2 fun z hz => ENNReal.mul_lt_top
    (lt_top_iff_ne_top.2 (nuCoeff_ne_top hP hz ω)) (measure_lt_top _ _)

lemma measurable_nuMeasure (hE : ∀ z ∈ D, MeasurableSet (E z))
    (hS : ∀ z ∈ D, MeasurableSet (S z)) : Measurable (nuMeasure P E S D μ) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp_rw [nuMeasure_apply _ hs hS]
  exact Finset.measurable_sum _ fun z hz => (measurable_nuCoeff hE hz).mul_const _

lemma nuMeasure_compl_eq_zero_of_support (hE : ∀ z ∈ D, MeasurableSet (E z))
    (hS : ∀ z ∈ D, MeasurableSet (S z)) {F : Set ℂ} (hF : MeasurableSet F) (ω : Ω)
    (h : ∀ z ∈ D, ω ∈ E z → μ (Fᶜ ∩ S z) = 0) : nuMeasure P E S D μ ω Fᶜ = 0 := by
  rw [nuMeasure_apply ω hF.compl hS]
  refine Finset.sum_eq_zero fun z hz => ?_
  by_cases hω : ω ∈ E z
  · rw [h z hz hω, mul_zero]
  · simp [nuCoeff, indicator_of_notMem hω]

lemma nuMeasure_compl_eq_zero_of_null (hS : ∀ z ∈ D, MeasurableSet (S z)) {K : Set ℂ}
    (hK : MeasurableSet K) (hμ : μ Kᶜ = 0) (ω : Ω) : nuMeasure P E S D μ ω Kᶜ = 0 := by
  rw [nuMeasure_apply ω hK.compl hS]
  refine Finset.sum_eq_zero fun z hz => ?_
  rw [measure_mono_null inter_subset_left hμ, mul_zero]

/-- the mean of the total mass -/
lemma lintegral_nuMeasure_univ [IsProbabilityMeasure P] (hE : ∀ z ∈ D, MeasurableSet (E z))
    (hS : ∀ z ∈ D, MeasurableSet (S z)) (hP : ∀ z ∈ D, P (E z) ≠ 0) :
    ∫⁻ ω, nuMeasure P E S D μ ω univ ∂P = ∑ z ∈ D, μ (S z) := by
  simp_rw [nuMeasure_apply _ MeasurableSet.univ hS, univ_inter]
  rw [lintegral_finsetSum _ fun z hz => (measurable_nuCoeff hE hz).mul_const _]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [lintegral_mul_const _ (measurable_nuCoeff hE hz)]
  have : ∫⁻ ω, nuCoeff P E z ω ∂P = 1 := by
    unfold nuCoeff
    rw [lintegral_indicator_const (hE z hz), mul_comm]
    exact ENNReal.mul_inv_cancel (hP z hz) (measure_ne_top _ _)
  rw [this, one_mul]

lemma sum_measure_eq_of_cover (hS : ∀ z ∈ D, MeasurableSet (S z))
    (hdisj : (D : Set ℂ).PairwiseDisjoint S) (hcov : μ (⋃ z ∈ D, S z)ᶜ = 0) :
    ∑ z ∈ D, μ (S z) = μ univ := by
  rw [← measure_biUnion_finset hdisj hS]
  have := measure_add_measure_compl (μ := μ) (s := ⋃ z ∈ D, S z)
    (D.measurableSet_biUnion hS)
  rwa [hcov, add_zero] at this

end basic

section double

variable {P : Measure Ω} {E : ℂ → Set Ω} {S : ℂ → Set ℂ} {D : Finset ℂ} {μ : Measure ℂ}

lemma lintegral_nuMeasure_inner (ω : Ω) (g : ℂ → ℂ → ℝ≥0∞) (x : ℂ) :
    ∫⁻ y, g x y ∂(nuMeasure P E S D μ ω) =
      ∑ w ∈ D, nuCoeff P E w ω * ∫⁻ y in S w, g x y ∂μ := by
  unfold nuMeasure
  rw [lintegral_finset_sum_measure]
  simp_rw [lintegral_smul_measure]
  rfl

lemma measurable_inner_set [SFinite μ] {g : ℂ → ℂ → ℝ≥0∞} (hg : Measurable (Function.uncurry g))
    (T : Set ℂ) : Measurable fun x => ∫⁻ y in T, g x y ∂μ :=
  hg.lintegral_prod_right' (ν := μ.restrict T)

lemma lintegral_nuMeasure_double [IsFiniteMeasure μ] (ω : Ω) {g : ℂ → ℂ → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) (hS : ∀ z ∈ D, MeasurableSet (S z)) :
    ∫⁻ x, ∫⁻ y, g x y ∂(nuMeasure P E S D μ ω) ∂(nuMeasure P E S D μ ω) =
      ∑ z ∈ D, ∑ w ∈ D, (nuCoeff P E z ω * nuCoeff P E w ω) *
        ∫⁻ x in S z, ∫⁻ y in S w, g x y ∂μ ∂μ := by
  simp_rw [lintegral_nuMeasure_inner]
  conv_lhs => unfold nuMeasure
  rw [lintegral_finset_sum_measure]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [lintegral_smul_measure, smul_eq_mul]
  rw [lintegral_finsetSum _ fun w hw => (measurable_inner_set hg (S w)).const_mul _]
  simp_rw [lintegral_const_mul _ (measurable_inner_set hg _)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  ring

lemma lintegral_nuCoeff_mul [IsProbabilityMeasure P] (hE : ∀ z ∈ D, MeasurableSet (E z)) {z w : ℂ}
    (hz : z ∈ D) (hw : w ∈ D) :
    ∫⁻ ω, nuCoeff P E z ω * nuCoeff P E w ω ∂P = (P (E z))⁻¹ * (P (E w))⁻¹ * P (E z ∩ E w) := by
  have : ∀ ω, nuCoeff P E z ω * nuCoeff P E w ω =
      (E z ∩ E w).indicator (fun _ => (P (E z))⁻¹ * (P (E w))⁻¹) ω := by
    intro ω
    unfold nuCoeff
    by_cases h1 : ω ∈ E z <;> by_cases h2 : ω ∈ E w <;>
      simp [indicator_of_mem, indicator_of_notMem, h1, h2]
  simp_rw [this]
  rw [lintegral_indicator_const ((hE z hz).inter (hE w hw))]

lemma lintegral_nuMeasure_double_expect [IsProbabilityMeasure P] [IsFiniteMeasure μ]
    (hE : ∀ z ∈ D, MeasurableSet (E z)) (hS : ∀ z ∈ D, MeasurableSet (S z)) {g : ℂ → ℂ → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) :
    ∫⁻ ω, ∫⁻ x, ∫⁻ y, g x y ∂(nuMeasure P E S D μ ω) ∂(nuMeasure P E S D μ ω) ∂P =
      ∑ z ∈ D, ∑ w ∈ D, ((P (E z))⁻¹ * (P (E w))⁻¹ * P (E z ∩ E w)) *
        ∫⁻ x in S z, ∫⁻ y in S w, g x y ∂μ ∂μ := by
  simp_rw [lintegral_nuMeasure_double _ hg hS]
  rw [lintegral_finsetSum (μ := P) D (f := fun z ω => ∑ w ∈ D, (nuCoeff P E z ω * nuCoeff P E w ω) *
      ∫⁻ x in S z, ∫⁻ y in S w, g x y ∂μ ∂μ) fun z hz => Finset.measurable_sum _ fun w hw =>
    ((measurable_nuCoeff hE hz).mul (measurable_nuCoeff hE hw)).mul_const _]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [lintegral_finsetSum (μ := P) D (f := fun w ω => (nuCoeff P E z ω * nuCoeff P E w ω) *
      ∫⁻ x in S z, ∫⁻ y in S w, g x y ∂μ ∂μ) fun w hw =>
    ((measurable_nuCoeff hE hz).mul (measurable_nuCoeff hE hw)).mul_const _]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [lintegral_mul_const (μ := P) (f := fun ω => nuCoeff P E z ω * nuCoeff P E w ω) _
    ((measurable_nuCoeff hE hz).mul (measurable_nuCoeff hE hw)),
    lintegral_nuCoeff_mul hE hz hw]

lemma ratio_le_of_pair_le {a b c B : ℝ≥0∞} (ha0 : a ≠ 0) (ha : a ≠ ⊤) (hb0 : b ≠ 0) (hb : b ≠ ⊤)
    (h : c ≤ B * (a * b)) : a⁻¹ * b⁻¹ * c ≤ B := by
  calc a⁻¹ * b⁻¹ * c ≤ a⁻¹ * b⁻¹ * (B * (a * b)) := by gcongr
    _ = B * ((a⁻¹ * a) * (b⁻¹ * b)) := by ring
    _ = B := by rw [ENNReal.inv_mul_cancel ha0 ha, ENNReal.inv_mul_cancel hb0 hb]; simp

/-- **Second-moment bound.** -/
theorem lintegral_nuMeasure_double_le [IsProbabilityMeasure P] [IsFiniteMeasure μ]
    (hE : ∀ z ∈ D, MeasurableSet (E z)) (hS : ∀ z ∈ D, MeasurableSet (S z))
    (hdisj : (D : Set ℂ).PairwiseDisjoint S) (hP : ∀ z ∈ D, P (E z) ≠ 0)
    {g B : ℂ → ℂ → ℝ≥0∞} (hg : Measurable (Function.uncurry g))
    (hBg : Measurable (Function.uncurry fun x y => B x y * g x y))
    (hpair : ∀ z ∈ D, ∀ w ∈ D, ∀ x ∈ S z, ∀ y ∈ S w,
      P (E z ∩ E w) ≤ B x y * (P (E z) * P (E w))) :
    ∫⁻ ω, ∫⁻ x, ∫⁻ y, g x y ∂(nuMeasure P E S D μ ω) ∂(nuMeasure P E S D μ ω) ∂P ≤
      ∫⁻ x, ∫⁻ y, B x y * g x y ∂μ ∂μ := by
  rw [lintegral_nuMeasure_double_expect hE hS hg]
  set h : ℂ → ℂ → ℝ≥0∞ := fun x y => B x y * g x y with hh
  have hterm : ∀ z ∈ D, ∀ w ∈ D, ((P (E z))⁻¹ * (P (E w))⁻¹ * P (E z ∩ E w)) *
      ∫⁻ x in S z, ∫⁻ y in S w, g x y ∂μ ∂μ ≤ ∫⁻ x in S z, ∫⁻ y in S w, h x y ∂μ ∂μ := by
    intro z hz w hw
    set r := (P (E z))⁻¹ * (P (E w))⁻¹ * P (E z ∩ E w)
    rw [← lintegral_const_mul _ (measurable_inner_set hg (S w))]
    refine setLIntegral_mono' (hS z hz) fun x hx => ?_
    have hgx : Measurable fun y => g x y := hg.comp (measurable_const.prodMk measurable_id)
    rw [← lintegral_const_mul r hgx]
    refine setLIntegral_mono' (hS w hw) fun y hy => ?_
    refine mul_le_mul' ?_ le_rfl
    exact ratio_le_of_pair_le (hP z hz) (measure_ne_top _ _) (hP w hw) (measure_ne_top _ _)
      (hpair z hz w hw x hx y hy)
  calc _ ≤ ∑ z ∈ D, ∑ w ∈ D, ∫⁻ x in S z, ∫⁻ y in S w, h x y ∂μ ∂μ :=
        Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun w hw => hterm z hz w hw
    _ = ∑ z ∈ D, ∫⁻ x in S z, ∑ w ∈ D, ∫⁻ y in S w, h x y ∂μ ∂μ := by
        refine Finset.sum_congr rfl fun z hz => ?_
        rw [lintegral_finsetSum _ fun w hw => measurable_inner_set hBg (S w)]
    _ ≤ ∑ z ∈ D, ∫⁻ x in S z, ∫⁻ y, h x y ∂μ ∂μ := by
        refine Finset.sum_le_sum fun z hz => ?_
        refine lintegral_mono fun x => ?_
        rw [← lintegral_biUnion_finset hdisj hS]
        exact setLIntegral_le_lintegral _ _
    _ = ∫⁻ x in ⋃ z ∈ D, S z, ∫⁻ y, h x y ∂μ ∂μ := (lintegral_biUnion_finset hdisj hS _).symm
    _ ≤ _ := setLIntegral_le_lintegral _ _

end double

end LQGMetricKPZ
