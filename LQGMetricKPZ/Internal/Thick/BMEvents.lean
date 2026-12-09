import LQGMetricKPZ.Internal.Thick.BMBasic
import QuantumZipper.Proofs.Probability.BMLLN

/-!
# Packet T1: tube events of a Brownian motion, rational-time form, path laws

For a Brownian motion `B` with continuous paths, a set of times `J ⊆ [0, ∞)` which is in the
closure of its rational points and continuous `f g : ℝ → ℝ`, the tube event
`bmEv B J f g = {ω | ∀ s ∈ J, |B s ω - f s| ≤ g s}` equals the event
`{ω | ratPath B ω ∈ ratSet J f g}` that only uses rational times (so it is measurable, and its
probability only depends on the law of `B`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open QuantumZipper.BMLLN

namespace LQGMetricKPZ.Internal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The tube event `{ω | ∀ s ∈ J, |B_s - f s| ≤ g s}` (continuum of times). -/
def bmEv (B : ℝ≥0 → Ω → ℝ) (J : Set ℝ) (f g : ℝ → ℝ) : Set Ω :=
  {ω | ∀ s : ℝ≥0, (s : ℝ) ∈ J → |B s ω - f s| ≤ g s}

/-- The same condition on rational times only, as a set of rational-time paths. -/
def ratSet (J : Set ℝ) (f g : ℝ → ℝ) : Set (ℚ → ℝ) :=
  {y | ∀ q : ℚ, (q : ℝ) ∈ J → |y q - f q| ≤ g q}

/-- `J` is a set of nonnegative times lying in the closure of its rational points. -/
def RatDense (J : Set ℝ) : Prop :=
  J ⊆ Ici 0 ∧ J ⊆ closure {t | t ∈ J ∧ ∃ q : ℚ, (q : ℝ) = t}

lemma ratDense_Icc {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : RatDense (Icc a b) := by
  refine ⟨fun t ht => ha.trans ht.1, ?_⟩
  have h1 : Ioo a b ⊆ closure (Ioo a b ∩ range ((↑) : ℚ → ℝ)) :=
    Dense.open_subset_closure_inter Rat.isDenseEmbedding_coe_real.dense isOpen_Ioo
  have h2 : closure (Ioo a b) ⊆ closure {t : ℝ | t ∈ Icc a b ∧ ∃ q : ℚ, (q : ℝ) = t} :=
    closure_minimal (h1.trans (closure_mono fun t ⟨ht, q, hq⟩ => ⟨⟨ht.1.le, ht.2.le⟩, q, hq⟩))
      isClosed_closure
  rwa [closure_Ioo hab.ne] at h2

lemma ratDense_Ici {a : ℝ} (ha : 0 ≤ a) : RatDense (Ici a) := by
  refine ⟨fun t ht => ha.trans ht, ?_⟩
  have h1 : Ioi a ⊆ closure (Ioi a ∩ range ((↑) : ℚ → ℝ)) :=
    Dense.open_subset_closure_inter Rat.isDenseEmbedding_coe_real.dense isOpen_Ioi
  have h2 : closure (Ioi a) ⊆ closure {t : ℝ | t ∈ Ici a ∧ ∃ q : ℚ, (q : ℝ) = t} :=
    closure_minimal (h1.trans (closure_mono fun t ⟨ht, q, hq⟩ => ⟨(show a ≤ t from ht.le), q, hq⟩))
      isClosed_closure
  rwa [closure_Ioi] at h2

lemma measurableSet_ratSet (J : Set ℝ) (f g : ℝ → ℝ) : MeasurableSet (ratSet J f g) := by
  have : ratSet J f g = ⋂ q : ℚ, {y : ℚ → ℝ | (q : ℝ) ∈ J → |y q - f q| ≤ g q} := by
    ext y; simp [ratSet]
  rw [this]
  refine MeasurableSet.iInter fun q => ?_
  by_cases hq : (q : ℝ) ∈ J
  · simp only [hq, true_implies]
    exact measurableSet_le (continuous_abs.measurable.comp
      ((measurable_pi_apply q).sub measurable_const)) measurable_const
  · simp [hq]

omit [MeasurableSpace Ω] in
/-- For continuous paths the tube event only depends on rational times. -/
theorem bmEv_eq_rat (hB : ∀ ω, Continuous fun t => B t ω) {J : Set ℝ} (hJ : RatDense J)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    bmEv B J f g = {ω | ratPath B ω ∈ ratSet J f g} := by
  ext ω
  simp only [bmEv, ratSet, ratPath, Set.mem_ofPred_eq]
  constructor
  · intro h q hq
    have h0 : (0 : ℝ) ≤ q := hJ.1 hq
    have := h (q : ℝ).toNNReal (by simpa [Real.coe_toNNReal _ h0] using hq)
    simpa [Real.coe_toNNReal _ h0] using this
  · intro h s hs
    set G : ℝ → ℝ := fun t => g t - |B t.toNNReal ω - f t| with hG
    have hGc : Continuous G :=
      hg.sub (((hB ω).comp continuous_real_toNNReal).sub hf).abs
    have hZ : IsClosed {t | 0 ≤ G t} := isClosed_le continuous_const hGc
    have hsub : {t | t ∈ J ∧ ∃ q : ℚ, (q : ℝ) = t} ⊆ {t | 0 ≤ G t} := by
      rintro t ⟨ht, q, rfl⟩
      simpa [hG, sub_nonneg] using h q ht
    have := (closure_minimal hsub hZ) (hJ.2 hs)
    simpa [hG, sub_nonneg] using this

/-- The law of a Brownian motion on rational times does not depend on the space. -/
theorem CtsBM.prob_ratPath_eq {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {B' : ℝ≥0 → Ω' → ℝ} (hB : CtsBM B P) (hB' : CtsBM B' P') {S : Set (ℚ → ℝ)}
    (hS : MeasurableSet S) :
    P {ω | ratPath B ω ∈ S} = P' {ω | ratPath B' ω ∈ S} := by
  have h := map_ratPath_eq hB.bm hB'.bm
  have e1 := Measure.map_apply_of_aemeasurable (aemeasurable_ratPath hB.bm) hS
  have e2 := Measure.map_apply_of_aemeasurable (aemeasurable_ratPath hB'.bm) hS
  rw [h] at e1
  exact e1.symm.trans e2

/-- Equality of the probabilities of tube events of two Brownian motions. -/
theorem CtsBM.prob_bmEv_eq {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {B' : ℝ≥0 → Ω' → ℝ} (hB : CtsBM B P) (hB' : CtsBM B' P') {J : Set ℝ} (hJ : RatDense J)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    P (bmEv B J f g) = P' (bmEv B' J f g) := by
  rw [bmEv_eq_rat hB.cont hJ hf hg, bmEv_eq_rat hB'.cont hJ hf hg]
  exact hB.prob_ratPath_eq hB' (measurableSet_ratSet J f g)

lemma CtsBM.measurableSet_bmEv (hB : CtsBM B P) {J : Set ℝ} (hJ : RatDense J)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) : MeasurableSet (bmEv B J f g) := by
  rw [bmEv_eq_rat hB.cont hJ hf hg]
  exact (measurable_pi_iff.2 fun q => hB.meas _) (measurableSet_ratSet J f g)

end LQGMetricKPZ.Internal
