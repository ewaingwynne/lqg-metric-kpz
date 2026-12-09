import LQGMetricKPZ.Internal.CircleAvg.Modulus

/-!
# Packet G1, step 7: the probability form of the circle-average continuity modulus

GHM15 Lemma 3.13 is stated with a constant `C` chosen so that the bound holds with probability at
least `1 - η`.  The sets `{ω | ModBound H R β C ω}` are null-measurable (the parameter domain is
separable and `H` is continuous, so the bound is a countable intersection of a.e.-measurable
events), increasing in `C`, and exhaust a set of full measure by `circleAvg_modulus_ae`; continuity
from below gives `circleAvg_modulus_prob`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory LQGMetric LQGMetric.DFGPS Filter Topology
open scoped NNReal ENNReal

namespace LQGMetricKPZ.Internal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {h : Ω → DistC}
  {H : ℝ → ℂ → Ω → ℝ}

/-- The parameter domain of the modulus: `(z, z', ε, ε')`. -/
def modDomain (R : ℝ) : Set (ℂ × ℂ × ℝ × ℝ) :=
  {q | ‖q.1‖ ≤ R ∧ ‖q.2.1‖ ≤ R ∧ 0 < q.2.2.1 ∧ q.2.2.1 ≤ 1 ∧ 0 < q.2.2.2 ∧ q.2.2.2 ≤ 1 ∧
    q.2.2.1 / q.2.2.2 ∈ Set.Icc (1 / 2 : ℝ) 2}

/-- The modulus bound with constant `C` at a sample point. -/
def ModBound (H : ℝ → ℂ → Ω → ℝ) (R β C : ℝ) (ω : Ω) : Prop :=
  ∀ q ∈ modDomain R,
    |H q.2.2.1 q.1 ω - H q.2.2.2 q.2.1 ω| ≤
      C * (‖q.1 - q.2.1‖ + |q.2.2.1 - q.2.2.2|) ^ β / Real.sqrt q.2.2.1

lemma ModBound.mono {R β C C' : ℝ} {ω : Ω} (h : ModBound H R β C ω) (hC : C ≤ C') :
    ModBound H R β C' ω := fun q hq => (h q hq).trans (by
  have : 0 ≤ (‖q.1 - q.2.1‖ + |q.2.2.1 - q.2.2.2|) ^ β / Real.sqrt q.2.2.1 := by positivity
  calc C * (‖q.1 - q.2.1‖ + |q.2.2.1 - q.2.2.2|) ^ β / Real.sqrt q.2.2.1
      = C * ((‖q.1 - q.2.1‖ + |q.2.2.1 - q.2.2.2|) ^ β / Real.sqrt q.2.2.1) := by ring
    _ ≤ C' * ((‖q.1 - q.2.1‖ + |q.2.2.1 - q.2.2.2|) ^ β / Real.sqrt q.2.2.1) := by gcongr
    _ = _ := by ring)

lemma continuousOn_modPhi (hH : IsCircleAvgVersion h P H) (R β C : ℝ) (hβ : 0 ≤ β) (ω : Ω) :
    ContinuousOn (fun q : ℂ × ℂ × ℝ × ℝ =>
      |H q.2.2.1 q.1 ω - H q.2.2.2 q.2.1 ω| -
        C * (‖q.1 - q.2.1‖ + |q.2.2.1 - q.2.2.2|) ^ β / Real.sqrt q.2.2.1) (modDomain R) := by
  have f1 : ContinuousOn (fun q : ℂ × ℂ × ℝ × ℝ => H q.2.2.1 q.1 ω) (modDomain R) := by
    have hc : ContinuousOn (fun q : ℂ × ℂ × ℝ × ℝ => (q.2.2.1, q.1)) (modDomain R) := by fun_prop
    exact (hH.cont ω).comp hc (fun q hq => ⟨hq.2.2.1, Set.mem_univ _⟩)
  have f2 : ContinuousOn (fun q : ℂ × ℂ × ℝ × ℝ => H q.2.2.2 q.2.1 ω) (modDomain R) := by
    have hc : ContinuousOn (fun q : ℂ × ℂ × ℝ × ℝ => (q.2.2.2, q.2.1)) (modDomain R) := by fun_prop
    exact (hH.cont ω).comp hc (fun q hq => ⟨hq.2.2.2.2.1, Set.mem_univ _⟩)
  have f3 : Continuous fun q : ℂ × ℂ × ℝ × ℝ =>
      C * (‖q.1 - q.2.1‖ + |q.2.2.1 - q.2.2.2|) ^ β := by
    refine continuous_const.mul (Continuous.rpow_const (by fun_prop) fun _ => Or.inr hβ)
  refine (f1.sub f2).abs.sub (f3.continuousOn.div (by fun_prop) fun q hq => ?_)
  exact (Real.sqrt_pos.2 hq.2.2.1).ne'

lemma modBound_of_countable (hH : IsCircleAvgVersion h P H) {R β C : ℝ} (hβ : 0 ≤ β)
    {t : Set (ℂ × ℂ × ℝ × ℝ)} (htD : t ⊆ modDomain R) (hcl : modDomain R ⊆ closure t) {ω : Ω}
    (hω : ∀ q ∈ t, |H q.2.2.1 q.1 ω - H q.2.2.2 q.2.1 ω| ≤
      C * (‖q.1 - q.2.1‖ + |q.2.2.1 - q.2.2.2|) ^ β / Real.sqrt q.2.2.1) :
    ModBound H R β C ω := by
  intro q hq
  obtain ⟨x, hxt, hxq⟩ := mem_closure_iff_seq_limit.1 (hcl hq)
  have hΦ := continuousOn_modPhi hH R β C hβ ω
  have hlim : Tendsto (fun n => (fun q : ℂ × ℂ × ℝ × ℝ =>
      |H q.2.2.1 q.1 ω - H q.2.2.2 q.2.1 ω| -
        C * (‖q.1 - q.2.1‖ + |q.2.2.1 - q.2.2.2|) ^ β / Real.sqrt q.2.2.1) (x n)) atTop
      (𝓝 ((fun q : ℂ × ℂ × ℝ × ℝ =>
      |H q.2.2.1 q.1 ω - H q.2.2.2 q.2.1 ω| -
        C * (‖q.1 - q.2.1‖ + |q.2.2.1 - q.2.2.2|) ^ β / Real.sqrt q.2.2.1) q)) :=
    (hΦ q hq).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hxq, Eventually.of_forall fun n => htD (hxt n)⟩)
  have := le_of_tendsto' hlim fun n => sub_nonpos.2 (hω (x n) (hxt n))
  exact sub_nonpos.1 this

lemma aemeasurable_version (hh : IsWholePlaneGFF h P) (hH : IsCircleAvgVersion h P H) {r : ℝ}
    (hr : 0 < r) (z : ℂ) : AEMeasurable (fun ω => H r z ω) P :=
  ((measurable_circleAvg_left r z).comp hh.measurable).aemeasurable.congr (hH.ae_eq r hr z).symm

lemma nullMeasurableSet_modBound (hh : IsWholePlaneGFF h P) (hH : IsCircleAvgVersion h P H)
    (R : ℝ) {β : ℝ} (hβ : 0 ≤ β) (C : ℝ) : NullMeasurableSet {ω | ModBound H R β C ω} P := by
  obtain ⟨t, htc, htD, hcl⟩ := TopologicalSpace.exists_countable_dense_subset (modDomain R)
  have hset : {ω | ModBound H R β C ω} = ⋂ q ∈ t, {ω | |H q.2.2.1 q.1 ω - H q.2.2.2 q.2.1 ω| ≤
      C * (‖q.1 - q.2.1‖ + |q.2.2.1 - q.2.2.2|) ^ β / Real.sqrt q.2.2.1} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun hω q hq => hω q (htD hq), fun hω => modBound_of_countable hH hβ htD hcl hω⟩
  rw [hset]
  refine NullMeasurableSet.biInter htc fun q hq => ?_
  have hq' := htD hq
  have h1 := aemeasurable_version hh hH hq'.2.2.1 q.1
  have h2 := aemeasurable_version hh hH hq'.2.2.2.2.1 q.2.1
  exact (continuous_abs.measurable.comp_aemeasurable (h1.sub h2)).nullMeasurableSet_preimage
    (measurableSet_Iic (a :=
    C * (‖q.1 - q.2.1‖ + |q.2.2.1 - q.2.2.2|) ^ β / Real.sqrt q.2.2.1))

/-- **Circle-average continuity modulus, literal GHM form.** For every `η > 0` there is a constant
`C` such that the modulus bound with constant `C` fails with probability at most `η`
(outer measure; the bad set is in fact null-measurable). -/
theorem circleAvg_modulus_prob (hh : IsWholePlaneGFF h P) (hH : IsCircleAvgVersion h P H)
    {R : ℝ} (hR : 0 < R) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 2) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ C : ℝ, P {ω | ¬ ModBound H R β C ω} ≤ η := by
  have : IsProbabilityMeasure P := hh.gaussian.isProbabilityMeasure
  by_cases hη1 : 1 ≤ η
  · exact ⟨0, (prob_le_one).trans hη1⟩
  push Not at hη1
  set G : ℕ → Set Ω := fun n => {ω | ModBound H R β (n : ℝ) ω} with hG
  have hmono : Monotone G := fun n m hnm ω hω => hω.mono (by exact_mod_cast hnm)
  have hae := circleAvg_modulus_ae hh hH hR hβ0 hβ1
  have hU : P (⋃ n, G n) = 1 := by
    refine le_antisymm prob_le_one ?_
    have hnull : P (⋃ n, G n)ᶜ = 0 := by
      refine measure_mono_null ?_ (ae_iff.1 hae)
      intro ω hω hex
      apply hω
      obtain ⟨C, hC⟩ := hex
      obtain ⟨n, hn⟩ := exists_nat_ge C
      exact Set.mem_iUnion.2 ⟨n, ModBound.mono (fun q hq => hC q.1 q.2.1 (hq.1) (hq.2.1) q.2.2.1
        q.2.2.2 hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2.1 hq.2.2.2.2.2.1 hq.2.2.2.2.2.2) hn⟩
    calc (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
      _ ≤ P (⋃ n, G n) + P (⋃ n, G n)ᶜ := by
        refine le_trans (measure_mono ?_) (measure_union_le _ _)
        intro ω _
        by_cases h : ω ∈ ⋃ n, G n
        · exact Or.inl h
        · exact Or.inr h
      _ = P (⋃ n, G n) := by rw [hnull, add_zero]
  have htend := tendsto_measure_iUnion_atTop (μ := P) hmono
  rw [hU] at htend
  have hev : ∀ᶠ n in atTop, 1 - η < (P ∘ G) n :=
    htend.eventually (lt_mem_nhds (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hη.ne'))
  obtain ⟨n, hn⟩ := hev.exists
  refine ⟨n, ?_⟩
  have hnm : NullMeasurableSet (G n) P := nullMeasurableSet_modBound hh hH R hβ0.le (n : ℝ)
  have : {ω | ¬ ModBound H R β (n : ℝ) ω} = (G n)ᶜ := rfl
  rw [this, measure_compl₀ hnm (measure_ne_top _ _), measure_univ]
  have h1 : 1 < (P ∘ G) n + η := (ENNReal.sub_lt_iff_lt_right (ne_top_of_lt hη1) hη1.le).1 hn
  exact tsub_le_iff_right.2 (by rw [add_comm]; exact h1.le)

lemma modBound_iff {R β C : ℝ} {ω : Ω} :
    ModBound H R β C ω ↔ ∀ z z' : ℂ, ‖z‖ ≤ R → ‖z'‖ ≤ R → ∀ ε ε' : ℝ, 0 < ε → ε ≤ 1 → 0 < ε' →
      ε' ≤ 1 → ε / ε' ∈ Set.Icc (1 / 2 : ℝ) 2 →
      |H ε z ω - H ε' z' ω| ≤ C * (‖z - z'‖ + |ε - ε'|) ^ β / Real.sqrt ε := by
  constructor
  · intro h z z' hz hz' ε ε' h1 h2 h3 h4 h5
    exact h (z, z', ε, ε') ⟨hz, hz', h1, h2, h3, h4, h5⟩
  · intro h q hq
    exact h q.1 q.2.1 hq.1 hq.2.1 q.2.2.1 q.2.2.2 hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2.1
      hq.2.2.2.2.2.1 hq.2.2.2.2.2.2

/-- Literal form of `circleAvg_modulus_prob`. -/
theorem circleAvg_modulus_prob_explicit (hh : IsWholePlaneGFF h P) (hH : IsCircleAvgVersion h P H)
    {R : ℝ} (hR : 0 < R) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 2) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ C : ℝ, P {ω | ¬ ∀ z z' : ℂ, ‖z‖ ≤ R → ‖z'‖ ≤ R → ∀ ε ε' : ℝ, 0 < ε → ε ≤ 1 → 0 < ε' →
      ε' ≤ 1 → ε / ε' ∈ Set.Icc (1 / 2 : ℝ) 2 →
      |H ε z ω - H ε' z' ω| ≤ C * (‖z - z'‖ + |ε - ε'|) ^ β / Real.sqrt ε} ≤ η := by
  obtain ⟨C, hC⟩ := circleAvg_modulus_prob hh hH hR hβ0 hβ1 hη
  exact ⟨C, by simpa only [modBound_iff] using hC⟩

/-- The a.s. modulus for a normalized whole-plane GFF. -/
theorem circleAvg_modulus_ae_normalized (hh : IsNormalizedWPGFF h P)
    (hH : IsCircleAvgVersion h P H) {R : ℝ} (hR : 0 < R) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 2) :
    ∀ᵐ ω ∂P, ∃ C : ℝ, ModBound H R β C ω := by
  filter_upwards [circleAvg_modulus_ae hh.1 hH hR hβ0 hβ1] with ω ⟨C, hC⟩
  exact ⟨C, modBound_iff.2 hC⟩

/-- The probability form for a normalized whole-plane GFF. -/
theorem circleAvg_modulus_prob_normalized (hh : IsNormalizedWPGFF h P)
    (hH : IsCircleAvgVersion h P H) {R : ℝ} (hR : 0 < R) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    {η : ℝ≥0∞} (hη : 0 < η) : ∃ C : ℝ, P {ω | ¬ ModBound H R β C ω} ≤ η :=
  circleAvg_modulus_prob hh.1 hH hR hβ0 hβ1 hη

end LQGMetricKPZ.Internal
