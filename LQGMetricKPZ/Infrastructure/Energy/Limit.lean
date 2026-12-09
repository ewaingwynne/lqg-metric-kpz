import LQGMetricKPZ.Infrastructure.Energy.Basic

/-!
# Weak-limit extraction (deterministic core of G-A7)

If probability measures `μ k` on `ℂ` are supported on a compact `K`, have `b`-energy `≤ E`, and
`μ k` eventually lives on each closed set `F j`, then some weak limit `π` of a subsequence is a
probability measure with `π (⋂ F j) = 1` and `energy b π ≤ E` (Prokhorov on `K`; Portmanteau for
closed sets; lower semicontinuity of the energy via the continuous truncations
`truncKernel`).
-/

open MeasureTheory Metric ENNReal NNReal Filter Topology

namespace LQGMetricKPZ

/-- Truncated Riesz kernel (real-valued, continuous). -/
noncomputable def truncKernel (b : ℝ) (N : ℕ) (z : ℂ) : ℝ := (‖z‖ ^ b + 1 / ((N : ℝ) + 1))⁻¹

lemma truncKernel_continuous {b : ℝ} (hb : 0 < b) (N : ℕ) : Continuous (truncKernel b N) := by
  unfold truncKernel
  have := hb.le
  refine Continuous.inv₀ (by fun_prop) fun z => by positivity
  
lemma truncKernel_nonneg (b : ℝ) (N : ℕ) (z : ℂ) : 0 ≤ truncKernel b N z := by
  unfold truncKernel; positivity

lemma ofReal_truncKernel_eq {b : ℝ} (hb : 0 < b) (N : ℕ) (z : ℂ) :
    ENNReal.ofReal (truncKernel b N z) =
      ((‖z‖₊ : ℝ≥0∞) ^ b + ENNReal.ofReal (1 / ((N : ℝ) + 1)))⁻¹ := by
  unfold truncKernel
  rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2
  rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hb.le]
  rw [ofReal_norm]; rfl

lemma rieszKernel_eq_inv (b : ℝ) (z : ℂ) : rieszKernel b z = ((‖z‖₊ : ℝ≥0∞) ^ b)⁻¹ := by
  unfold rieszKernel; rw [ENNReal.rpow_neg]

lemma ofReal_truncKernel_le {b : ℝ} (hb : 0 < b) (N : ℕ) (z : ℂ) :
    ENNReal.ofReal (truncKernel b N z) ≤ rieszKernel b z := by
  rw [ofReal_truncKernel_eq hb, rieszKernel_eq_inv]
  exact ENNReal.inv_le_inv.2 le_self_add

lemma tendsto_ofReal_truncKernel {b : ℝ} (hb : 0 < b) (z : ℂ) :
    Tendsto (fun N : ℕ => ENNReal.ofReal (truncKernel b N z)) atTop (𝓝 (rieszKernel b z)) := by
  simp_rw [ofReal_truncKernel_eq hb]
  rw [rieszKernel_eq_inv]
  have : Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 := ENNReal.tendsto_ofReal this
  rw [ENNReal.ofReal_zero] at h2
  have h3 := Filter.Tendsto.inv ((tendsto_const_nhds (x := (‖z‖₊ : ℝ≥0∞) ^ b)).add h2)
  simpa using h3

lemma lintegral_prod_rieszKernel (b : ℝ) (μ : Measure ℂ) [SFinite μ] :
    ∫⁻ p, rieszKernel b (p.1 - p.2) ∂(μ.prod μ) = energy b μ := by
  unfold energy
  exact lintegral_prod (fun p : ℂ × ℂ => rieszKernel b (p.1 - p.2))
    ((measurable_rieszKernel b).comp (measurable_fst.sub measurable_snd)).aemeasurable

/-- Lower semicontinuity of the energy along weak convergence of probability measures. -/
lemma energy_le_of_tendsto {b : ℝ} (hb : 0 < b) {E : ℝ≥0∞} (p : ℕ → ProbabilityMeasure ℂ)
    (π : ProbabilityMeasure ℂ) (hlim : Tendsto p atTop (𝓝 π))
    (hE : ∀ k, energy b (p k : Measure ℂ) ≤ E) : energy b (π : Measure ℂ) ≤ E := by
  have hprod : Tendsto (fun k => (p k).prod (p k)) atTop (𝓝 (π.prod π)) :=
    (ProbabilityMeasure.continuous_prod.tendsto (π, π)).comp (hlim.prodMk_nhds hlim)
  have hopen : ∀ G, IsOpen G → ((π.prod π : ProbabilityMeasure (ℂ × ℂ)) : Measure (ℂ × ℂ)) G ≤
      atTop.liminf (fun k => ((p k).prod (p k) : Measure (ℂ × ℂ)) G) := fun G hG =>
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto hprod hG
  have hN : ∀ N : ℕ, ∫⁻ q, ENNReal.ofReal (truncKernel b N (q.1 - q.2)) ∂(π.prod π : Measure (ℂ × ℂ))
      ≤ E := by
    intro N
    have hc : Continuous fun q : ℂ × ℂ => truncKernel b N (q.1 - q.2) :=
      (truncKernel_continuous hb N).comp (continuous_fst.sub continuous_snd)
    refine (lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
      (μs := fun k => ((p k).prod (p k) : Measure (ℂ × ℂ))) hc
      (fun q => truncKernel_nonneg b N _) hopen).trans ?_
    refine liminf_le_of_le (by isBoundedDefault) fun c hc' => ?_
    obtain ⟨k, hk⟩ := hc'.exists
    refine hk.trans ?_
    calc _ ≤ ∫⁻ q, rieszKernel b (q.1 - q.2) ∂((p k).prod (p k) : Measure (ℂ × ℂ)) := by
          exact lintegral_mono fun q => ofReal_truncKernel_le hb N _
      _ = energy b (p k : Measure ℂ) := lintegral_prod_rieszKernel b _
      _ ≤ E := hE k
  have hmeas : ∀ N : ℕ, Measurable fun q : ℂ × ℂ => ENNReal.ofReal (truncKernel b N (q.1 - q.2)) :=
    fun N => ENNReal.measurable_ofReal.comp
      ((truncKernel_continuous hb N).comp (continuous_fst.sub continuous_snd)).measurable
  rw [← lintegral_prod_rieszKernel]
  calc ∫⁻ q, rieszKernel b (q.1 - q.2) ∂(π : Measure ℂ).prod (π : Measure ℂ)
      = ∫⁻ q, atTop.liminf (fun N : ℕ => ENNReal.ofReal (truncKernel b N (q.1 - q.2)))
          ∂(π : Measure ℂ).prod (π : Measure ℂ) := by
        refine lintegral_congr fun q => ?_
        exact ((tendsto_ofReal_truncKernel hb _).liminf_eq).symm
    _ ≤ atTop.liminf (fun N : ℕ => ∫⁻ q, ENNReal.ofReal (truncKernel b N (q.1 - q.2))
          ∂(π : Measure ℂ).prod (π : Measure ℂ)) := lintegral_liminf_le hmeas
    _ ≤ E := by
        refine liminf_le_of_le (by isBoundedDefault) fun c hc' => ?_
        obtain ⟨N, hN'⟩ := hc'.exists
        exact hN'.trans (hN N)


lemma measure_eq_one_of_tendsto {F : Set ℂ} (hF : IsClosed F) (p : ℕ → ProbabilityMeasure ℂ)
    (π : ProbabilityMeasure ℂ) (hlim : Tendsto p atTop (𝓝 π))
    (hev : ∀ᶠ k in atTop, (p k : Measure ℂ) Fᶜ = 0) : (π : Measure ℂ) F = 1 := by
  have h1 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim hF
  have h2 : Tendsto (fun k => (p k : Measure ℂ) F) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with k hk
    exact ((prob_compl_eq_zero_iff hF.measurableSet).1 hk).symm
  rw [h2.limsup_eq] at h1
  exact le_antisymm prob_le_one h1

/-- **Weak-limit extraction** (deterministic core of G-A7). -/
theorem exists_weakLimit_measure_energy {K : Set ℂ} (hK : IsCompact K) {F : ℕ → Set ℂ}
    (hF : ∀ j, IsClosed (F j)) {b : ℝ} (hb : 0 < b) {E : ℝ≥0∞} (μ : ℕ → Measure ℂ)
    (hμ : ∀ k, IsProbabilityMeasure (μ k)) (hμK : ∀ k, μ k Kᶜ = 0)
    (hμE : ∀ k, energy b (μ k) ≤ E) (hμF : ∀ j, ∀ᶠ k in atTop, μ k (F j)ᶜ = 0) :
    ∃ π : Measure ℂ, IsProbabilityMeasure π ∧ π Kᶜ = 0 ∧ π (⋂ j, F j) = 1 ∧ energy b π ≤ E := by
  let p : ℕ → ProbabilityMeasure ℂ := fun k => ⟨μ k, hμ k⟩
  have htight : IsTightMeasureSet {((q : ProbabilityMeasure ℂ) : Measure ℂ) | q ∈ Set.range p} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε _
    refine ⟨K, hK, ?_⟩
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact (hμK k).le.trans zero_le
  have hcomp := isCompact_closure_of_isTightMeasureSet htight
  obtain ⟨π, -, ψ, hψ, hlim⟩ := hcomp.tendsto_subseq (fun k => subset_closure ⟨k, rfl⟩)
  have hev : ∀ (S : Set ℂ), (∀ᶠ k in atTop, μ k Sᶜ = 0) →
      ∀ᶠ k in atTop, ((p ∘ ψ) k : Measure ℂ) Sᶜ = 0 := fun S h =>
    hψ.tendsto_atTop.eventually h
  have hFj : ∀ j, (π : Measure ℂ) (F j) = 1 := fun j =>
    measure_eq_one_of_tendsto (hF j) (p ∘ ψ) π hlim (hev _ (hμF j))
  have hKπ : (π : Measure ℂ) K = 1 :=
    measure_eq_one_of_tendsto hK.isClosed (p ∘ ψ) π hlim
      (hev _ (Eventually.of_forall hμK))
  refine ⟨π, inferInstance, (prob_compl_eq_zero_iff hK.measurableSet).2 hKπ, ?_, ?_⟩
  · rw [← prob_compl_eq_zero_iff (MeasurableSet.iInter fun j => (hF j).measurableSet),
      Set.compl_iInter]
    exact measure_iUnion_null fun j => (prob_compl_eq_zero_iff (hF j).measurableSet).2 (hFj j)
  · exact energy_le_of_tendsto hb (p ∘ ψ) π hlim fun k => hμE _

end LQGMetricKPZ
