import LQGMetricKPZ.Internal.Thick.BMTilt

/-!
# Packet T1: small-ball positivity for Brownian motion (first part)

Increments of a Gaussian process, covariance of Brownian increments, the a.s. finiteness of
`sup_{[0,1]} |B|` and Brownian scaling for the event `sup_{[0,δ]} |B| ≤ M √δ`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace LQGMetricKPZ.Internal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

lemma isGaussianProcess_inc {ι : Type*} (hB : IsGaussianProcess B P) (a b : ι → ℝ≥0) :
    IsGaussianProcess (fun i ω => B (a i) ω - B (b i) ω) P := by
  classical
  exact hB.of_isGaussianProcess fun i => ⟨{a i, b i},
    { toFun x := x ⟨a i, by simp⟩ - x ⟨b i, by simp⟩
      map_add' x y := by simp; abel
      map_smul' c x := by simp [mul_sub] },
    by simp⟩

lemma bm_cov_inc (hB : IsPreBrownianReal B P) (a b a' b' : ℝ≥0) :
    cov[fun ω => B a ω - B b ω, fun ω => B a' ω - B b' ω; P] =
      min (a : ℝ) a' - min (a : ℝ) b' - min (b : ℝ) a' + min (b : ℝ) b' := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have h2 : ∀ t, MemLp (B t) 2 P := fun t =>
    (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  rw [covariance_fun_sub_left (h2 _) (h2 _), covariance_fun_sub_right (h2 _) (h2 _),
    covariance_fun_sub_right (h2 _) (h2 _), hB.covariance_eval, hB.covariance_eval,
    hB.covariance_eval, hB.covariance_eval]
  · push_cast; ring
  all_goals first | exact h2 _ | exact (h2 _).sub (h2 _)

lemma bm_cov_inc_zero (hB : IsPreBrownianReal B P) {a b a' b' : ℝ≥0} (h1 : b ≤ a) (h2 : a ≤ b')
    (h3 : b' ≤ a') :
    cov[fun ω => B a ω - B b ω, fun ω => B a' ω - B b' ω; P] = 0 := by
  rw [bm_cov_inc hB]
  have e1 : (a : ℝ) ≤ b' := h2
  have e2 : (b : ℝ) ≤ a := h1
  have e3 : (b' : ℝ) ≤ a' := h3
  rw [min_eq_left (e1.trans e3), min_eq_left e1, min_eq_left (e2.trans (e1.trans e3)),
    min_eq_left (e2.trans e1)]
  ring

/-- Continuous paths are bounded on `[0,1]`: the event `sup ≤ M` has probability `≥ 1/2` for
some `M`. -/
theorem CtsBM.exists_bound (hB : CtsBM B P) :
    ∃ M : ℝ, 0 < M ∧ (1 / 2 : ℝ≥0∞) ≤ P (bmEv B (Icc 0 1) (fun _ => 0) (fun _ => M)) := by
  have := hB.isProb
  set A : ℕ → Set Ω := fun m => bmEv B (Icc 0 1) (fun _ => 0) (fun _ => (m : ℝ) + 1) with hA
  have hmono : Monotone A := by
    intro m n hmn ω hω s hs
    exact (hω s hs).trans (by simpa using hmn)
  have hU : (⋃ m, A m) = univ := by
    refine eq_univ_of_forall fun ω => ?_
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := 1)).exists_bound_of_continuousOn
      (hB.cont ω).continuousOn
    obtain ⟨m, hm⟩ := exists_nat_ge C
    refine mem_iUnion.2 ⟨m, fun s hs => ?_⟩
    have hs' : s ∈ Icc (0 : ℝ≥0) 1 := ⟨bot_le, by exact_mod_cast hs.2⟩
    simpa using (hC s hs').trans (by linarith)
  have hm : ∀ m, MeasurableSet (A m) := fun m =>
    hB.measurableSet_bmEv (ratDense_Icc le_rfl one_pos) continuous_const continuous_const
  have ht := tendsto_measure_iUnion_atTop hmono (μ := P)
  rw [hU, measure_univ] at ht
  have hev := ht.eventually (lt_mem_nhds (show (1 / 2 : ℝ≥0∞) < 1 by
    rw [ENNReal.div_lt_iff (by simp) (by simp)]; simp))
  obtain ⟨m, hm⟩ := hev.exists
  exact ⟨(m : ℝ) + 1, by positivity, hm.le⟩

/-- Brownian scaling of the sup event. -/
theorem CtsBM.sup_scale (hB : CtsBM B P) {M : ℝ} (hM : (1 / 2 : ℝ≥0∞) ≤
      P (bmEv B (Icc 0 1) (fun _ => 0) (fun _ => M))) {δ : ℝ≥0} (hδ : δ ≠ 0) :
    (1 / 2 : ℝ≥0∞) ≤ P (bmEv B (Icc 0 (δ : ℝ)) (fun _ => 0) (fun _ => M * Real.sqrt δ)) := by
  have hB' := hB.scale hδ
  have hδ' : (0 : ℝ) < δ := pos_iff_ne_zero.2 hδ |> NNReal.coe_pos.2
  have hsq : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ'
  have e : bmEv (fun t ω => (Real.sqrt δ)⁻¹ * B (δ * t) ω) (Icc 0 1) (fun _ => 0)
      (fun _ => M) = bmEv B (Icc 0 (δ : ℝ)) (fun _ => 0) (fun _ => M * Real.sqrt δ) := by
    ext ω
    simp only [bmEv, mem_Icc, sub_zero, abs_mul, abs_inv, abs_of_pos hsq, Set.mem_ofPred_eq]
    constructor
    · intro h s hs
      have := h (s / δ) ⟨by positivity, by
        have : (s : ℝ) / δ ≤ 1 := by
          rw [div_le_one hδ']; exact hs.2
        exact_mod_cast this⟩
      rw [show δ * (s / δ) = s by field_simp] at this
      rw [inv_mul_le_iff₀ hsq] at this
      linarith
    · intro h u hu
      have := h (δ * u) ⟨by positivity, by
        have : (δ : ℝ) * u ≤ δ * 1 := by
          apply mul_le_mul_of_nonneg_left _ hδ'.le; exact_mod_cast hu.2
        simpa using this⟩
      rw [inv_mul_le_iff₀ hsq]; linarith
  rw [← e, hB'.prob_bmEv_eq hB (ratDense_Icc le_rfl one_pos) continuous_const
    continuous_const]
  exact hM

end LQGMetricKPZ.Internal
