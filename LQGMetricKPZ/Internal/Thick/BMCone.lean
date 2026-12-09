import LQGMetricKPZ.Internal.Thick.BMTube

/-!
# Packet T1: the cone event `P(|B_t| ≤ t + 1 for all t ≥ 0) ≥ c > 0` (GHM Lemma 4.5, `F` event)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace LQGMetricKPZ.Internal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The cone event. -/
def coneEv (B : ℝ≥0 → Ω → ℝ) : Set Ω := bmEv B (Ici 0) (fun _ => 0) (fun u => u + 1)

theorem CtsBM.exists_future (hB : CtsBM B P) :
    ∃ m : ℕ, (1 / 2 : ℝ≥0∞) ≤ P (bmEv B (Ici 0) (fun _ => 0) (fun u => u + m)) := by
  have := hB.isProb
  set E : ℕ → Set Ω := fun m => bmEv B (Ici 0) (fun _ => 0) (fun u => u + m) with hE
  have hmono : Monotone E := by
    intro m n hmn ω hω s hs
    exact (hω s hs).trans (by simpa using hmn)
  have hm : ∀ m, MeasurableSet (E m) := fun m =>
    hB.measurableSet_bmEv (ratDense_Ici le_rfl) continuous_const (by fun_prop)
  have hLLN := QuantumZipper.BMLLN.ae_tendsto_div_atTop (B := B)
    ⟨hB.bm, ae_of_all _ hB.cont⟩
  have hae : ∀ᵐ ω ∂P, ω ∈ ⋃ m, E m := by
    filter_upwards [hLLN] with ω hω
    have hev : ∀ᶠ t : ℝ≥0 in atTop, |(t : ℝ)⁻¹ * B t ω| < 1 := by
      have := hω.eventually (Metric.ball_mem_nhds 0 one_pos)
      filter_upwards [this] with t ht
      simpa [Real.dist_eq] using ht
    obtain ⟨U, hU⟩ := eventually_atTop.1 (hev.and (eventually_ge_atTop 1))
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := U)).exists_bound_of_continuousOn
      (hB.cont ω).continuousOn
    obtain ⟨m, hm'⟩ := exists_nat_ge C
    refine mem_iUnion.2 ⟨m, fun s hs => ?_⟩
    simp only [sub_zero]
    by_cases hsU : s ≤ U
    · have := hC s ⟨bot_le, hsU⟩
      rw [Real.norm_eq_abs] at this
      have hs0 : (0 : ℝ) ≤ s := s.2
      linarith
    · have hsU' : U ≤ s := (not_le.1 hsU).le
      obtain ⟨h1, h2⟩ := hU s hsU'
      have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast h2
      have : |B s ω| < s := by
        rw [abs_mul, abs_inv, abs_of_nonneg (NNReal.coe_nonneg s), inv_mul_lt_iff₀ (by linarith)] at h1
        linarith
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
  have hU1 : P (⋃ m, E m) = 1 := by
    have hmU : MeasurableSet (⋃ m, E m) := MeasurableSet.iUnion hm
    rw [← prob_compl_eq_zero_iff hmU]
    exact ae_iff.1 hae
  have ht := tendsto_measure_iUnion_atTop hmono (μ := P)
  rw [hU1] at ht
  obtain ⟨m, hm⟩ := (ht.eventually (lt_mem_nhds (show (1 / 2 : ℝ≥0∞) < 1 by
    rw [ENNReal.div_lt_iff (by simp) (by simp)]; simp))).exists
  exact ⟨m, hm.le⟩


theorem CtsBM.coneEv_pos (hB : CtsBM B P) : 0 < P (coneEv B) := by
  have hprob := hB.isProb
  obtain ⟨m, hm⟩ := hB.exists_future
  set S : ℝ≥0 := (m : ℝ≥0) + 1 with hSdef
  have hS : 0 < S := by rw [hSdef]; positivity
  have hS' : (0 : ℝ) < S := hS
  have hSm : (m : ℝ) ≤ S := by rw [hSdef]; push_cast; linarith
  have hsq : 0 < Real.sqrt S := Real.sqrt_pos.2 hS'
  -- the past event and its positivity
  set A : Set Ω := bmEv B (Icc 0 (S : ℝ)) (fun _ => 0) (fun _ => 1) with hA
  have hApos : 0 < P A := by
    have hB' := hB.scale hS.ne'
    have h := hB'.small_ball_pos (r := (Real.sqrt S)⁻¹) (inv_pos.2 hsq)
    refine lt_of_lt_of_le h (le_of_eq ?_)
    congr 1
    ext ω
    simp only [hA, bmEv, mem_Icc, Set.mem_ofPred_eq, sub_zero]
    constructor
    · intro hh s hs
      have := hh (s / S) ⟨by positivity, by
        have : (s : ℝ) / S ≤ 1 := by rw [div_le_one hS']; exact hs.2
        exact_mod_cast this⟩
      rw [show S * (s / S) = s by field_simp, abs_mul, abs_inv, abs_of_pos hsq,
        inv_mul_le_iff₀ hsq, mul_inv_cancel₀ hsq.ne'] at this
      exact this
    · intro hh u hu
      have := hh (S * u) ⟨by positivity, by
        have : (S : ℝ) * u ≤ S * 1 := by
          apply mul_le_mul_of_nonneg_left _ hS'.le; exact_mod_cast hu.2
        simpa using this⟩
      rw [abs_mul, abs_inv, abs_of_pos hsq, inv_mul_le_iff₀ hsq, mul_inv_cancel₀ hsq.ne']
      exact this
  -- the future event
  set W : ℝ≥0 → Ω → ℝ := fun t ω => B (S + t) ω - B S ω with hW
  have hWc : CtsBM W P := hB.shift S
  set F : Set Ω := bmEv W (Ici 0) (fun _ => 0) (fun u => u + S) with hF
  have hFhalf : (1 / 2 : ℝ≥0∞) ≤ P F := by
    have e : P (bmEv W (Ici 0) (fun _ => 0) (fun u => u + m)) =
        P (bmEv B (Ici 0) (fun _ => 0) (fun u => u + m)) :=
      hWc.prob_bmEv_eq hB (ratDense_Ici le_rfl) continuous_const (by fun_prop)
    calc (1 / 2 : ℝ≥0∞) ≤ P (bmEv B (Ici 0) (fun _ => 0) (fun u => u + m)) := hm
      _ = P (bmEv W (Ici 0) (fun _ => 0) (fun u => u + m)) := e.symm
      _ ≤ P F := measure_mono (bmEv_mono fun u => by simpa using hSm)
  -- independence of past and future
  have hind := hB.bm.indepFun_shift S
  have hmeasR : Measurable fun (x : ℝ≥0 → ℝ) (q : ℚ) => x (q : ℝ).toNNReal :=
    measurable_pi_iff.2 fun q => measurable_pi_apply _
  set MF : Set (ℝ≥0 → ℝ) := (fun (x : ℝ≥0 → ℝ) (q : ℚ) => x (q : ℝ).toNNReal) ⁻¹'
    ratSet (Ici 0) (fun _ => 0) (fun u => u + S) with hMF
  have hMFm : MeasurableSet MF := hmeasR (measurableSet_ratSet _ _ _)
  set rp : (Set.Iic S → ℝ) → ℚ → ℝ := fun y q =>
    if h : (q : ℝ).toNNReal ≤ S then y ⟨(q : ℝ).toNNReal, h⟩ else 0 with hrp
  have hrpm : Measurable rp := by
    refine measurable_pi_iff.2 fun q => ?_
    by_cases h : (q : ℝ).toNNReal ≤ S
    · simp only [hrp, dif_pos h]; exact measurable_pi_apply _
    · simp only [hrp, dif_neg h]; exact measurable_const
  set MA : Set (Set.Iic S → ℝ) := rp ⁻¹' ratSet (Icc 0 (S : ℝ)) (fun _ => 0) (fun _ => 1)
    with hMA
  have hMAm : MeasurableSet MA := hrpm (measurableSet_ratSet _ _ _)
  have hFeq : F = {ω | (fun t => W t ω) ∈ MF} := by
    rw [hF, bmEv_eq_rat hWc.cont (ratDense_Ici le_rfl) continuous_const (by fun_prop)]
    rfl
  have hAeq : A = {ω | (fun (t : Set.Iic S) => B t ω) ∈ MA} := by
    rw [hA, bmEv_eq_rat hB.cont (ratDense_Icc le_rfl hS') continuous_const continuous_const]
    ext ω
    simp only [Set.mem_ofPred_eq, hMA, hMF, Set.mem_preimage, ratSet, hrp,
      QuantumZipper.BMLLN.ratPath]
    constructor
    · intro h q hq
      have hq' : (q : ℝ).toNNReal ≤ S := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq.1]; exact hq.2
      simpa [dif_pos hq'] using h q hq
    · intro h q hq
      have hq' : (q : ℝ).toNNReal ≤ S := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq.1]; exact hq.2
      simpa [dif_pos hq'] using h q hq
  have hprod : P (F ∩ A) = P F * P A := by
    rw [hFeq, hAeq]
    exact hind.measure_inter_preimage_eq_mul MF MA hMFm hMAm
  have hincl : F ∩ A ⊆ coneEv B := by
    rintro ω ⟨hF', hA'⟩ t _
    simp only [sub_zero]
    by_cases htS : t ≤ S
    · have := hA' t ⟨t.2, by exact_mod_cast htS⟩
      simp only [sub_zero] at this
      have : (0 : ℝ) ≤ t := t.2
      linarith [hA' t ⟨t.2, by exact_mod_cast htS⟩]
    · have hSt : S ≤ t := (not_le.1 htS).le
      have e : t = S + (t - S) := by rw [add_tsub_cancel_of_le hSt]
      have h1 := hF' (t - S) (by simp [Set.mem_Ici])
      have h2 := hA' S ⟨S.2, le_rfl⟩
      simp only [sub_zero, hW] at h1 h2
      have hts : ((t - S : ℝ≥0) : ℝ) = t - S := NNReal.coe_sub hSt
      rw [hts] at h1
      have hBt : B t ω = B S ω + (B (S + (t - S)) ω - B S ω) := by rw [← e]; ring
      calc |B t ω| = |B S ω + (B (S + (t - S)) ω - B S ω)| := by rw [← hBt]
        _ ≤ |B S ω| + |B (S + (t - S)) ω - B S ω| := abs_add_le _ _
        _ ≤ 1 + ((t : ℝ) - S + S) := add_le_add h2 h1
        _ = t + 1 := by ring
  calc (0 : ℝ≥0∞) < P F * P A := ENNReal.mul_pos (lt_of_lt_of_le (by simp) hFhalf).ne' hApos.ne'
    _ = P (F ∩ A) := hprod.symm
    _ ≤ P (coneEv B) := measure_mono hincl


/-- **Cone event, uniform form** (GHM Lemma 4.5, `P(F_{z,n+1}) ≥ c`). -/
theorem CtsBM.cone_lemma (hB : CtsBM B P) :
    ∃ c : ℝ, 0 < c ∧ ∀ {B' : ℝ≥0 → Ω → ℝ}, CtsBM B' P → ENNReal.ofReal c ≤ P (coneEv B') := by
  have := hB.isProb
  have hfin : P (coneEv B) ≠ ⊤ := measure_ne_top _ _
  refine ⟨(P (coneEv B)).toReal, ENNReal.toReal_pos hB.coneEv_pos.ne' hfin, fun {B'} hB' => ?_⟩
  have hEq : P (coneEv B') = P (coneEv B) :=
    hB'.prob_bmEv_eq hB (ratDense_Ici le_rfl) continuous_const (by fun_prop)
  rw [hEq, ENNReal.ofReal_toReal hfin]

end LQGMetricKPZ.Internal
