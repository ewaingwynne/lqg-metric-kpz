import LQGMetricKPZ.Internal.Thick.BMBall

/-!
# Packet T1: one-piece estimate for Brownian small balls

The Brownian bridge on `[0, δ]` is independent of the endpoint `B_δ`; this gives a positive
lower bound for the probability that `sup_{[0,δ]} |B| ≤ a` and `|B_δ| ≤ ρ`, provided
`P(sup_{[0,δ]} |B| ≤ a/4) ≥ 1/2`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
namespace LQGMetricKPZ.Internal
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

lemma isGaussianProcess_lin {ι : Type*} (hB : IsGaussianProcess B P) (a d : ι → ℝ≥0)
    (e c : ι → ℝ) :
    IsGaussianProcess (fun i ω => e i * B (a i) ω + c i * B (d i) ω) P := by
  classical
  exact hB.of_isGaussianProcess fun i => ⟨{a i, d i},
    { toFun x := e i * x ⟨a i, by simp⟩ + c i * x ⟨d i, by simp⟩
      map_add' x y := by simp; ring
      map_smul' c x := by simp; ring },
    by simp⟩

/-- The Brownian bridge on `[0, δ]` (rational times) is independent of the endpoint. -/
theorem CtsBM.indep_bridge_end (hB : CtsBM B P) (δ : ℚ) (hδ : 0 < δ) :
    IndepFun (fun ω (q : {q : ℚ // 0 ≤ q ∧ q ≤ δ}) =>
        B (q : ℝ).toNNReal ω - ((q : ℝ) / δ) * B (δ : ℝ).toNNReal ω)
      (fun ω (_ : Unit) => B (δ : ℝ).toNNReal ω) P := by
  have hG := isGaussianProcess_lin hB.bm.isGaussianProcess
    (ι := {q : ℚ // 0 ≤ q ∧ q ≤ δ} ⊕ Unit)
    (Sum.elim (fun q => (q.1 : ℝ).toNNReal) fun _ => (δ : ℝ).toNNReal)
    (Sum.elim (fun _ => (δ : ℝ).toNNReal) fun _ => (δ : ℝ).toNNReal)
    (Sum.elim (fun _ => 1) fun _ => 1) (Sum.elim (fun q => -((q.1 : ℝ) / δ)) fun _ => 0)
  have hG' : IsGaussianProcess (Sum.elim (fun (q : {q : ℚ // 0 ≤ q ∧ q ≤ δ}) ω =>
        B (q : ℝ).toNNReal ω - ((q : ℝ) / δ) * B (δ : ℝ).toNNReal ω)
      (fun (_ : Unit) ω => B (δ : ℝ).toNNReal ω)) P := by
    convert hG using 1
    funext i ω
    cases i <;> simp [sub_eq_add_neg]
  refine hG'.indepFun_of_covariance_eq_zero (fun q => ?_) (fun _ => hB.meas _ |>.aemeasurable) ?_
  · exact ((hB.meas _).sub ((hB.meas _).const_mul _)).aemeasurable
  · intro q _
    have h2 : ∀ t, MemLp (B t) 2 P := fun t =>
      (hB.bm.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
    have := hB.isProb
    rw [covariance_fun_sub_left (h2 _) ((h2 _).const_mul _), covariance_const_mul_left,
      hB.bm.covariance_eval, hB.bm.covariance_eval]
    have hq0 : (0 : ℝ) ≤ q.1 := by exact_mod_cast q.2.1
    have hqd : (q.1 : ℝ) ≤ δ := by exact_mod_cast q.2.2
    have hδ' : (0 : ℝ) < δ := by exact_mod_cast hδ
    rw [NNReal.coe_min, NNReal.coe_min, Real.coe_toNNReal _ hq0, Real.coe_toNNReal _ hδ'.le,
      min_eq_left hqd, min_self]
    field_simp
    ring
    all_goals exact h2 _

/-- the constant of the one-piece estimate -/
def pieceConst (δ : ℚ) (a ρ : ℝ) : ℝ≥0∞ :=
  (1 / 2) * gaussianReal 0 (δ : ℝ).toNNReal {x | |x| ≤ min ρ (a / 2)}

lemma pieceConst_pos {δ : ℚ} (hδ : 0 < δ) {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ) :
    0 < pieceConst δ a ρ := by
  unfold pieceConst
  refine ENNReal.mul_pos (by simp) ?_
  have hv : (δ : ℝ).toNNReal ≠ 0 := by
    have : (0 : ℝ) < δ := by exact_mod_cast hδ
    simpa using this
  have hm : 0 < min ρ (a / 2) := lt_min hρ (by positivity)
  have hvol : 0 < volume (Icc (-min ρ (a / 2)) (min ρ (a / 2))) := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_pos.2 (by linarith)
  have hsub : Icc (-min ρ (a / 2)) (min ρ (a / 2)) ⊆ {x : ℝ | |x| ≤ min ρ (a / 2)} :=
    fun x hx => abs_le.2 hx
  by_contra hcon
  have h0 : gaussianReal 0 (δ : ℝ).toNNReal {x | |x| ≤ min ρ (a / 2)} = 0 := by
    simpa using hcon
  have := gaussianReal_absolutelyContinuous' 0 hv
  have h1 : volume {x : ℝ | |x| ≤ min ρ (a / 2)} = 0 := this h0
  exact hvol.ne' (measure_mono_null hsub h1)

theorem CtsBM.piece_lower (hB : CtsBM B P) (δ : ℚ) (hδ : 0 < δ) {a ρ : ℝ} (ha : 0 < a)
    (hρ : 0 < ρ)
    (h1 : (1 / 2 : ℝ≥0∞) ≤ P (bmEv B (Icc 0 (δ : ℝ)) (fun _ => 0) (fun _ => a / 4))) :
    pieceConst δ a ρ ≤ P {ω | (∀ q : {q : ℚ // 0 ≤ q ∧ q ≤ δ}, |B (q : ℝ).toNNReal ω| ≤ a) ∧
      |B (δ : ℝ).toNNReal ω| ≤ ρ} := by
  have hδ' : (0 : ℝ) < δ := by exact_mod_cast hδ
  set m := min ρ (a / 2) with hm
  set f : Ω → {q : ℚ // 0 ≤ q ∧ q ≤ δ} → ℝ := fun ω q =>
    B (q : ℝ).toNNReal ω - ((q : ℝ) / δ) * B (δ : ℝ).toNNReal ω with hf
  set g : Ω → Unit → ℝ := fun ω _ => B (δ : ℝ).toNNReal ω with hg
  have hind := hB.indep_bridge_end δ hδ
  set MA : Set ({q : ℚ // 0 ≤ q ∧ q ≤ δ} → ℝ) := {y | ∀ q, |y q| ≤ a / 2} with hMA
  set MB : Set (Unit → ℝ) := {y | |y ()| ≤ m} with hMB
  have hMAm : MeasurableSet MA := by
    have : MA = ⋂ q, {y : {q : ℚ // 0 ≤ q ∧ q ≤ δ} → ℝ | |y q| ≤ a / 2} := by
      ext y; simp [hMA]
    rw [this]
    exact MeasurableSet.iInter fun q => measurableSet_le
      (continuous_abs.measurable.comp (measurable_pi_apply q)) measurable_const
  have hMBm : MeasurableSet MB :=
    measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply ())) measurable_const
  have hprod := hind.measure_inter_preimage_eq_mul MA MB hMAm hMBm
  have hPA : (1 / 2 : ℝ≥0∞) ≤ P (f ⁻¹' MA) := by
    refine h1.trans (measure_mono fun ω hω q => ?_)
    have h5 := hω ((q : ℝ).toNNReal) (by
      rw [Real.coe_toNNReal _ (by exact_mod_cast q.2.1)]
      exact ⟨by exact_mod_cast q.2.1, by exact_mod_cast q.2.2⟩)
    have h6 := hω ((δ : ℝ).toNNReal) (by
      rw [Real.coe_toNNReal _ hδ'.le]; exact ⟨hδ'.le, le_rfl⟩)
    simp only [sub_zero] at h5 h6
    have hq0 : (0 : ℝ) ≤ q.1 := by exact_mod_cast q.2.1
    have hqd : (q.1 : ℝ) ≤ δ := by exact_mod_cast q.2.2
    have hr : (q.1 : ℝ) / δ ≤ 1 := by rw [div_le_one hδ']; exact hqd
    have hr0 : 0 ≤ (q.1 : ℝ) / δ := by positivity
    show |B (q : ℝ).toNNReal ω - ((q : ℝ) / δ) * B (δ : ℝ).toNNReal ω| ≤ a / 2
    calc _ ≤ |B (q : ℝ).toNNReal ω| + |((q : ℝ) / δ) * B (δ : ℝ).toNNReal ω| := abs_sub _ _
      _ ≤ a / 4 + a / 4 := by
        refine add_le_add h5 ?_
        rw [abs_mul, abs_of_nonneg hr0]
        calc _ ≤ 1 * |B (δ : ℝ).toNNReal ω| := by gcongr
          _ ≤ a / 4 := by linarith
      _ = a / 2 := by ring
  have hPB : P (g ⁻¹' MB) = gaussianReal 0 (δ : ℝ).toNNReal {x | |x| ≤ m} := by
    have := (hB.bm.hasLaw_eval (δ : ℝ).toNNReal).measure_eq (p := fun x => |x| ≤ m)
      (measurableSet_le continuous_abs.measurable measurable_const)
    simpa [hg, hMB, Set.preimage] using this
  have hsub : f ⁻¹' MA ∩ g ⁻¹' MB ⊆ {ω | (∀ q : {q : ℚ // 0 ≤ q ∧ q ≤ δ},
      |B (q : ℝ).toNNReal ω| ≤ a) ∧ |B (δ : ℝ).toNNReal ω| ≤ ρ} := by
    rintro ω ⟨hA, hBd⟩
    have hBd' : |B (δ : ℝ).toNNReal ω| ≤ m := hBd
    refine ⟨fun q => ?_, hBd'.trans (min_le_left _ _)⟩
    have hA' : |B (q : ℝ).toNNReal ω - ((q : ℝ) / δ) * B (δ : ℝ).toNNReal ω| ≤ a / 2 := hA q
    have hq0 : (0 : ℝ) ≤ q.1 := by exact_mod_cast q.2.1
    have hqd : (q.1 : ℝ) ≤ δ := by exact_mod_cast q.2.2
    have hr : (q.1 : ℝ) / δ ≤ 1 := by rw [div_le_one hδ']; exact hqd
    have hr0 : 0 ≤ (q.1 : ℝ) / δ := by positivity
    have hm2 : m ≤ a / 2 := min_le_right _ _
    calc |B (q : ℝ).toNNReal ω| = |(B (q : ℝ).toNNReal ω - ((q : ℝ) / δ) *
          B (δ : ℝ).toNNReal ω) + ((q : ℝ) / δ) * B (δ : ℝ).toNNReal ω| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ a / 2 + a / 2 := by
        refine add_le_add hA' ?_
        rw [abs_mul, abs_of_nonneg hr0]
        calc _ ≤ 1 * |B (δ : ℝ).toNNReal ω| := by gcongr
          _ ≤ a / 2 := by linarith
      _ = a := by ring
  calc pieceConst δ a ρ = (1 / 2) * gaussianReal 0 (δ : ℝ).toNNReal {x | |x| ≤ m} := rfl
    _ ≤ P (f ⁻¹' MA) * P (g ⁻¹' MB) := by rw [hPB]; gcongr
    _ = P (f ⁻¹' MA ∩ g ⁻¹' MB) := hprod.symm
    _ ≤ _ := measure_mono hsub

end LQGMetricKPZ.Internal
