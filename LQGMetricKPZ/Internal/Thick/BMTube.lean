import LQGMetricKPZ.Internal.Thick.BMChain

/-!
# Packet T1: Brownian tube lemma (HMP Lemma A.3 and the case `α = 0`)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace LQGMetricKPZ.Internal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- Cameron--Martin tilt for tube events on `[0,T]`. -/
theorem CtsBM.tilt_tube (hB : CtsBM B P) {T : ℝ≥0} (hT : 0 < T) (ν : ℝ) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (κ : ℝ)
    (hκ : ∀ y : ℝ, |y - f T| ≤ g T → κ ≤ -ν * y) :
    ENNReal.ofReal (Real.exp (κ - ν ^ 2 * T / 2)) * P (bmEv B (Icc 0 (T : ℝ)) f g) ≤
      P (bmEv B (Icc 0 (T : ℝ)) (fun s => f s + ν * s) g) := by
  have hT' : (0 : ℝ) < T := hT
  have hJ := ratDense_Icc (a := 0) (b := (T : ℝ)) le_rfl hT'
  have hmeasR : Measurable fun (x : ℝ≥0 → ℝ) (q : ℚ) => x (q : ℝ).toNNReal :=
    measurable_pi_iff.2 fun q => measurable_pi_apply _
  set Φ : Set (ℝ≥0 → ℝ) := {x | (fun q : ℚ => x (q : ℝ).toNNReal) ∈ ratSet (Icc 0 (T : ℝ)) f g ∧
    |x T - f T| ≤ g T} with hΦ
  have hΦm : MeasurableSet Φ :=
    (hmeasR (measurableSet_ratSet _ f g)).inter
      (measurableSet_le (continuous_abs.measurable.comp
        ((measurable_pi_apply T).sub measurable_const)) measurable_const)
  have hκ' : ∀ x ∈ Φ, κ ≤ -ν * x T := fun x hx => hκ _ hx.2
  have key := hB.tilt_ge ν T hΦm κ hκ'
  have hA : {ω | (fun t => B t ω) ∈ Φ} = bmEv B (Icc 0 (T : ℝ)) f g := by
    ext ω
    have e := bmEv_eq_rat hB.cont hJ hf hg
    have e' : ω ∈ bmEv B (Icc 0 (T : ℝ)) f g ↔
        QuantumZipper.BMLLN.ratPath B ω ∈ ratSet (Icc 0 (T : ℝ)) f g := by rw [e]; rfl
    constructor
    · rintro ⟨h1, _⟩; exact e'.2 h1
    · intro h
      exact ⟨e'.1 h, h T ⟨T.coe_nonneg, le_rfl⟩⟩
  have hA' : {ω | (fun t => B t ω - ν * min (t : ℝ) T) ∈ Φ} =
      bmEv B (Icc 0 (T : ℝ)) (fun s => f s + ν * s) g := by
    ext ω
    have hfc : Continuous fun s => f s + ν * s := hf.add (continuous_const.mul continuous_id)
    have e := bmEv_eq_rat hB.cont hJ hfc hg
    have e' : ω ∈ bmEv B (Icc 0 (T : ℝ)) (fun s => f s + ν * s) g ↔
        QuantumZipper.BMLLN.ratPath B ω ∈ ratSet (Icc 0 (T : ℝ)) (fun s => f s + ν * s) g := by
      rw [e]; rfl
    constructor
    · rintro ⟨h1, h2⟩
      refine e'.2 fun q hq => ?_
      have := h1 q hq
      have hmin : min ((((q : ℝ)).toNNReal : ℝ≥0) : ℝ) T = (q : ℝ) := by
        rw [Real.coe_toNNReal _ hq.1]; exact min_eq_left hq.2
      simp only [hmin] at this
      simpa [QuantumZipper.BMLLN.ratPath, sub_sub, add_comm] using this
    · intro h
      have h1 := e'.1 h
      refine ⟨fun q hq => ?_, ?_⟩
      · have := h1 q hq
        have hmin : min ((((q : ℝ)).toNNReal : ℝ≥0) : ℝ) T = (q : ℝ) := by
          rw [Real.coe_toNNReal _ hq.1]; exact min_eq_left hq.2
        simp only [hmin]
        simpa [QuantumZipper.BMLLN.ratPath, sub_sub, add_comm] using this
      · have := h T ⟨T.coe_nonneg, le_rfl⟩
        simpa [sub_sub, min_self, add_comm] using this
  rw [hA, hA'] at key
  exact key


/-- The tube constant: probability of staying within `1/4` of the line of slope `-3/4` on `[0,1]`. -/
def tubeEv (B : ℝ≥0 → Ω → ℝ) : Set Ω :=
  bmEv B (Icc 0 1) (fun u => -(3 / 4) * u) (fun _ => 1 / 4)

theorem CtsBM.tubeEv_pos (hB : CtsBM B P) : 0 < P (tubeEv B) := by
  have h := hB.tilt_tube (T := 1) one_pos (-(3 / 4)) (f := fun _ => 0) (g := fun _ => 1 / 4)
    continuous_const continuous_const (-(3 / 16)) (fun y hy => by
      simp only [sub_zero] at hy
      have := (abs_le.1 hy).1
      nlinarith)
  have hpos := hB.small_ball_pos (r := 1 / 4) (by norm_num)
  have h2 : 0 < ENNReal.ofReal (Real.exp (-(3 / 16) - (-(3 / 4)) ^ 2 * ((1 : ℝ≥0) : ℝ) / 2))
      * P (bmEv B (Icc 0 ((1 : ℝ≥0) : ℝ)) (fun _ => 0) (fun _ => 1 / 4)) := by
    refine ENNReal.mul_pos (by simp [Real.exp_pos]) ?_
    simpa using hpos.ne'
  refine lt_of_lt_of_le h2 (h.trans (le_of_eq ?_))
  simp only [tubeEv, NNReal.coe_one]
  congr 1
  ext ω; simp only [bmEv, zero_add]

/-- Brownian scaling of the tube constant. -/
theorem CtsBM.tubeEv_scale (hB : CtsBM B P) {T : ℝ≥0} (hT : 0 < T) :
    P (tubeEv B) = P (bmEv B (Icc 0 (T : ℝ))
      (fun s => -(3 / 4) * (s / T) * Real.sqrt T) (fun _ => Real.sqrt T / 4)) := by
  have hT0 : T ≠ 0 := hT.ne'
  have hT' : (0 : ℝ) < T := hT
  have hsq : 0 < Real.sqrt T := Real.sqrt_pos.2 hT'
  have hB' := hB.scale hT0
  have e : bmEv (fun t ω => (Real.sqrt T)⁻¹ * B (T * t) ω) (Icc 0 1)
      (fun u => -(3 / 4) * u) (fun _ => 1 / 4) =
      bmEv B (Icc 0 (T : ℝ)) (fun s => -(3 / 4) * (s / T) * Real.sqrt T)
        (fun _ => Real.sqrt T / 4) := by
    ext ω
    simp only [bmEv, mem_Icc, Set.mem_ofPred_eq]
    constructor
    · intro h s hs
      have := h (s / T) ⟨by positivity, by
        have : (s : ℝ) / T ≤ 1 := by rw [div_le_one hT']; exact hs.2
        exact_mod_cast this⟩
      rw [show T * (s / T) = s by field_simp] at this
      have e1 : |B s ω - -(3 / 4) * (s / T) * Real.sqrt T| ≤ Real.sqrt T / 4 := by
        have e2 : B s ω - -(3 / 4) * (s / T) * Real.sqrt T =
            Real.sqrt T * ((Real.sqrt T)⁻¹ * B s ω - -(3 / 4) * ((s : ℝ) / T)) := by
          field_simp
        rw [e2, abs_mul, abs_of_pos hsq]
        calc _ ≤ Real.sqrt T * (1 / 4) := by
              gcongr
              simpa using this
          _ = _ := by ring
      exact e1
    · intro h u hu
      have := h (T * u) ⟨by positivity, by
        have : (T : ℝ) * u ≤ T * 1 := by
          apply mul_le_mul_of_nonneg_left _ hT'.le; exact_mod_cast hu.2
        simpa using this⟩
      have e2 : (Real.sqrt T)⁻¹ * B (T * u) ω - -(3 / 4) * (u : ℝ) =
          (Real.sqrt T)⁻¹ * (B (T * u) ω - -(3 / 4) * (((T * u : ℝ≥0) : ℝ) / T) * Real.sqrt T) := by
        push_cast; field_simp
      rw [e2, abs_mul, abs_inv, abs_of_pos hsq]
      calc _ ≤ (Real.sqrt T)⁻¹ * (Real.sqrt T / 4) := by gcongr
        _ = 1 / 4 := by field_simp
  rw [← e]
  exact hB.prob_bmEv_eq hB' (ratDense_Icc le_rfl one_pos) (continuous_const.mul continuous_id)
    continuous_const

/-- **HMP Lemma A.3** (Brownian tube with drift), in the form with an explicit constant. -/
theorem CtsBM.tube_lower (hB : CtsBM B P) {T : ℝ≥0} (hT : 0 < T) {μ : ℝ} (hμ : 0 ≤ μ) :
    ENNReal.ofReal (Real.exp ((μ * Real.sqrt T - μ ^ 2 * T) / 2)) * P (tubeEv B) ≤
      P (bmEv B (Icc 0 (T : ℝ)) (fun s => μ * s) (fun _ => Real.sqrt T)) := by
  have hT' : (0 : ℝ) < T := hT
  have hsq : 0 < Real.sqrt T := Real.sqrt_pos.2 hT'
  have hsq2 : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT'.le
  have hfc : Continuous fun s : ℝ => -(3 / 4) * (s / T) * Real.sqrt T := by fun_prop
  have h := hB.tilt_tube hT μ (f := fun s => -(3 / 4) * (s / T) * Real.sqrt T)
    (g := fun _ => Real.sqrt T / 4) hfc continuous_const (μ * Real.sqrt T / 2) (fun y hy => by
      have := (abs_le.1 hy).2
      have e : -(3 / 4) * ((T : ℝ) / T) * Real.sqrt T = -(3 / 4) * Real.sqrt T := by
        field_simp
      simp only [e] at this
      nlinarith)
  rw [hB.tubeEv_scale hT]
  have hexp : μ * Real.sqrt T / 2 - μ ^ 2 * T / 2 = (μ * Real.sqrt T - μ ^ 2 * T) / 2 := by ring
  rw [hexp] at h
  refine h.trans (measure_mono fun ω hω s hs => ?_)
  have h1 := hω s hs
  have hs0 : (0 : ℝ) ≤ s := s.2
  have hsT : (s : ℝ) ≤ T := hs.2
  have hr : (s : ℝ) / T ≤ 1 := by rw [div_le_one hT']; exact hsT
  have hr0 : 0 ≤ (s : ℝ) / T := by positivity
  have hf : |-(3 / 4) * ((s : ℝ) / T) * Real.sqrt T| ≤ 3 / 4 * Real.sqrt T := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hr0, abs_of_pos hsq]
    simp only [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
    nlinarith
  have := abs_sub_le (B s ω) (μ * s + -(3 / 4) * ((s : ℝ) / T) * Real.sqrt T)
    (μ * s)
  calc |B s ω - μ * s| = |(B s ω - (-(3 / 4) * ((s : ℝ) / T) * Real.sqrt T + μ * s)) +
        (-(3 / 4) * ((s : ℝ) / T) * Real.sqrt T)| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ Real.sqrt T / 4 + 3 / 4 * Real.sqrt T := add_le_add h1 hf
    _ = Real.sqrt T := by ring


lemma CtsBM.tubeEv_le_one (hB : CtsBM B P) : P (tubeEv B) ≤ 1 := by
  have := hB.isProb
  exact prob_le_one

/-- **HMP Lemma A.3, uniform form**: a positive constant `C` (depending only on the law of the
Brownian motion, hence the same for all Brownian motions on `(Ω, P)`) such that for every `μ ≥ 0`
and `T > 0` the Brownian motion stays within `√T` of the line of slope `μ` on `[0,T]` with
probability at least `C exp((μ √T - μ² T)/2)`. -/
theorem CtsBM.tube_lemma (hB : CtsBM B P) :
    ∃ C : ℝ, 0 < C ∧ ∀ {B' : ℝ≥0 → Ω → ℝ}, CtsBM B' P → ∀ {T : ℝ≥0}, 0 < T → ∀ {μ : ℝ},
      0 ≤ μ → ENNReal.ofReal (C * Real.exp ((μ * Real.sqrt T - μ ^ 2 * T) / 2)) ≤
        P (bmEv B' (Icc 0 (T : ℝ)) (fun s => μ * s) (fun _ => Real.sqrt T)) := by
  refine ⟨(P (tubeEv B)).toReal, ENNReal.toReal_pos (hB.tubeEv_pos).ne' (ne_top_of_le_ne_top
    ENNReal.one_ne_top hB.tubeEv_le_one), fun {B'} hB' {T} hT {μ} hμ => ?_⟩
  have hEq : P (tubeEv B') = P (tubeEv B) :=
    hB'.prob_bmEv_eq hB (ratDense_Icc le_rfl one_pos) (continuous_const.mul continuous_id)
      continuous_const
  have h := hB'.tube_lower hT hμ
  rw [hEq] at h
  rw [ENNReal.ofReal_mul (by positivity)]
  rw [mul_comm]
  have hfin : P (tubeEv B) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hB.tubeEv_le_one
  rwa [ENNReal.ofReal_toReal hfin]

/-- The case `α = 0` (`μ = 0`): `P(sup_{[0,T]} |B| ≤ √T) ≥ C`. -/
theorem CtsBM.tube_alpha_zero (hB : CtsBM B P) :
    ∃ C : ℝ, 0 < C ∧ ∀ {B' : ℝ≥0 → Ω → ℝ}, CtsBM B' P → ∀ {T : ℝ≥0}, 0 < T →
      ENNReal.ofReal C ≤ P (bmEv B' (Icc 0 (T : ℝ)) (fun _ => 0) (fun _ => Real.sqrt T)) := by
  obtain ⟨C, hC, h⟩ := hB.tube_lemma
  refine ⟨C, hC, fun {B'} hB' {T} hT => ?_⟩
  have := h hB' hT (μ := 0) le_rfl
  simpa using this

end LQGMetricKPZ.Internal
