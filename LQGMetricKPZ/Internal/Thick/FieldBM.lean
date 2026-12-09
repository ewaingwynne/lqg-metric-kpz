import LQGMetricKPZ.Internal.Thick.BMCone
import LQGMetricKPZ.Internal.Thick.Defs
import LQGMetric.Field.CircleAvgBridge

/-!
# Packet T1b: matching the perfect-point events with Brownian events

For a whole-plane GFF `h` with a version `H` of its circle averages and a centre `c`,
`fieldBM H c t = H (e^{-t}) c - H 1 c` is a pre-Brownian motion with continuous paths, hence
a.e. equal to a `CtsBM`.  The events `perfE H α c j` and `perfF H c j` coincide a.s. with the tube
event of the shifted Brownian motion on `[0, log (j+1)]`, respectively with the cone event.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open LQGMetric

namespace LQGMetricKPZ.Internal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC} {H : ℝ → ℂ → Ω → ℝ}
  {c : ℂ}

/-- `t ↦ H(e^{-t}, c) - H(1, c)` -/
def fieldBM (H : ℝ → ℂ → Ω → ℝ) (c : ℂ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  H (Real.exp (-(t : ℝ))) c ω - H 1 c ω

lemma fieldBM_pre (hh : IsWholePlaneGFF h P) (hH : DFGPS.IsCircleAvgVersion h P H) (c : ℂ) :
    IsPreBrownianReal (fieldBM H c) P := by
  obtain ⟨B, hB, -, hBae⟩ := CircleAvg.isPreBrownianReal_circleAvg hh c
  refine hB.congr fun t => ?_
  exact (hBae t).trans (hH.sub_ae_eq (Real.exp_pos _) one_pos c c).symm

lemma fieldBM_cont (hH : DFGPS.IsCircleAvgVersion h P H) (c : ℂ) (ω : Ω) :
    Continuous fun t : ℝ≥0 => fieldBM H c t ω := by
  have h1 : ContinuousOn (fun ε : ℝ => H ε c ω) (Ioi 0) :=
    (hH.cont ω).comp (continuousOn_id.prodMk (continuousOn_const (c := c)))
      (s := Ioi 0) (fun t ht => ⟨ht, mem_univ _⟩)
  have h2 : Continuous fun t : ℝ≥0 => H (Real.exp (-(t : ℝ))) c ω :=
    h1.comp_continuous (by fun_prop) (fun t => Real.exp_pos _)
  exact h2.sub continuous_const

/-- A Brownian motion with continuous paths, a.s. equal to `fieldBM H c`. -/
theorem exists_ctsBM_field (hh : IsWholePlaneGFF h P) (hH : DFGPS.IsCircleAvgVersion h P H)
    (c : ℂ) : ∃ Y : ℝ≥0 → Ω → ℝ, CtsBM Y P ∧ ∀ᵐ ω ∂P, ∀ t, Y t ω = fieldBM H c t ω :=
  exists_ctsBM_of_cont (fieldBM_pre hh hH c) (fieldBM_cont hH c)

lemma exp_neg_log_inv {x : ℝ} (hx : 0 < x) : Real.exp (-Real.log x⁻¹) = x := by
  rw [Real.log_inv, neg_neg, Real.exp_log hx]

lemma log_perfEps_inv_nonneg (j : ℕ) : 0 ≤ Real.log (perfEps j)⁻¹ := by
  apply Real.log_nonneg
  unfold perfEps
  rw [inv_inv]
  exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero j)

/-- The shifted Brownian motion. -/
def shiftBM (Y : ℝ≥0 → Ω → ℝ) (t₀ : ℝ≥0) : ℝ≥0 → Ω → ℝ := fun t ω => Y (t₀ + t) ω - Y t₀ ω

lemma shiftBM_ctsBM {Y : ℝ≥0 → Ω → ℝ} (hY : CtsBM Y P) (t₀ : ℝ≥0) :
    CtsBM (shiftBM Y t₀) P := hY.shift t₀

/-- the time `log ε_j⁻¹` -/
def perfT (j : ℕ) : ℝ≥0 := Real.toNNReal (Real.log (perfEps j)⁻¹)

lemma perfT_coe (j : ℕ) : (perfT j : ℝ) = Real.log (perfEps j)⁻¹ :=
  Real.coe_toNNReal _ (log_perfEps_inv_nonneg j)

lemma exp_neg_perfT (j : ℕ) : Real.exp (-(perfT j : ℝ)) = perfEps j := by
  rw [perfT_coe]; exact exp_neg_log_inv (perfEps_pos j)

/-- the length `log (j+1)` of the `j`-th time block -/
def perfLen (j : ℕ) : ℝ≥0 := Real.toNNReal (Real.log ((j : ℝ) + 1))

lemma perfLen_coe (j : ℕ) : (perfLen j : ℝ) = Real.log ((j : ℝ) + 1) :=
  Real.coe_toNNReal _ (Real.log_nonneg (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]))

lemma exp_neg_add {x : ℝ} (hx : 0 < x) (t₀ : ℝ≥0) (hle : (t₀ : ℝ) ≤ Real.log x⁻¹) :
    Real.exp (-((t₀ : ℝ) + ((Real.log x⁻¹ - t₀).toNNReal : ℝ≥0))) = x := by
  rw [Real.coe_toNNReal _ (by linarith)]
  have : (t₀ : ℝ) + (Real.log x⁻¹ - t₀) = Real.log x⁻¹ := by ring
  rw [this]; exact exp_neg_log_inv hx

omit [MeasurableSpace Ω] in
lemma perfE_iff {Y : ℝ≥0 → Ω → ℝ} {ω : Ω} (hω : ∀ t, Y t ω = fieldBM H c t ω) (α : ℝ)
    (j : ℕ) :
    ω ∈ perfE H α c j ↔
      ω ∈ bmEv (shiftBM Y (perfT j)) (Icc 0 (perfLen j : ℝ)) (fun s => α * s)
        (fun _ => Real.sqrt (perfLen j)) := by
  have hT : (perfLen j : ℝ) = Real.log (perfEps (j + 1))⁻¹ - (perfT j : ℝ) := by
    rw [perfLen_coe, perfT_coe, ← perfEps_log_diff]
  have hZ : ∀ s : ℝ≥0, shiftBM Y (perfT j) s ω =
      H (Real.exp (-((perfT j : ℝ) + s))) c ω - H (perfEps j) c ω := by
    intro s
    simp only [shiftBM, hω, fieldBM, NNReal.coe_add, exp_neg_perfT]
    ring
  have hsq : Real.sqrt (Real.log (perfEps (j + 1))⁻¹ - Real.log (perfEps j)⁻¹) =
      Real.sqrt (perfLen j) := by
    rw [perfEps_log_diff, perfLen_coe]
  simp only [perfE, bmEv, mem_ofPred_eq, hsq]
  constructor
  · intro H1 s hs
    rw [hZ]
    obtain ⟨hs0, hs1⟩ := hs
    have hε : Real.exp (-((perfT j : ℝ) + s)) ∈ Icc (perfEps (j + 1)) (perfEps j) := by
      constructor
      · have : Real.exp (-(Real.log (perfEps (j + 1))⁻¹)) = perfEps (j + 1) :=
          exp_neg_log_inv (perfEps_pos _)
        rw [← this]
        apply Real.exp_le_exp.2
        linarith
      · rw [← exp_neg_perfT j]
        apply Real.exp_le_exp.2
        linarith [(s.coe_nonneg : (0 : ℝ) ≤ s)]
    have := H1 _ hε
    have hl : Real.log (Real.exp (-((perfT j : ℝ) + s)))⁻¹ - Real.log (perfEps j)⁻¹ = s := by
      rw [← Real.exp_neg, Real.log_exp, perfT_coe]; ring
    rwa [hl] at this
  · intro H2 ε hε
    have hεpos : 0 < ε := (perfEps_pos _).trans_le hε.1
    have hlog : (perfT j : ℝ) ≤ Real.log ε⁻¹ := by
      rw [perfT_coe]
      apply Real.log_le_log (by simpa using perfEps_pos j)
      exact inv_anti₀ hεpos hε.2
    have hlog2 : Real.log ε⁻¹ ≤ Real.log (perfEps (j + 1))⁻¹ :=
      Real.log_le_log (by simpa using hεpos) (inv_anti₀ (perfEps_pos _) hε.1)
    set s : ℝ≥0 := (Real.log ε⁻¹ - perfT j).toNNReal with hs
    have hs' : (s : ℝ) = Real.log ε⁻¹ - perfT j := Real.coe_toNNReal _ (by linarith)
    have := H2 s ⟨s.coe_nonneg, by rw [hT]; linarith⟩
    rw [hZ, exp_neg_add hεpos _ hlog] at this
    rw [hs'] at this
    rw [perfT_coe] at this
    exact this

omit [MeasurableSpace Ω] in
lemma perfF_iff {Y : ℝ≥0 → Ω → ℝ} {ω : Ω} (hω : ∀ t, Y t ω = fieldBM H c t ω) (j : ℕ) :
    ω ∈ perfF H c j ↔ ω ∈ coneEv (shiftBM Y (perfT j)) := by
  have hZ : ∀ s : ℝ≥0, shiftBM Y (perfT j) s ω =
      H (Real.exp (-((perfT j : ℝ) + s))) c ω - H (perfEps j) c ω := by
    intro s
    simp only [shiftBM, hω, fieldBM, NNReal.coe_add, exp_neg_perfT]
    ring
  simp only [perfF, coneEv, bmEv, mem_ofPred_eq, mem_Ici, sub_zero]
  constructor
  · intro H1 s hs
    rw [hZ]
    have hε : Real.exp (-((perfT j : ℝ) + s)) ∈ Ioc 0 (perfEps j) := by
      refine ⟨Real.exp_pos _, ?_⟩
      rw [← exp_neg_perfT j]
      apply Real.exp_le_exp.2
      linarith [(s.coe_nonneg : (0 : ℝ) ≤ s)]
    have := H1 _ hε
    have hl : Real.log (Real.exp (-((perfT j : ℝ) + s)))⁻¹ - Real.log (perfEps j)⁻¹ = s := by
      rw [← Real.exp_neg, Real.log_exp, perfT_coe]; ring
    rwa [hl] at this
  · intro H2 ε hε
    have hlog : (perfT j : ℝ) ≤ Real.log ε⁻¹ := by
      rw [perfT_coe]
      apply Real.log_le_log (by simpa using perfEps_pos j)
      exact inv_anti₀ hε.1 hε.2
    set s : ℝ≥0 := (Real.log ε⁻¹ - perfT j).toNNReal with hs
    have hs' : (s : ℝ) = Real.log ε⁻¹ - perfT j := Real.coe_toNNReal _ (by linarith)
    have := H2 s (by simp)
    rw [hZ, exp_neg_add hε.1 _ hlog] at this
    rw [hs'] at this
    rw [perfT_coe] at this
    exact this

/-- The `j`-th event is a.s. a Brownian tube event. -/
theorem perfE_ae_eq {Y : ℝ≥0 → Ω → ℝ} (hY : ∀ᵐ ω ∂P, ∀ t, Y t ω = fieldBM H c t ω) (α : ℝ)
    (j : ℕ) :
    perfE H α c j =ᵐ[P] bmEv (shiftBM Y (perfT j)) (Icc 0 (perfLen j : ℝ)) (fun s => α * s)
        (fun _ => Real.sqrt (perfLen j)) := by
  filter_upwards [hY] with ω hω
  exact propext (perfE_iff hω α j)

theorem perfF_ae_eq {Y : ℝ≥0 → Ω → ℝ} (hY : ∀ᵐ ω ∂P, ∀ t, Y t ω = fieldBM H c t ω) (j : ℕ) :
    perfF H c j =ᵐ[P] coneEv (shiftBM Y (perfT j)) := by
  filter_upwards [hY] with ω hω
  exact propext (perfF_iff hω j)

/-- **One block, tube bound** (HMP A.3 applied to `E_{c,j}`): a constant `C > 0` independent of
`α ≥ 0`, the centre and `j ≥ 1` with `P(E_{c,j}) ≥ C (j+1)^{-α²/2}`. -/
theorem perfE_prob_ge (hh : IsWholePlaneGFF h P) (hH : DFGPS.IsCircleAvgVersion h P H) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ), 0 ≤ α → ∀ (c : ℂ) (j : ℕ), 1 ≤ j →
      ENNReal.ofReal (C * ((j : ℝ) + 1) ^ (-(α ^ 2 / 2))) ≤ P (perfE H α c j) := by
  obtain ⟨Y0, hY0, -⟩ := exists_ctsBM_field hh hH 0
  obtain ⟨C, hC, hT⟩ := hY0.tube_lemma
  refine ⟨C, hC, fun α hα c j hj => ?_⟩
  obtain ⟨Y, hY, hYae⟩ := exists_ctsBM_field hh hH c
  have hpos : 0 < perfLen j := by
    rw [← NNReal.coe_pos, perfLen_coe]
    apply Real.log_pos
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  have h1 := hT (shiftBM_ctsBM hY (perfT j)) hpos (μ := α) hα
  rw [← measure_congr (perfE_ae_eq hYae α j)] at h1
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) h1
  gcongr
  have hl : ((j : ℝ) + 1) ^ (-(α ^ 2 / 2)) = Real.exp (-(α ^ 2 * (perfLen j : ℝ) / 2)) := by
    rw [Real.rpow_def_of_pos (by positivity), perfLen_coe]
    congr 1; ring
  rw [hl]
  apply Real.exp_le_exp.2
  have : 0 ≤ α * Real.sqrt (perfLen j) := mul_nonneg hα (Real.sqrt_nonneg _)
  linarith

/-- **Cone bound** for `F_{c,j}`: a constant `c₀ > 0`, independent of the centre and `j`. -/
theorem perfF_prob_ge (hh : IsWholePlaneGFF h P) (hH : DFGPS.IsCircleAvgVersion h P H) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (c : ℂ) (j : ℕ), ENNReal.ofReal c₀ ≤ P (perfF H c j) := by
  obtain ⟨Y0, hY0, -⟩ := exists_ctsBM_field hh hH 0
  obtain ⟨c₀, hc₀, hT⟩ := hY0.cone_lemma
  refine ⟨c₀, hc₀, fun c j => ?_⟩
  obtain ⟨Y, hY, hYae⟩ := exists_ctsBM_field hh hH c
  rw [measure_congr (perfF_ae_eq hYae j)]
  exact hT (shiftBM_ctsBM hY (perfT j))

end LQGMetricKPZ.Internal
