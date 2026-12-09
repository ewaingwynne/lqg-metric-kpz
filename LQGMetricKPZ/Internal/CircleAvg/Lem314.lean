import LQGMetricKPZ.Internal.CircleAvg.ModulusProb
import LQGMetric.Field.CircleAvgBridge

/-!
# Packet G2: GHM15 Lemma 3.14 (same-centre Brownian tail)

Gaussian tail estimates (Chernoff, from the Gaussian moment generating function) and
`circleAvg_sameCentre_tail`: for a version `H` of the circle averages of a whole-plane GFF, a centre
`z`, `δ ∈ (0,1)`, `r ∈ (0,1)`, `a > 0`,
`P(a log δ⁻¹ ≤ |H δ z - H (δ^(1-r)) z|) ≤ 2 δ^(a²/(2r))`.  This is the Brownian tail of
`ghm15:lem3.14#same-centre-bm` with `C = 0`: `t ↦ H(e^{-t}, z) - H(1, z)` is a Brownian motion
(base theorem `CircleAvg.isPreBrownianReal_circleAvg`) and the increment between scales `δ` and `δ^(1-r)`
has variance `r log δ⁻¹`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory LQGMetric LQGMetric.DFGPS Filter Topology
open scoped NNReal ENNReal

namespace LQGMetricKPZ.Internal

lemma lem314_gauss_ge (v : ℝ≥0) {V : ℝ} (hV : 0 < V) (hvV : (v : ℝ) ≤ V) {ε : ℝ}
    (hε : 0 ≤ ε) :
    gaussianReal 0 v {x | ε ≤ x} ≤ ENNReal.ofReal (Real.exp (-ε ^ 2 / (2 * V))) := by
  have hint : Integrable (fun x : ℝ => Real.exp ((ε / V) * x)) (gaussianReal 0 v) := by
    have := integrable_exp_mul_gaussianReal (μ := 0) (v := v) (ε / V)
    simpa using this
  have h := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 v) (X := fun x : ℝ => x) ε
    (div_nonneg hε hV.le) hint
  rw [mgf_fun_id_gaussianReal] at h
  have h2 : (gaussianReal 0 v).real {x | ε ≤ x} ≤ Real.exp (-ε ^ 2 / (2 * V)) := by
    refine h.trans (le_of_eq_of_le (by rw [← Real.exp_add]) (Real.exp_le_exp.2 ?_))
    simp only [zero_mul, zero_add]
    have h3 : (v : ℝ) * (ε / V) ^ 2 / 2 ≤ V * (ε / V) ^ 2 / 2 := by gcongr
    have e : V * (ε / V) ^ 2 / 2 = ε ^ 2 / (2 * V) := by field_simp
    have e2 : -(ε / V) * ε = - ε ^ 2 / V := by field_simp
    rw [e2]
    have : -ε ^ 2 / V + ε ^ 2 / (2 * V) = -ε ^ 2 / (2 * V) := by field_simp; ring
    linarith [this]
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le).2 h2

lemma lem314_gauss_abs (v : ℝ≥0) {V : ℝ} (hV : 0 < V) (hvV : (v : ℝ) ≤ V) {ε : ℝ}
    (hε : 0 ≤ ε) :
    gaussianReal 0 v {x | ε ≤ |x|} ≤ ENNReal.ofReal (2 * Real.exp (-ε ^ 2 / (2 * V))) := by
  have h1 := lem314_gauss_ge v hV hvV hε
  have hneg : (gaussianReal 0 v).map (fun x : ℝ => -x) = gaussianReal 0 v := by
    have := gaussianReal_map_neg (μ := 0) (v := v)
    simpa using this
  have h2 : gaussianReal 0 v {x | ε ≤ -x} ≤ ENNReal.ofReal (Real.exp (-ε ^ 2 / (2 * V))) := by
    have : gaussianReal 0 v {x | ε ≤ -x} = gaussianReal 0 v {x | ε ≤ x} := by
      have := Measure.map_apply (μ := gaussianReal 0 v) (measurable_neg : Measurable fun x : ℝ => -x)
        (measurableSet_le measurable_const measurable_id : MeasurableSet {x : ℝ | ε ≤ x})
      rw [hneg] at this
      exact this.symm
    rw [this]; exact h1
  have hsub : {x : ℝ | ε ≤ |x|} ⊆ {x | ε ≤ x} ∪ {x | ε ≤ -x} := by
    intro x hx
    rcases le_abs'.1 (show ε ≤ |x| from hx) with h | h
    · right; simp only [Set.mem_ofPred_eq]; linarith
    · left; exact h
  calc gaussianReal 0 v {x | ε ≤ |x|} ≤ gaussianReal 0 v ({x | ε ≤ x} ∪ {x | ε ≤ -x}) := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-ε ^ 2 / (2 * V))) + ENNReal.ofReal (Real.exp (-ε ^ 2 / (2 * V))) := add_le_add h1 h2
    _ = _ := by
      rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]; congr 1; ring

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {h : Ω → DistC}
  {H : ℝ → ℂ → Ω → ℝ}

/-- Gaussian tail for an a.e.-measurable variable with a centred Gaussian law of variance `≤ V`. -/
lemma lem314_tail_of_map {U : Ω → ℝ} (hU : AEMeasurable U P) {v : ℝ≥0}
    (hlaw : P.map U = gaussianReal 0 v) {V : ℝ} (hV : 0 < V) (hvV : (v : ℝ) ≤ V) {ε : ℝ}
    (hε : 0 ≤ ε) :
    P {ω | ε ≤ |U ω|} ≤ ENNReal.ofReal (2 * Real.exp (-ε ^ 2 / (2 * V))) := by
  have hms : MeasurableSet {x : ℝ | ε ≤ |x|} := measurableSet_le measurable_const continuous_abs.measurable
  have := Measure.map_apply_of_aemeasurable hU hms
  rw [hlaw] at this
  have e : P {ω | ε ≤ |U ω|} = gaussianReal 0 v {x | ε ≤ |x|} := this.symm
  rw [e]
  exact lem314_gauss_abs v hV hvV hε

lemma lem314_tail_of_ae_eq {Y U : Ω → ℝ} (hYU : Y =ᵐ[P] U) {ε : ℝ} :
    P {ω | ε ≤ |Y ω|} ≤ P {ω | ε ≤ |U ω|} :=
  measure_mono_ae (hYU.mono fun ω hω hω' => by simpa only [Set.mem_ofPred_eq, hω] using hω')

/-- **GHM15 Lemma 3.14, same-centre Brownian tail** (`ghm15:lem3.14#same-centre-bm`, `C = 0`). -/
theorem circleAvg_sameCentre_tail (hh : IsWholePlaneGFF h P) (hH : IsCircleAvgVersion h P H)
    {δ r a : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hr0 : 0 < r) (hr1 : r < 1) (ha : 0 < a) (z : ℂ) :
    P {ω | a * Real.log δ⁻¹ ≤ |H δ z ω - H (δ ^ (1 - r)) z ω|} ≤
      ENNReal.ofReal (2 * δ ^ (a ^ 2 / (2 * r))) := by
  obtain ⟨B, hB, -, hBae⟩ := CircleAvg.isPreBrownianReal_circleAvg hh z
  have hL : 0 < Real.log δ⁻¹ := Real.log_pos (one_lt_inv_iff₀.2 ⟨hδ0, hδ1⟩)
  set L := Real.log δ⁻¹ with hLdef
  let s : ℝ≥0 := ⟨L, hL.le⟩
  let t : ℝ≥0 := ⟨(1 - r) * L, by nlinarith⟩
  have hs : (s : ℝ) = L := rfl
  have ht : (t : ℝ) = (1 - r) * L := rfl
  have hexp_s : Real.exp (-(s : ℝ)) = δ := by
    rw [hs, hLdef, Real.log_inv, neg_neg]; exact Real.exp_log hδ0
  have hexp_t : Real.exp (-(t : ℝ)) = δ ^ (1 - r) := by
    rw [ht, Real.rpow_def_of_pos hδ0, hLdef, Real.log_inv]
    congr 1; ring
  have hδr : 0 < δ ^ (1 - r) := Real.rpow_pos_of_pos hδ0 _
  have hlaw := hB.hasLaw_sub s t
  have hnn : (nndist (s : ℝ) (t : ℝ) : ℝ) = r * L := by
    rw [coe_nndist, Real.dist_eq]
    rw [hs, ht, abs_of_nonneg (by nlinarith)]
    ring
  have hae : (fun ω => H δ z ω - H (δ ^ (1 - r)) z ω) =ᵐ[P] (B s - B t) := by
    filter_upwards [hH.ae_eq δ hδ0 z, hH.ae_eq _ hδr z, hBae s, hBae t] with ω h1 h2 h3 h4
    simp only [Pi.sub_apply, h1, h2, h3, h4, hexp_s, hexp_t]
    ring
  refine (lem314_tail_of_ae_eq hae).trans ?_
  refine (lem314_tail_of_map hlaw.aemeasurable hlaw.map_eq (V := r * L) (by positivity)
    (le_of_eq hnn) (ε := a * L) (by positivity)).trans (le_of_eq ?_)
  congr 1
  have : -(a * L) ^ 2 / (2 * (r * L)) = -(a ^ 2 / (2 * r)) * Real.log δ⁻¹ := by
    rw [← hLdef]; field_simp
  rw [this, Real.rpow_def_of_pos hδ0, Real.log_inv]
  congr 2; ring

end LQGMetricKPZ.Internal
