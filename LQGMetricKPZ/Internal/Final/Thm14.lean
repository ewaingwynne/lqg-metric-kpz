import LQGMetricKPZ.Frozen.Anchors.exists_circleAvgVersion
import LQGMetricKPZ.Internal.Final.Real
import LQGMetricKPZ.Internal.Final.Thm15
import LQGMetricKPZ.Internal.KPZ.DimUniv

/-!
# Theorem 1.4, conditional assembly

For `d = dim_H X`, `α* = Q − √(Q² − 2d)` and `s* = α*/ξ`, Theorem 1.5 at `α*` (conditional on the
(1.11) lower bound `h11`) gives `dim^γ(X ∩ T^{α*}) = s*`, hence `dim^γ X ≥ s*`; the lower half
`Internal.thm_1_4_lower` gives `dim^γ X ≤ d_γ` and `kpzF (dim^γ X) ≤ d = kpzF s*`, and strict
monotonicity of `kpzF` on `[0, Q/ξ]` forces `dim^γ X = s*`.

* `thm_1_4_core_of_lower` : the common deterministic core, for a fixed circle-average version `H`;
* `thm_1_4_det_of_lower` : exactly the binders of `thm_1_4_det`, with `h11` required for every version;
* `thm_1_4_indep_of_lower` : the random-set version (R2).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal.Final

open LQGMetric MeasureTheory Filter Topology Set
open scoped ENNReal

/-- Common core of Theorem 1.4, Corollary 1.6 and Corollary 1.7: almost surely both `dim^γ X` and
`dim^γ (X ∩ T^{α*})` are finite with real value `α*/ξ`. -/
theorem thm_1_4_core_of_lower {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsGFFPlusCont h P)
    {H : ℝ → ℂ → Ω → ℝ} (hH : DFGPS.IsCircleAvgVersion h P H) {X : Set ℂ}
    (hX : MeasurableSet X) {α : ℝ} (hαd : α = alphaStar γ (dimH X).toReal)
    (h11 : ∀ᵐ ω ∂P, ENNReal.ofReal ((dimH X).toReal - α ^ 2 / 2) ≤
      dimH (X ∩ thickPts (fun ε z => H ε z ω) α)) :
    ∀ᵐ ω ∂P, dimQ (D (h ω)) X ≠ ⊤ ∧ (dimQ (D (h ω)) X).toReal = α / xiGamma γ ∧
      dimQ (D (h ω)) (X ∩ thickPts (fun ε z => H ε z ω) α) ≠ ⊤ ∧
      (dimQ (D (h ω)) (X ∩ thickPts (fun ε z => H ε z ω) α)).toReal = α / xiGamma γ := by
  have hd0 : 0 ≤ (dimH X).toReal := ENNReal.toReal_nonneg
  have hd2 : (dimH X).toReal ≤ 2 :=
    ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using dimH_le_two X)
  have hαmem : α ∈ Icc (-2 : ℝ) 2 := hαd ▸ alphaStar_mem hγ0 hγ2 hd0 hd2
  have h15 := thm_1_5_det_of_lower hγ0 hγ2 hD P hh hH hX hαmem h11
  have h14 := thm_1_4_lower hγ0 hγ2 hD P hh X
  filter_upwards [h15, h14] with ω h5 h4
  obtain ⟨hne5, hval5⟩ := h5
  obtain ⟨hK1, hF⟩ := h4
  have hval : (dimQ (D (h ω)) (X ∩ thickPts (fun ε z => H ε z ω) α)).toReal =
      α / xiGamma γ := by
    rw [hval5, hαd]; exact value_eq hγ0 hγ2 hd0 hd2
  refine ⟨?_, ?_, hne5, hval⟩
  · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hK1
  · have hneX : dimQ (D (h ω)) X ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hK1
    have hmono : dimQ (D (h ω)) (X ∩ thickPts (fun ε z => H ε z ω) α) ≤ dimQ (D (h ω)) X :=
      dimH_mono (Set.image_mono Set.inter_subset_left)
    have hs1 : α / xiGamma γ ≤ (dimQ (D (h ω)) X).toReal := by
      rw [← hval]; exact ENNReal.toReal_mono hneX hmono
    have hs2 : (dimQ (D (h ω)) X).toReal ≤ dGamma γ :=
      ENNReal.toReal_le_of_le_ofReal (DG.dGamma_pos γ).le hK1
    have hF' : kpzF γ (dimQ (D (h ω)) X).toReal ≤ (dimH X).toReal := by
      unfold kpzF; linarith
    rw [hαd] at hs1 ⊢
    exact eq_of_kpzF_le hγ0 hγ2 hd0 hd2 hs1 hs2 hF'

/-- The KPZ equation from `s = α*/ξ`. -/
theorem kpz_eq_of_core {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {X : Set ℂ} {s : ℝ}
    (hs : s = alphaStar γ (dimH X).toReal / xiGamma γ) :
    (dimH X).toReal = xiGamma γ * Q γ * s - xiGamma γ ^ 2 / 2 * s ^ 2 := by
  have hd2 : (dimH X).toReal ≤ 2 :=
    ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using dimH_le_two X)
  have := kpzF_alphaStar hγ0 hγ2 hd2
  rw [← hs] at this
  unfold kpzF at this
  linarith

/-- **Theorem 1.4**, deterministic Borel `X`, conditional on the (1.11) lower bound `h11` for the
exponent `α* = Q − √(Q² − 2 dim_H X)` and every circle-average version `H`. -/
theorem thm_1_4_det_of_lower {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsGFFPlusCont h P) {X : Set ℂ}
    (hX : MeasurableSet X)
    (h11 : ∀ H : ℝ → ℂ → Ω → ℝ, DFGPS.IsCircleAvgVersion h P H →
      ∀ᵐ ω ∂P, ENNReal.ofReal ((dimH X).toReal -
          (Q γ - Real.sqrt (Q γ ^ 2 - 2 * (dimH X).toReal)) ^ 2 / 2) ≤
        dimH (X ∩ thickPts (fun ε z => H ε z ω)
          (Q γ - Real.sqrt (Q γ ^ 2 - 2 * (dimH X).toReal)))) :
    ∀ᵐ ω ∂P, dimQ (D (h ω)) X ≠ ⊤ ∧
      (dimH X).toReal = xiGamma γ * Q γ * (dimQ (D (h ω)) X).toReal
        - xiGamma γ ^ 2 / 2 * (dimQ (D (h ω)) X).toReal ^ 2 := by
  obtain ⟨H, hH⟩ := LQGMetricKPZ.exists_circleAvgVersion P hh
  filter_upwards [thm_1_4_core_of_lower hγ0 hγ2 hD P hh hH hX rfl (h11 H hH)] with ω hω
  exact ⟨hω.1, kpz_eq_of_core hγ0 hγ2 hω.2.1⟩

/-- **Theorem 1.4**, random Borel `X` independent of `h` (R2), conditional on the (1.11) lower bound
for every `ω'`. -/
theorem thm_1_4_indep_of_lower {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsGFFPlusCont h P)
    {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    {X : Ω' → Set ℂ} (hX : ∀ ω', MeasurableSet (X ω'))
    (h11 : ∀ ω', ∀ H : ℝ → ℂ → Ω → ℝ, DFGPS.IsCircleAvgVersion h P H →
      ∀ᵐ ω ∂P, ENNReal.ofReal ((dimH (X ω')).toReal -
          (Q γ - Real.sqrt (Q γ ^ 2 - 2 * (dimH (X ω')).toReal)) ^ 2 / 2) ≤
        dimH (X ω' ∩ thickPts (fun ε z => H ε z ω)
          (Q γ - Real.sqrt (Q γ ^ 2 - 2 * (dimH (X ω')).toReal)))) :
    ∀ᵐ ω' ∂P', ∀ᵐ ω ∂P, dimQ (D (h ω)) (X ω') ≠ ⊤ ∧
      (dimH (X ω')).toReal = xiGamma γ * Q γ * (dimQ (D (h ω)) (X ω')).toReal
        - xiGamma γ ^ 2 / 2 * (dimQ (D (h ω)) (X ω')).toReal ^ 2 :=
  Eventually.of_forall fun ω' => thm_1_4_det_of_lower hγ0 hγ2 hD P hh (hX ω') (h11 ω')

end LQGMetricKPZ.Internal.Final
