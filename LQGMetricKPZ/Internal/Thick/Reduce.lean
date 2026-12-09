import LQGMetricKPZ.Internal.Thick.FieldOps
import LQGMetricKPZ.Infrastructure.Frostman.Capacitability

/-!
# Packet T3b: reductions of the lower bound to compact sets in the unit square

* `thick_lower_ae_compact`: compact `K` inside a translate `c + [0,1)²` with `μH[d] K ≠ 0`
  (translation of the field by `c`).
* `thick_lower_ae_pos`: for `d < dim_H A` and `b < d - α²/2` (`α ∈ [0,2]`), almost surely
  `b ≤ dim_H (A ∩ T^α)`, for a measurable `A` (compact `K ⊆ A` with `μH[d] K ≠ 0`, countably many
  closed half-unit squares).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open LQGMetric

namespace LQGMetricKPZ

open Internal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC} {H : ℝ → ℂ → Ω → ℝ}

theorem thick_lower_ae_compact (hh : IsWholePlaneGFF h P) (hH : DFGPS.IsCircleAvgVersion h P H)
    {K : Set ℂ} (hK : IsCompact K) {c : ℂ} (hKc : ∀ z ∈ K, z - c ∈ perfUnitHalfOpen) {d : ℝ}
    (hd : 0 < d) (hμH : μH[d] K ≠ 0) {α : ℝ} (hα0 : 0 ≤ α) (hα2 : α ≤ 2) {b : ℝ}
    (hb : b < d - α ^ 2 / 2) :
    ∀ᵐ ω ∂P, ENNReal.ofReal b ≤ dimH (K ∩ thickPts (fun ε z => H ε z ω) α) := by
  set e : ℂ ≃ᵢ ℂ := IsometryEquiv.subRight c with he
  have hK' : IsCompact (e '' K) := hK.image e.continuous
  have hsq : e '' K ⊆ perfUnitHalfOpen := by
    rintro _ ⟨z, hz, rfl⟩; exact hKc z hz
  have hμ' : μH[d] (e '' K) ≠ 0 := by rwa [IsometryEquiv.hausdorffMeasure_image]
  have key := thick_lower_ae_unit (isWholePlaneGFF_translate hh c)
    (isCircleAvgVersion_translate hh hH c) hK' hsq hd hμ' hα0 hα2 hb
  filter_upwards [key] with ω hω
  refine hω.trans ?_
  rw [← (IsometryEquiv.addRight c).dimH_image]
  refine dimH_mono ?_
  rintro _ ⟨y, ⟨⟨z, hz, rfl⟩, hy⟩, rfl⟩
  refine ⟨?_, ?_⟩
  · simpa [he] using hz
  · have h3 : Tendsto (fun ε => H ε (z - c + c) ω / Real.log ε⁻¹) (𝓝[>] 0) (𝓝 α) := hy
    rw [sub_add_cancel] at h3
    show Tendsto (fun ε => H ε (z - c + c) ω / Real.log ε⁻¹) (𝓝[>] 0) (𝓝 α)
    rw [sub_add_cancel]
    exact h3

/-- countably many closed half-unit squares cover the plane -/
lemma exists_piece {K : Set ℂ} {d : ℝ} (hμH : μH[d] K ≠ 0) :
    ∃ k : ℤ × ℤ, μH[d] (K ∩ {z : ℂ | (k.1 : ℝ) / 2 ≤ z.re ∧ z.re ≤ (k.1 : ℝ) / 2 + 1 / 2 ∧
      (k.2 : ℝ) / 2 ≤ z.im ∧ z.im ≤ (k.2 : ℝ) / 2 + 1 / 2}) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply hμH
  have : K = ⋃ k : ℤ × ℤ, K ∩ {z : ℂ | (k.1 : ℝ) / 2 ≤ z.re ∧ z.re ≤ (k.1 : ℝ) / 2 + 1 / 2 ∧
      (k.2 : ℝ) / 2 ≤ z.im ∧ z.im ≤ (k.2 : ℝ) / 2 + 1 / 2} := by
    ext z
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    refine ⟨fun hz => ⟨(⌊2 * z.re⌋, ⌊2 * z.im⌋), hz, ?_⟩, fun ⟨_, hz, _⟩ => hz⟩
    have h1 := Int.floor_le (2 * z.re)
    have h2 := Int.lt_floor_add_one (2 * z.re)
    have h3 := Int.floor_le (2 * z.im)
    have h4 := Int.lt_floor_add_one (2 * z.im)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only <;> linarith
  rw [this]
  exact measure_iUnion_null_iff.2 hcon

theorem thick_lower_ae_pos (hh : IsWholePlaneGFF h P) (hH : DFGPS.IsCircleAvgVersion h P H)
    {A : Set ℂ} (hA : MeasurableSet A) {α : ℝ} (hα0 : 0 ≤ α) (hα2 : α ≤ 2) {d b : ℝ}
    (hd : 0 < d) (hdA : ENNReal.ofReal d < dimH A) (hb : b < d - α ^ 2 / 2) :
    ∀ᵐ ω ∂P, ENNReal.ofReal b ≤ dimH (A ∩ thickPts (fun ε z => H ε z ω) α) := by
  have hμA : μH[d] A ≠ 0 := by
    have := hausdorffMeasure_of_lt_dimH (s := A) (d := d.toNNReal)
      (by rwa [ENNReal.ofReal] at hdA)
    rw [Real.coe_toNNReal _ hd.le] at this
    rw [this]; exact ENNReal.top_ne_zero
  obtain ⟨K, hKA, hKc, hKμ⟩ := exists_compact_hausdorffMeasure_ne_zero hd hA.analyticSet hμA
  obtain ⟨k, hk⟩ := exists_piece hKμ
  set Q : Set ℂ := {z : ℂ | (k.1 : ℝ) / 2 ≤ z.re ∧ z.re ≤ (k.1 : ℝ) / 2 + 1 / 2 ∧
      (k.2 : ℝ) / 2 ≤ z.im ∧ z.im ≤ (k.2 : ℝ) / 2 + 1 / 2} with hQ
  have hQc : IsClosed Q := by
    have h1 : IsClosed {z : ℂ | (k.1 : ℝ) / 2 ≤ z.re} := isClosed_le continuous_const Complex.continuous_re
    have h2 : IsClosed {z : ℂ | z.re ≤ (k.1 : ℝ) / 2 + 1 / 2} := isClosed_le Complex.continuous_re continuous_const
    have h3 : IsClosed {z : ℂ | (k.2 : ℝ) / 2 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
    have h4 : IsClosed {z : ℂ | z.im ≤ (k.2 : ℝ) / 2 + 1 / 2} := isClosed_le Complex.continuous_im continuous_const
    exact h1.inter (h2.inter (h3.inter h4))
  have hKQ : IsCompact (K ∩ Q) := hKc.inter_right hQc
  have key := thick_lower_ae_compact hh hH hKQ (c := (⟨(k.1 : ℝ) / 2, (k.2 : ℝ) / 2⟩ : ℂ))
    (fun z hz => by
      obtain ⟨_, a1, a2, a3, a4⟩ := hz
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith) hd hk hα0 hα2 hb
  filter_upwards [key] with ω hω
  refine hω.trans (dimH_mono ?_)
  exact inter_subset_inter (inter_subset_left.trans hKA) subset_rfl

end LQGMetricKPZ
