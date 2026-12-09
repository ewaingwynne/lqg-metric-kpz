import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Hausdorff measure zero and small covers
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal.WC

open MeasureTheory Set Metric
open scoped ENNReal NNReal

section
variable {Y : Type*} [MetricSpace Y]

private lemma ediam_rpow_le_iSup {ℓ : ℝ} (hℓ : 0 < ℓ) (s : Set Y) :
    Metric.ediam s ^ ℓ ≤ ⨆ _ : s.Nonempty, Metric.ediam s ^ ℓ := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [ENNReal.zero_rpow_of_pos hℓ]
  · exact le_iSup (fun _ : s.Nonempty => Metric.ediam s ^ ℓ) hs

/-- small covers give `μH[ℓ] = 0` -/
theorem hausdorffMeasure_eq_zero_of_small_covers [MeasurableSpace Y] [BorelSpace Y] {ℓ : ℝ}
    {A : Set Y}
    (H : ∀ r : ℝ≥0∞, 0 < r → ∀ ε : ℝ≥0, 0 < ε → ∃ t : ℕ → Set Y, A ⊆ ⋃ n, t n ∧
      (∀ n, Metric.ediam (t n) ≤ r) ∧ ∑' n, Metric.ediam (t n) ^ ℓ ≤ ε) : μH[ℓ] A = 0 := by
  rw [Measure.hausdorffMeasure_apply]
  refine le_antisymm (iSup_le fun r => iSup_le fun hr => ?_) bot_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨t, hcov, hdiam, hsum⟩ := H r hr ε hε
  rw [zero_add]
  calc (⨅ t, ⨅ (_ : A ⊆ ⋃ n, t n), ⨅ (_ : ∀ n, Metric.ediam (t n) ≤ r),
        ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ ℓ)
      ≤ ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ ℓ :=
        iInf_le_of_le t (iInf_le_of_le hcov (iInf_le_of_le hdiam le_rfl))
    _ ≤ ∑' n, Metric.ediam (t n) ^ ℓ := ENNReal.tsum_le_tsum fun n => iSup_le fun _ => le_rfl
    _ ≤ ε := hsum

/-- `μH[ℓ] A = 0` gives small covers -/
theorem exists_small_cover [MeasurableSpace Y] [BorelSpace Y] {ℓ : ℝ} (hℓ : 0 < ℓ) {A : Set Y}
    (h0 : μH[ℓ] A = 0) (r : ℝ≥0∞) (hr : 0 < r) (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ t : ℕ → Set Y, A ⊆ ⋃ n, t n ∧ (∀ n, Metric.ediam (t n) ≤ r) ∧
      ∑' n, Metric.ediam (t n) ^ ℓ ≤ ε := by
  rw [Measure.hausdorffMeasure_apply] at h0
  have h1 : (⨅ t : ℕ → Set Y, ⨅ (_ : A ⊆ ⋃ n, t n), ⨅ (_ : ∀ n, Metric.ediam (t n) ≤ r),
      ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ ℓ) = 0 := by
    refine le_antisymm ?_ bot_le
    have h3 := le_of_eq h0
    have h4 := (iSup_le_iff.1 h3) r
    exact (iSup_le_iff.1 h4) hr
  have h2 : (⨅ t : ℕ → Set Y, ⨅ (_ : A ⊆ ⋃ n, t n), ⨅ (_ : ∀ n, Metric.ediam (t n) ≤ r),
      ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ ℓ) < ε := by
    rw [h1]; exact_mod_cast hε
  simp only [iInf_lt_iff] at h2
  obtain ⟨t, hcov, hd, hs⟩ := h2
  exact ⟨t, hcov, hd, (ENNReal.tsum_le_tsum fun n => ediam_rpow_le_iSup hℓ (t n)).trans hs.le⟩


/-- small covers indexed by a countable type give `μH[ℓ] = 0` -/
theorem hausdorffMeasure_eq_zero_of_small_covers' [MeasurableSpace Y] [BorelSpace Y] {ℓ : ℝ}
    (hℓ : 0 < ℓ) {A : Set Y} {ι : Type*} [Countable ι]
    (H : ∀ r : ℝ≥0∞, 0 < r → ∀ ε : ℝ≥0, 0 < ε → ∃ t : ι → Set Y, A ⊆ ⋃ i, t i ∧
      (∀ i, Metric.ediam (t i) ≤ r) ∧ ∑' i, Metric.ediam (t i) ^ ℓ ≤ ε) : μH[ℓ] A = 0 := by
  classical
  refine hausdorffMeasure_eq_zero_of_small_covers fun r hr ε hε => ?_
  obtain ⟨t, hcov, hd, hs⟩ := H r hr ε hε
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  let t' : ℕ → Set Y := fun m => if h : ∃ i, e i = m then t h.choose else ∅
  have ht' : ∀ i, t' (e i) = t i := by
    intro i
    have h : ∃ j, e j = e i := ⟨i, rfl⟩
    have h' : t' (e i) = t h.choose := by simp [t', h]
    rw [h', he h.choose_spec]
  refine ⟨t', ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hy)
    exact mem_iUnion.2 ⟨e i, by rw [ht']; exact hi⟩
  · intro m
    by_cases h : ∃ i, e i = m
    · have h' : t' m = t h.choose := by simp [t', h]
      rw [h']; exact hd _
    · have h' : t' m = ∅ := by simp [t', h]
      rw [h']; simp
  · have hsupp : Function.support (fun m => Metric.ediam (t' m) ^ ℓ) ⊆ Set.range e := by
      intro m hm
      by_contra hnot
      apply hm
      have : ¬ ∃ i, e i = m := fun ⟨i, hi⟩ => hnot ⟨i, hi⟩
      have h' : t' m = ∅ := by simp [t', this]
      show Metric.ediam (t' m) ^ ℓ = 0
      rw [h']; simp [ENNReal.zero_rpow_of_pos hℓ]
    rw [← he.tsum_eq hsupp]
    simpa only [ht'] using hs

end

end LQGMetricKPZ.Internal.WC
