import LQGMetricKPZ.Infrastructure.Frostman.HContent
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Compactness.Compact

/-!
# Upper continuity of the Hausdorff content on decreasing compact sets

For a decreasing sequence of compact sets `Kₖ ⊆ ℂ` and `d > 0`,
`hContent d (⋂ₖ Kₖ) = ⨅ₖ hContent d (Kₖ)`.  The proof thickens a near-optimal cover of the
intersection to an open cover (`exists_hPre_thickening_le`) and uses compactness
(Cantor's intersection theorem) to see that it covers some `Kₖ`.
-/

namespace LQGMetricKPZ

open MeasureTheory Metric Filter Topology
open scoped ENNReal NNReal

namespace Frostman

/-- Thickening a set slightly costs arbitrarily little in the Hausdorff-content premeasure. -/
lemma exists_hPre_thickening_le {d : ℝ} (hd : 0 < d) (s : Set ℂ) {η : ℝ≥0∞} (hη : η ≠ 0) :
    ∃ δ : ℝ≥0, 0 < δ ∧ hPre d (thickening (δ : ℝ) s) ≤ hPre d s + η := by
  by_cases hs : s = ∅
  · exact ⟨1, one_pos, by simp [hs, hPre]⟩
  by_cases ht : ediam s = ⊤
  · refine ⟨1, one_pos, ?_⟩
    have : hPre d s = ⊤ := by simp [hPre, hs, ht, ENNReal.top_rpow_of_pos hd]
    simp [this]
  have hfin : ediam s ^ d ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hd.le ht
  set a := ediam s with ha
  have hcont : Continuous fun δ : ℝ≥0 => (a + ((2 * δ : ℝ≥0) : ℝ≥0∞)) ^ d :=
    (ENNReal.continuous_rpow_const.comp
      (continuous_const.add (ENNReal.continuous_coe.comp (continuous_const.mul continuous_id))))
  have h0 : (a + ((2 * (0 : ℝ≥0) : ℝ≥0) : ℝ≥0∞)) ^ d < a ^ d + η := by
    simpa using ENNReal.lt_add_right hfin hη
  have hev : ∀ᶠ δ : ℝ≥0 in 𝓝[>] (0 : ℝ≥0), (a + ((2 * δ : ℝ≥0) : ℝ≥0∞)) ^ d < a ^ d + η :=
    (hcont.continuousAt.eventually (gt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, hδ, hδ0⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨δ, hδ0, ?_⟩
  have hne : thickening (δ : ℝ) s ≠ ∅ := by
    rw [Ne, thickening_eq_empty_iff]
    push Not
    exact ⟨by exact_mod_cast hδ0, Set.nonempty_iff_ne_empty.2 hs⟩
  simp only [hPre, hne, hs, ite_false]
  refine le_trans (ENNReal.rpow_le_rpow (ediam_thickening_le δ |>.trans (by simpa using le_rfl)) hd.le) hδ.le

end Frostman

/-- Upper continuity of the Hausdorff content along decreasing compact sets. -/
theorem hContent_iInter_of_antitone_compact {d : ℝ} (hd : 0 < d) {K : ℕ → Set ℂ}
    (hK : ∀ k, IsCompact (K k)) (hanti : Antitone K) :
    hContent d (⋂ k, K k) = ⨅ k, hContent d (K k) := by
  refine le_antisymm (le_iInf fun k => measure_mono (Set.iInter_subset _ k)) ?_
  show _ ≤ OuterMeasure.ofFunction (Frostman.hPre d) (Frostman.hPre_empty d) _
  rw [OuterMeasure.ofFunction_apply]
  refine le_iInf₂ fun t ht => ?_
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨η, hηpos, hηsum⟩ := ENNReal.exists_pos_sum_of_countable (ε := (ε : ℝ≥0∞))
    (by exact_mod_cast hε.ne') ℕ
  have hδ : ∀ i, ∃ δ : ℝ≥0, 0 < δ ∧
      Frostman.hPre d (Metric.thickening (δ : ℝ) (t i)) ≤ Frostman.hPre d (t i) + η i := fun i =>
    Frostman.exists_hPre_thickening_le hd (t i) (by exact_mod_cast (hηpos i).ne')
  choose δ hδpos hδle using hδ
  set U : Set ℂ := ⋃ i, Metric.thickening (δ i : ℝ) (t i) with hU
  have hUopen : IsOpen U := isOpen_iUnion fun i => Metric.isOpen_thickening
  have hsub : (⋂ k, K k) ⊆ U := fun x hx =>
    Set.mem_iUnion.2 (let ⟨i, hi⟩ := Set.mem_iUnion.1 (ht hx)
      ⟨i, Metric.self_subset_thickening (by exact_mod_cast hδpos i) _ hi⟩)
  have hex : ∃ k, K k ⊆ U := by
    by_contra hcon
    push Not at hcon
    have hne : ∀ k, (K k \ U).Nonempty := fun k => Set.sdiff_nonempty.2 (hcon k)
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun k => K k \ U) (fun i => Set.sdiff_subset_sdiff_left (hanti (Nat.le_succ i))) hne
      ((hK 0).diff hUopen) (fun k => (hK k).isClosed.sdiff hUopen)
    rw [Set.mem_iInter] at hx
    exact (hx 0).2 (hsub (Set.mem_iInter.2 fun k => (hx k).1))
  obtain ⟨k, hk⟩ := hex
  calc ⨅ j, hContent d (K j) ≤ hContent d (K k) := iInf_le _ k
    _ ≤ hContent d U := measure_mono hk
    _ ≤ ∑' i, hContent d (Metric.thickening (δ i : ℝ) (t i)) := measure_iUnion_le _
    _ ≤ ∑' i, (Frostman.hPre d (t i) + η i) :=
        ENNReal.tsum_le_tsum fun i => (hContent_le_hPre d _).trans (hδle i)
    _ = ∑' i, Frostman.hPre d (t i) + ∑' i, (η i : ℝ≥0∞) := ENNReal.tsum_add
    _ ≤ _ := by gcongr
