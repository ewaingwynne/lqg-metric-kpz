import LQGMetricKPZ.Infrastructure.Frostman.IncreasingSets
import LQGMetricKPZ.Infrastructure.Frostman.Construct
import LQGMetricKPZ.Infrastructure.Frostman.HContentCompact
import QuantumZipper.Proofs.Thm18.G4CMeasLusin

/-!
# Capacitability of analytic sets for the dyadic net content

An analytic subset `A` of a half-open unit square with positive net content contains a compact
set of positive Hausdorff content (Kechris, Thm 30.13; Davies).  The argument follows
`QuantumZipper.Proofs.Thm18.G4CMeasLusin` (`lusin_inner`), with the finite measure replaced by
`netContent`, whose continuity along increasing unions is `netContent_iUnion_of_monotone_real`.
The inner regularity of `μH[d]` on analytic sets, in the "nonzero" form, follows.
-/

namespace LQGMetricKPZ

open MeasureTheory Set Filter Topology Metric
open QuantumZipper.Thm18Asm.G4Core
open scoped ENNReal NNReal

namespace Frostman

/-- One step of the recursion for `netContent`: the next bound is chosen losing at most `ε`. -/
lemma netContent_lusin_step (d : ℝ) (f : (ℕ → ℕ) → ℂ) {ε : ℝ≥0∞} (hε : ε ≠ 0) (k : ℕ)
    (m : ℕ → ℕ) (hfin : netContent d (f '' lusinCyl k m) ≠ ⊤) :
    ∃ j, netContent d (f '' lusinCyl k m) ≤
      netContent d (f '' lusinCyl (k + 1) (Function.update m k j)) + ε := by
  have hsup : netContent d (f '' lusinCyl k m) =
      ⨆ j, netContent d (f '' lusinCyl (k + 1) (Function.update m k j)) := by
    rw [lusinCyl_eq_iUnion k m, image_iUnion]
    exact netContent_iUnion_of_monotone_real d
      (fun j j' h => image_mono (lusinCyl_mono_update k m h))
  have hlt : netContent d (f '' lusinCyl k m) < netContent d (f '' lusinCyl k m) + ε :=
    ENNReal.lt_add_right hfin hε
  rw [hsup, ENNReal.iSup_add] at hlt
  obtain ⟨j, hj⟩ := lt_iSup_iff.1 hlt
  refine ⟨j, ?_⟩
  rw [hsup]
  exact hj.le

lemma isBounded_dSq (n : ℕ) (k : ℤ × ℤ) : Bornology.IsBounded (dSq n k) := by
  rcases (dSq n k).eq_empty_or_nonempty with h | ⟨z, hz⟩
  · rw [h]; exact Bornology.isBounded_empty
  · refine Metric.isBounded_iff.2 ⟨2 * (1 / 2) ^ n, fun x hx y hy => ?_⟩
    exact (dist_lt_of_mem_dSq hx hy).le

end Frostman

/-- **Capacitability** (Davies / Kechris 30.13): an analytic subset of a half-open unit square with
nonzero net content contains a compact set of nonzero Hausdorff content. -/
theorem exists_compact_hContent_pos {d : ℝ} (hd : 0 < d) {A : Set ℂ}
    (hA : MeasureTheory.AnalyticSet A) (k : ℤ × ℤ) (hAk : A ⊆ Frostman.dSq 0 k)
    (hM : netContent d A ≠ 0) :
    ∃ K ⊆ A, IsCompact K ∧ hContent d K ≠ 0 := by
  rw [AnalyticSet] at hA
  rcases hA with rfl | ⟨f, hf, rfl⟩
  · exact absurd (measure_empty (μ := netContent d)) hM
  have hone : ∀ S : Set ℂ, S ⊆ Frostman.dSq 0 k → netContent d S ≠ ⊤ := by
    intro S hS
    refine ne_top_of_le_ne_top ?_ (measure_mono hS)
    refine ne_top_of_le_ne_top ?_ (netContent_dSq_le d 0 k)
    exact ENNReal.rpow_ne_top_of_nonneg hd.le (by simp)
  have hMtop : netContent d (range f) ≠ ⊤ := hone _ hAk
  set δ : ℝ≥0∞ := netContent d (range f) / 2 with hδdef
  have hδ0 : δ ≠ 0 := by
    rw [hδdef]; exact (ENNReal.div_pos hM (by norm_num)).ne'
  have hδtop : δ ≠ ⊤ := ENNReal.div_ne_top hMtop (by norm_num)
  have h2δ : netContent d (range f) = δ + δ := by
    rw [hδdef, ENNReal.add_halves]
  obtain ⟨ε', hε'pos, hsum⟩ := ENNReal.exists_pos_sum_of_countable hδ0 ℕ
  have hstep : ∀ (k' : ℕ) (m : ℕ → ℕ), ∃ j, netContent d (f '' lusinCyl k' m) ≤
      netContent d (f '' lusinCyl (k' + 1) (Function.update m k' j)) + (ε' k' : ℝ≥0∞) := fun k' m =>
    Frostman.netContent_lusin_step d f (by simpa using (hε'pos k').ne') k' m
      (hone _ ((image_subset_range _ _).trans hAk))
  choose J hJ using hstep
  set m := lusinLim J with hm
  have hbound : ∀ k', netContent d (range f) ≤
      netContent d (f '' lusinCyl k' m) + ∑ i ∈ Finset.range k', (ε' i : ℝ≥0∞) := by
    intro k'
    induction k' with
    | zero => simp [lusinCyl_zero, image_univ]
    | succ k' ih =>
      have e1 : lusinCyl k' m = lusinCyl k' (lusinSeq J k') :=
        lusinCyl_congr (fun i hi => (lusinSeq_agree J k' i hi).symm)
      have e2 : lusinCyl (k' + 1) m = lusinCyl (k' + 1) (lusinSeq J (k' + 1)) :=
        lusinCyl_congr (fun i hi => (lusinSeq_agree J (k' + 1) i hi).symm)
      calc netContent d (range f)
          ≤ netContent d (f '' lusinCyl k' m) + ∑ i ∈ Finset.range k', (ε' i : ℝ≥0∞) := ih
        _ ≤ (netContent d (f '' lusinCyl (k' + 1) m) + ε' k') +
              ∑ i ∈ Finset.range k', (ε' i : ℝ≥0∞) := by
          gcongr
          rw [e1, e2]
          exact hJ k' (lusinSeq J k')
        _ = _ := by rw [Finset.sum_range_succ]; ring
  -- lower bound on the net content of the cylinder images
  have hlow : ∀ k', δ ≤ netContent d (f '' lusinCyl k' m) := by
    intro k'
    have h1 : δ + δ ≤ netContent d (f '' lusinCyl k' m) + δ := by
      rw [← h2δ]
      exact (hbound k').trans (add_le_add_right ((ENNReal.sum_le_tsum _).trans hsum.le) _)
    exact (ENNReal.add_le_add_iff_right hδtop).1 h1
  set c : ℝ≥0∞ := (4 : ℝ≥0∞) * 8 ^ d with hc
  have hc0 : c ≠ 0 :=
    mul_ne_zero (by norm_num) (ENNReal.rpow_pos_of_nonneg (by norm_num) hd.le).ne'
  have hcT : c ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.rpow_ne_top_of_nonneg hd.le (by norm_num))
  have hhlow : ∀ k', δ ≤ c * hContent d (closure (f '' lusinCyl k' m)) := fun k' =>
    (hlow k').trans ((netContent_le_hContent hd k ((image_subset_range _ _).trans hAk)).trans
      (by gcongr; exact subset_closure))
  have hKc : ∀ k', IsCompact (closure (f '' lusinCyl k' m)) := fun k' =>
    Metric.isCompact_of_isClosed_isBounded isClosed_closure
      (((Frostman.isBounded_dSq 0 k).subset ((image_subset_range _ _).trans hAk)).closure)
  have hanti : Antitone (fun k' => closure (f '' lusinCyl k' m)) := fun k' l h =>
    closure_mono (image_mono (lusinCyl_antitone m h))
  have hinter := hContent_iInter_of_antitone_compact hd hKc hanti
  refine ⟨f '' lusinBox m, image_subset_range _ _, (lusinBox_isCompact m).image hf, ?_⟩
  intro h0
  have hle : hContent d (⋂ k', closure (f '' lusinCyl k' m)) ≤ hContent d (f '' lusinBox m) :=
    measure_mono (lusin_iInter_closure_subset hf m)
  rw [h0, nonpos_iff_eq_zero, hinter] at hle
  have : δ ≤ c * ⨅ k', hContent d (closure (f '' lusinCyl k' m)) := by
    rw [ENNReal.mul_iInf_of_ne hc0 hcT]
    exact le_iInf hhlow
  rw [hle, mul_zero] at this
  exact hδ0 (nonpos_iff_eq_zero.1 this)

/-- Analytic sets are closed under intersection with analytic sets. -/
lemma analyticSet_inter' {A B : Set ℂ} (hA : AnalyticSet A) (hB : AnalyticSet B) :
    AnalyticSet (A ∩ B) := by
  have := AnalyticSet.iInter (ι := Bool) (s := fun b => cond b A B)
    (fun b => by cases b <;> simpa)
  convert this using 1
  ext x; simp [Set.mem_iInter, Bool.forall_bool, and_comm]

/-- **Inner regularity of `μH[d]` on analytic sets**, nonzero form. -/
theorem exists_compact_hausdorffMeasure_ne_zero {d : ℝ} (hd : 0 < d) {A : Set ℂ}
    (hA : MeasureTheory.AnalyticSet A) (h : μH[d] A ≠ 0) :
    ∃ K ⊆ A, IsCompact K ∧ μH[d] K ≠ 0 := by
  have hcover : A = ⋃ k : ℤ × ℤ, A ∩ Frostman.dSq 0 k := by
    ext z; simp only [mem_iUnion, mem_inter_iff]
    exact ⟨fun hz => ⟨Frostman.idx 0 z, hz, rfl⟩, fun ⟨_, hz, _⟩ => hz⟩
  obtain ⟨k, hk⟩ : ∃ k : ℤ × ℤ, μH[d] (A ∩ Frostman.dSq 0 k) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply h
    rw [hcover]
    exact measure_iUnion_null_iff.2 hcon
  have hAk : AnalyticSet (A ∩ Frostman.dSq 0 k) :=
    analyticSet_inter' hA (Frostman.measurableSet_dSq 0 k).analyticSet
  have hM : netContent d (A ∩ Frostman.dSq 0 k) ≠ 0 := by
    intro hN
    apply hk
    apply hausdorffMeasure_eq_zero_of_hContent_eq_zero hd
    have := hContent_le_netContent hd (A ∩ Frostman.dSq 0 k)
    rw [hN, mul_zero] at this
    exact nonpos_iff_eq_zero.1 this
  obtain ⟨K, hKA, hKc, hK⟩ := exists_compact_hContent_pos hd hAk k inter_subset_right hM
  refine ⟨K, hKA.trans inter_subset_left, hKc, fun h0 => hK ?_⟩
  exact nonpos_iff_eq_zero.1 ((hContent_le_hausdorffMeasure hd K).trans h0.le)

end LQGMetricKPZ
