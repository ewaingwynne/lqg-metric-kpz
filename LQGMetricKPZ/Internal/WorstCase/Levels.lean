import LQGMetricKPZ.Internal.Tiling.Basic
import LQGMetricKPZ.Internal.WorstCase.SmallCovers

/-!
# From per-level sums over dyadic squares to a Hausdorff dimension bound
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal.WC

open LQGMetric MeasureTheory Set Finset
open scoped ENNReal NNReal

lemma ediam_image_eq_qdiam (d : ContMetric) (A : Set ℂ) :
    Metric.ediam (d.pt '' A) = qdiam d A := by
  unfold qdiam Metric.ediam
  simp only [iSup_image]
  refine iSup_congr fun u => iSup_congr fun hu => iSup_congr fun v => iSup_congr fun hv => ?_
  rw [edist_dist]; rfl

instance : Countable DSq :=
  Function.Injective.countable (f := fun q : DSq => (q.n, q.i, q.j)) (fun a b h => by
    simp only [Prod.mk.injEq] at h
    exact DSq.ext h.1 h.2.1 h.2.2)

/-- **From dyadic covers with small `ℓ`-sums to a bound on the quantum dimension.** -/
theorem dimH_le_of_levels (d : ContMetric) {X : Set ℂ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (H : ∀ η : ℝ, 0 < η → ∃ T : ℕ → Finset DSq, X ⊆ (⋃ n, ⋃ q ∈ T n, q.set) ∧
      ∑' n, ∑ q ∈ T n, qdiam d q.set ^ ℓ ≤ ENNReal.ofReal η) :
    dimH (d.pt '' X) ≤ ENNReal.ofReal ℓ := by
  letI : MeasurableSpace d.Space := borel d.Space
  haveI : BorelSpace d.Space := ⟨rfl⟩
  classical
  have hnull : μH[ℓ] (d.pt '' X) = 0 := by
    refine hausdorffMeasure_eq_zero_of_small_covers' (ι := ℕ × DSq) hℓ ?_
    intro r hr ε hε
    -- choose the tolerance
    set ρ : ℝ := (min r 1).toReal with hρ
    have hρ0 : 0 < ρ := ENNReal.toReal_pos (lt_min hr one_pos).ne' (ne_top_of_le_ne_top
      ENNReal.one_ne_top (min_le_right _ _))
    have hρr : ENNReal.ofReal ρ ≤ r := by
      rw [hρ, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))]
      exact min_le_left _ _
    set η : ℝ := min (ε : ℝ) (ρ ^ ℓ) with hη
    have hη0 : 0 < η := lt_min (by exact_mod_cast hε) (Real.rpow_pos_of_pos hρ0 _)
    obtain ⟨T, hcov, hsum⟩ := H η hη0
    refine ⟨fun i => if i.2 ∈ T i.1 then d.pt '' i.2.set else ∅, ?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := hy
      obtain ⟨n, hn⟩ := mem_iUnion.1 (hcov hz)
      obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.1 hn
      exact mem_iUnion.2 ⟨(n, q), by simp only [hq, ite_true]; exact ⟨z, hzq, rfl⟩⟩
    · intro i
      by_cases hi : i.2 ∈ T i.1
      · simp only [hi, ite_true]
        rw [ediam_image_eq_qdiam]
        have h1 : qdiam d i.2.set ^ ℓ ≤ ENNReal.ofReal η :=
          calc qdiam d i.2.set ^ ℓ ≤ ∑ q ∈ T i.1, qdiam d q.set ^ ℓ :=
                Finset.single_le_sum (f := fun q => qdiam d q.set ^ ℓ) (fun _ _ => bot_le) hi
            _ ≤ ∑' n, ∑ q ∈ T n, qdiam d q.set ^ ℓ :=
                ENNReal.le_tsum (f := fun n => ∑ q ∈ T n, qdiam d q.set ^ ℓ) i.1
            _ ≤ _ := hsum
        have h2 : ENNReal.ofReal η ≤ ENNReal.ofReal ρ ^ ℓ := by
          rw [ENNReal.ofReal_rpow_of_nonneg hρ0.le hℓ.le]
          exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
        exact ((ENNReal.rpow_le_rpow_iff hℓ).1 (h1.trans h2)).trans hρr
      · simp [hi]
    · have hz : ∀ i : ℕ × DSq, Metric.ediam (if i.2 ∈ T i.1 then d.pt '' i.2.set else ∅) ^ ℓ =
          if i.2 ∈ T i.1 then qdiam d i.2.set ^ ℓ else 0 := by
        intro i
        by_cases hi : i.2 ∈ T i.1
        · simp only [hi, ite_true]; rw [ediam_image_eq_qdiam]
        · simp [hi, ENNReal.zero_rpow_of_pos hℓ]
      simp only [hz]
      have this : ∀ n : ℕ, ∑' q : DSq, (if q ∈ T n then qdiam d q.set ^ ℓ else 0) =
          ∑ q ∈ T n, qdiam d q.set ^ ℓ := by
        intro n
        rw [tsum_eq_sum (s := T n) (fun q hq => by simp [hq])]
        exact Finset.sum_congr rfl fun q hq => by simp [hq]
      refine (ENNReal.tsum_prod (f := fun n q => if q ∈ T n then qdiam d q.set ^ ℓ else 0)).trans_le ?_
      simp only [this]
      refine hsum.trans ?_
      exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (by simp)
  have hne : μH[ℓ] (d.pt '' X) ≠ ⊤ := by rw [hnull]; exact ENNReal.zero_ne_top
  have := dimH_le_of_hausdorffMeasure_ne_top (d := ℓ.toNNReal) (s := d.pt '' X)
    (by rwa [Real.coe_toNNReal _ hℓ.le])
  simpa [ENNReal.ofReal] using this


/-- geometric tails go to zero -/
lemma tail_small {M r : ℝ} (hM : 0 ≤ M) (hr0 : 0 ≤ r) (hr1 : r < 1) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ n₀ ≥ N,
      ∑' n, (if n₀ ≤ n then ENNReal.ofReal (M * r ^ n) else 0) ≤ ENNReal.ofReal η := by
  set f : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (M * r ^ n) with hf
  have hs : Summable fun n : ℕ => M * r ^ n := (summable_geometric_of_lt_one hr0 hr1).mul_left M
  have hfin : ∑' n, f n ≠ ⊤ := by
    rw [hf, ← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
    exact ENNReal.ofReal_ne_top
  have ht := ENNReal.tendsto_sum_nat_add f hfin
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hη)))
  refine ⟨N, fun n₀ hn₀ => ?_⟩
  have h1 := hN n₀ hn₀
  have h2 : ∑' n, (if n₀ ≤ n then f n else 0) = ∑' k, f (k + n₀) := by
    rw [← Summable.sum_add_tsum_nat_add' (k := n₀) (f := fun n => if n₀ ≤ n then f n else 0)
      ENNReal.summable]
    have : ∑ i ∈ Finset.range n₀, (if n₀ ≤ i then f i else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have := Finset.mem_range.1 hi
      simp [not_le.2 this]
    rw [this, zero_add]
    refine tsum_congr fun k => ?_
    simp
  exact (h2 ▸ h1.le :)

end LQGMetricKPZ.Internal.WC
