import LQGMetricKPZ.Infrastructure.Energy.Basic
import LQGMetricKPZ.Infrastructure.Frostman.MassDistribution

/-!
# The energy method

`ofReal_le_dimH_of_energy_lt_top` (G-A9, Peres–Mörters Thm 4.27): if `ν` is a finite measure with
`energy b ν < ⊤` and `ν F ≠ 0` (outer measure; `F` arbitrary) then `ofReal b ≤ dimH F`.

Route: the potential `x ↦ ∫ ‖x - y‖^(-b) dν(y)` is finite `ν`-a.e.; at such `x`, `ν {x} = 0` and
`ν (closedBall x r) ≤ r ^ b` for small `r` (dominated convergence).  Restrict `ν` to the set
`F_m` where this holds for `r ≤ 1/(m+1)`, which charges `F` for some `m`; the restriction satisfies
a Frostman bound with exponent `b` (factor `2` for centres off `F_m`), and the mass distribution
principle `le_dimH_of_frostman` applies.
-/

open MeasureTheory Metric ENNReal NNReal Filter Topology

namespace LQGMetricKPZ

section method
variable {ν : Measure ℂ} {b : ℝ}

lemma measurable_potential [SFinite ν] (b : ℝ) :
    Measurable fun x : ℂ => ∫⁻ y, rieszKernel b (x - y) ∂ν :=
  Measurable.lintegral_prod_right'
    (f := fun p : ℂ × ℂ => rieszKernel b (p.1 - p.2))
    ((measurable_rieszKernel b).comp (measurable_fst.sub measurable_snd))

lemma measure_singleton_eq_zero_of_potential_ne_top (hb : 0 < b) {x : ℂ}
    (hx : ∫⁻ y, rieszKernel b (x - y) ∂ν ≠ ⊤) : ν {x} = 0 := by
  by_contra h
  apply hx
  rw [← top_le_iff]
  calc (⊤ : ℝ≥0∞) = ⊤ * ν {x} := by simp [h]
    _ = ∫⁻ y, ({x} : Set ℂ).indicator (fun _ => (⊤ : ℝ≥0∞)) y ∂ν := by
        rw [lintegral_indicator (measurableSet_singleton x)]; simp
    _ ≤ _ := by
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ ({x} : Set ℂ)
        · rw [Set.indicator_of_mem hy, Set.mem_singleton_iff.1 hy]
          simp [rieszKernel, ENNReal.zero_rpow_of_neg (neg_neg_of_pos hb)]
        · rw [Set.indicator_of_notMem hy]; exact zero_le

lemma ofReal_rpow_mul_measure_closedBall_le (hb : 0 < b) (x : ℂ) {r : ℝ} (_hr : 0 < r) :
    ENNReal.ofReal (r ^ (-b)) * ν (closedBall x r) ≤
      ∫⁻ y, (closedBall x r).indicator (fun y => rieszKernel b (x - y)) y ∂ν := by
  rw [← lintegral_indicator_const measurableSet_closedBall]
  refine lintegral_mono fun y => ?_
  by_cases hy : y ∈ closedBall x r
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
    by_cases h0 : x - y = 0
    · simp [h0, rieszKernel, ENNReal.zero_rpow_of_neg (neg_neg_of_pos hb)]
    · rw [rieszKernel_eq_ofReal b h0]
      apply ENNReal.ofReal_le_ofReal
      refine Real.rpow_le_rpow_of_nonpos (norm_pos_iff.2 h0) ?_ (by linarith)
      rw [mem_closedBall, dist_comm, dist_eq_norm] at hy
      exact hy
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]

lemma eventually_measure_closedBall_le [IsFiniteMeasure ν] (hb : 0 < b) {x : ℂ}
    (hx : ∫⁻ y, rieszKernel b (x - y) ∂ν ≠ ⊤) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ν (closedBall x r) ≤ ENNReal.ofReal (r ^ b) := by
  have hsing := measure_singleton_eq_zero_of_potential_ne_top hb hx
  have hlim : Tendsto (fun r : ℝ => ∫⁻ y, (closedBall x r).indicator
      (fun y => rieszKernel b (x - y)) y ∂ν) (𝓝[>] 0) (𝓝 0) := by
    have := tendsto_lintegral_filter_of_dominated_convergence (μ := ν)
      (l := 𝓝[>] (0 : ℝ))
      (F := fun r y => (closedBall x r).indicator (fun y => rieszKernel b (x - y)) y)
      (f := fun _ => 0) (bound := fun y => rieszKernel b (x - y))
      (Eventually.of_forall fun r => ?_) ?_ hx ?_
    · simpa using this
    · exact ((measurable_rieszKernel b).comp (measurable_const.sub measurable_id)).indicator
        measurableSet_closedBall
    · refine Eventually.of_forall fun r => Eventually.of_forall fun y => ?_
      exact Set.indicator_le_self _ _ y
    · have : ∀ᵐ y ∂ν, y ≠ x := by rw [ae_iff]; simpa using hsing
      filter_upwards [this] with y hy
      refine tendsto_const_nhds.congr' ?_
      have : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < dist y x := by
        have hpos : 0 < dist y x := dist_pos.2 hy
        exact eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hpos)
      filter_upwards [this] with r hr
      rw [Set.indicator_of_notMem]
      rw [mem_closedBall]; exact not_le.2 hr
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∫⁻ y, (closedBall x r).indicator
      (fun y => rieszKernel b (x - y)) y ∂ν < 1 :=
    (tendsto_order.1 hlim).2 1 one_pos
  filter_upwards [hev, self_mem_nhdsWithin] with r hr hr0
  have hr0 : (0 : ℝ) < r := hr0
  have h1 := ofReal_rpow_mul_measure_closedBall_le (ν := ν) hb x hr0
  have h2 : ENNReal.ofReal (r ^ (-b)) * ν (closedBall x r) < 1 := lt_of_le_of_lt h1 hr
  calc ν (closedBall x r) = ENNReal.ofReal (r ^ b) *
        (ENNReal.ofReal (r ^ (-b)) * ν (closedBall x r)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hr0]
        simp
    _ ≤ ENNReal.ofReal (r ^ b) * 1 := by gcongr
    _ = _ := mul_one _


/-- The good set `F_m`: `ν (closedBall x r) ≤ r ^ b` for all `0 < r ≤ 1/(m+1)`. -/
def goodSet (ν : Measure ℂ) (b : ℝ) (m : ℕ) : Set ℂ :=
  {x | ∀ r : ℝ, 0 < r → r ≤ 1 / ((m : ℝ) + 1) → ν (closedBall x r) ≤ ENNReal.ofReal (r ^ b)}

lemma ae_exists_mem_goodSet [IsFiniteMeasure ν] (hb : 0 < b) (hE : energy b ν < ⊤) :
    ∀ᵐ x ∂ν, ∃ m : ℕ, x ∈ goodSet ν b m := by
  have hpot : ∀ᵐ x ∂ν, ∫⁻ y, rieszKernel b (x - y) ∂ν < ⊤ :=
    ae_lt_top (measurable_potential b) hE.ne
  filter_upwards [hpot] with x hx
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (eventually_measure_closedBall_le hb hx.ne)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (Set.mem_Ioi.1 hu)
  refine ⟨m, fun r hr hrm => hsub ⟨hr, ?_⟩⟩
  have : 1 / ((m : ℝ) + 1) < u := by simpa using hm
  linarith

lemma frostman_restrict_goodSet [IsFiniteMeasure ν] (hb : 0 < b) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ (x : ℂ) (r : ℝ), 0 < r →
      ν.restrict (goodSet ν b m) (closedBall x r) ≤ C * ENNReal.ofReal r ^ b := by
  set δ : ℝ := 1 / ((m : ℝ) + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  refine ⟨((2 : ℝ) ^ b).toNNReal + (ν Set.univ).toNNReal * ((2 / δ) ^ b).toNNReal, fun x r hr => ?_⟩
  rw [Measure.restrict_apply measurableSet_closedBall]
  rw [ENNReal.ofReal_rpow_of_pos hr]
  by_cases hne : (closedBall x r ∩ goodSet ν b m).Nonempty
  · obtain ⟨y, hyB, hyF⟩ := hne
    by_cases hr2 : 2 * r ≤ δ
    · calc ν (closedBall x r ∩ goodSet ν b m) ≤ ν (closedBall y (2 * r)) := by
            refine measure_mono (Set.inter_subset_left.trans fun z hz => ?_)
            rw [mem_closedBall] at hz hyB ⊢
            calc dist z y ≤ dist z x + dist x y := dist_triangle _ _ _
              _ ≤ 2 * r := by rw [dist_comm x y]; linarith
        _ ≤ ENNReal.ofReal ((2 * r) ^ b) := hyF _ (by positivity) hr2
        _ = ENNReal.ofReal ((2 : ℝ) ^ b) * ENNReal.ofReal (r ^ b) := by
            rw [Real.mul_rpow (by norm_num) hr.le, ENNReal.ofReal_mul (by positivity)]
        _ ≤ _ := by
            gcongr
            calc ENNReal.ofReal ((2 : ℝ) ^ b) = (((2 : ℝ) ^ b).toNNReal : ℝ≥0∞) := rfl
              _ ≤ _ := by
                norm_cast
                exact le_self_add
    · have hr3 : δ < 2 * r := not_le.1 hr2
      calc ν (closedBall x r ∩ goodSet ν b m) ≤ ν Set.univ := measure_mono (Set.subset_univ _)
        _ = ν Set.univ * 1 := (mul_one _).symm
        _ ≤ ν Set.univ * ENNReal.ofReal ((2 / δ) ^ b * r ^ b) := by
            gcongr
            rw [← ENNReal.ofReal_one]
            apply ENNReal.ofReal_le_ofReal
            rw [← Real.mul_rpow (by positivity) hr.le]
            exact Real.one_le_rpow (by rw [div_mul_eq_mul_div, le_div_iff₀ hδ0]; linarith) hb.le
        _ = ((ν Set.univ).toNNReal * ((2 / δ) ^ b).toNNReal : ℝ≥0) * ENNReal.ofReal (r ^ b) := by
            rw [ENNReal.ofReal_mul (by positivity), ← mul_assoc]
            congr 1
            rw [ENNReal.coe_mul, ENNReal.coe_toNNReal (measure_ne_top _ _)]
            rfl
        _ ≤ _ := by
            gcongr
            norm_cast
            exact le_add_self
  · rw [Set.not_nonempty_iff_eq_empty.1 hne]; simp

/-- **Energy method** (G-A9, Peres–Mörters Thm 4.27): a finite measure with finite `b`-energy that
charges `F` forces `b ≤ dimH F`.  No measurability of `F` is needed (`ν F` is the outer measure). -/
theorem ofReal_le_dimH_of_energy_lt_top [IsFiniteMeasure ν] {F : Set ℂ} (hF : ν F ≠ 0)
    (hE : energy b ν < ⊤) : ENNReal.ofReal b ≤ dimH F := by
  rcases le_or_gt b 0 with hb | hb
  · rw [ENNReal.ofReal_of_nonpos hb]; exact zero_le
  have hae := ae_exists_mem_goodSet hb hE
  have hFU : ν (F ∩ ⋃ m, goodSet ν b m) ≠ 0 := by
    intro h0
    apply hF
    have h1 : ν {x | ¬ ∃ m : ℕ, x ∈ goodSet ν b m} = 0 := by
      rw [ae_iff] at hae; exact hae
    refine le_antisymm ?_ zero_le
    calc ν F ≤ ν (F ∩ ⋃ m, goodSet ν b m) + ν {x | ¬ ∃ m : ℕ, x ∈ goodSet ν b m} := by
          refine le_trans (measure_mono ?_) (measure_union_le _ _)
          intro x hx
          by_cases hm : ∃ m : ℕ, x ∈ goodSet ν b m
          · left; obtain ⟨m, hm⟩ := hm; exact ⟨hx, Set.mem_iUnion.2 ⟨m, hm⟩⟩
          · right; exact hm
      _ = 0 := by rw [h0, h1, add_zero]
  have : ∃ m, ν (F ∩ goodSet ν b m) ≠ 0 := by
    by_contra hcon
    have hcon' : ∀ m, ν (F ∩ goodSet ν b m) = 0 := fun m => by_contra fun h => hcon ⟨m, h⟩
    apply hFU
    rw [Set.inter_iUnion]
    exact measure_iUnion_null hcon'
  obtain ⟨m, hm⟩ := this
  obtain ⟨C, hC⟩ := frostman_restrict_goodSet (ν := ν) hb m
  have hbe : ((b.toNNReal : ℝ≥0) : ℝ) = b := Real.coe_toNNReal b hb.le
  have := le_dimH_of_frostman (ν.restrict (goodSet ν b m)) (d := b.toNNReal) (C := C)
    (fun x r hr => by rw [hbe]; exact hC x r hr) (A := F)
    (fun h0 => hm (le_antisymm (le_trans (Measure.le_restrict_apply _ _) h0.le) zero_le))
  exact this

end method
end LQGMetricKPZ
