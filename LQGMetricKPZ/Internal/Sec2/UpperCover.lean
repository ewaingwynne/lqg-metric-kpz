import LQGMetricKPZ.Internal.Sec2.UpperEvent
import LQGMetricKPZ.Internal.KPZ.LowerCover
import LQGMetricKPZ.Internal.KPZ.Lem31
import LQGMetricKPZ.Internal.CircleAvg.Lem23

/-!
# Upper bound of Theorem 1.5: covering and Borel–Cantelli for one block

For a normalized whole-plane GFF `h` with circle-average version `H`, a set `X` with
`dim_H X < x`, `ℓ ∈ (0, 4 d_γ/γ²)`, `ζ` with `ζ² < 1/2`, and a tail exponent `ν` with
`x < ξ(Q - M)ℓ + ν` (`M = M_{α,ζ}`; `ν = 0`, or `0 < m` and `ν ≤ m²/2`, or `M < 0` and
`ν ≤ M²/2`), almost surely `dim^γ (X ∩ T^α) ≤ ℓ`.

Route (S1 §5.5 steps 3-11 with the repairs F1, F2, P4, P8): cover `X ∩ B̄_n` by balls with
`∑ s^x` tiny (deterministic); on the a.s. Lemma 2.3 event, Lemma 2.2 puts every ball meeting the block
`X_n^{α,ζ}` in the event `A` of `UpperEvent`; the sum of `1_A D_h(B_s; B_{2s})^ℓ` over the cover has
expectation `≤ ∑ s^x` (`ball_event_bound` with `s^{e} C₂ ≤ s^x` for small `s`), and Markov plus
Borel–Cantelli give summability.  The a.s. constant `K` bounding `|h_1|` on the compact set is dealt
with by a countable intersection over `K ∈ ℕ` (it is absorbed into `C₂`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal

open LQGMetric LQGMetric.Blueprint MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

variable {γ : ℝ} {D : DistC → ContMetric} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {h : Ω → DistC} {H : ℝ → ℂ → Ω → ℝ}

/-- One block `X_n^{α,ζ}` and one bound `K` for `|h_1|` on `B̄_n`. -/
theorem ae_block_dimQ_le (hγ0 : 0 < γ) (hγ2 : γ < 2) (hD : IsStrongLQGMetric γ D)
    (hh : IsNormalizedWPGFF h P) (hH : DFGPS.IsCircleAvgVersion h P H) {X : Set ℂ}
    {α ζ ℓ x ν : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hℓ0 : 0 < ℓ) (hℓB : ℓ < 4 * dGamma γ / γ ^ 2)
    (hx : dimH X < ENNReal.ofReal x)
    (hν : ν = 0 ∨ (0 < mLo α ζ ∧ ν ≤ mLo α ζ ^ 2 / 2) ∨ (mHi α ζ < 0 ∧ ν ≤ mHi α ζ ^ 2 / 2))
    (hxe : x < xiGamma γ * (Q γ - mHi α ζ) * ℓ + ν) (n : ℕ) (K : ℝ) :
    ∀ᵐ ω ∂P, Lem23Event (fun ε z => H ε z ω) ζ →
      (∀ z : ℂ, ‖z‖ ≤ n → |H 1 z ω| ≤ K) →
      ∀ W : Set ℂ, W ⊆ X →
        dimQ (D (h ω)) (thickBlock (fun ε z => H ε z ω) α ζ n W) ≤ ENNReal.ofReal ℓ := by
  classical
  set m := mLo α ζ with hm
  set M := mHi α ζ with hM
  set ξ := xiGamma γ with hξ
  set Y : Set ℂ := X ∩ Metric.closedBall 0 n with hY
  have hdY : dimH Y < ENNReal.ofReal x := lt_of_le_of_lt (dimH_mono Set.inter_subset_left) hx
  have hxpos : 0 < x := ENNReal.ofReal_pos.1 (lt_of_le_of_lt bot_le hx)
  rcases Y.eq_empty_or_nonempty with hY0 | hne
  · refine Eventually.of_forall fun ω _ _ W hW => ?_
    have : thickBlock (fun ε z => H ε z ω) α ζ n W ⊆ ∅ := by
      intro z hz
      obtain ⟨hzW, hzn, -⟩ := hz
      have : z ∈ Y := ⟨hW hzW, by simpa using hzn⟩
      rw [hY0] at this; exact this
    rw [Set.subset_empty_iff.1 this]; simp [dimQ]
  obtain ⟨C₂, hC₂0, hC₂⟩ := ball_event_bound hγ0 hγ2 hD hℓ0 hℓB m M K ν hν
  have hδ : 0 < ξ * (Q γ - M) * ℓ + ν - x := sub_pos.2 hxe
  obtain ⟨r₁, hr₁, habs⟩ := exists_pow_absorb hC₂0 hδ
  set r₂ : ℝ := min r₁ (1 / 2) with hr₂
  have hr₂0 : 0 < r₂ := lt_min hr₁ (by norm_num)
  -- the covers
  have hcov : ∀ k : ℕ, ∃ (z : ℕ → ℂ) (s : ℕ → ℝ), (∀ j, z j ∈ Y) ∧ (∀ j, 0 < s j) ∧
      Y ⊆ ⋃ j, Metric.ball (z j) (s j) ∧
      ∑' j, ENNReal.ofReal (s j) ^ x < min ((4⁻¹ : ℝ≥0∞) ^ k) (ENNReal.ofReal r₂ ^ x) := by
    intro k
    refine exists_ball_cover_centres hne hdY (lt_min ?_ ?_)
    · exact ENNReal.pow_pos (by norm_num) k
    · exact ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hr₂0) ENNReal.ofReal_ne_top
  choose z s hzY hs hcover hsum using hcov
  have hsr : ∀ k j, s k j < r₂ := by
    intro k j
    have h1 : ENNReal.ofReal (s k j) ^ x < ENNReal.ofReal r₂ ^ x :=
      lt_of_le_of_lt (ENNReal.le_tsum (f := fun j => ENNReal.ofReal (s k j) ^ x) j)
        (lt_of_lt_of_le (hsum k) (min_le_right _ _))
    exact (ENNReal.ofReal_lt_ofReal_iff hr₂0).1 ((ENNReal.rpow_lt_rpow_iff hxpos).1 h1)
  have hs12 : ∀ k j, s k j ≤ 1 / 2 := fun k j => ((hsr k j).trans_le (min_le_right _ _)).le
  have hsr1 : ∀ k j, s k j < r₁ := fun k j => (hsr k j).trans_le (min_le_left _ _)
  have hsx : ∀ k, ∑' j, ENNReal.ofReal (s k j) ^ x ≤ (4⁻¹ : ℝ≥0∞) ^ k :=
    fun k => (hsum k).le.trans (min_le_left _ _)
  -- random variables
  set Φ : ℕ → ℕ → Ω → ℝ≥0∞ := fun k j ω => internalDiam (D (h ω)) (Metric.ball (z k j) (s k j))
    (Metric.ball (z k j) (2 * s k j)) with hΦ
  set A : ℕ → ℕ → Set Ω := fun k j => ballEvent h m M K (s k j) (z k j) with hA
  set S : ℕ → Ω → ℝ≥0∞ := fun k ω => ∑' j, (A k j).indicator (fun ω => Φ k j ω ^ ℓ) ω with hS
  have hΦm : ∀ k j, AEMeasurable (Φ k j) P := fun k j =>
    aemeasurable_internalDiam_ball hγ0 hγ2 hD hℓ0 hℓB P h hh (hs k j) (z k j)
  have hSm : ∀ k, AEMeasurable (S k) P := fun k =>
    AEMeasurable.tsum fun j =>
      ((hΦm k j).pow_const ℓ).indicator (measurableSet_ballEvent hh.1 m M K (s k j) (z k j))
  have hSi : ∀ k, ∫⁻ ω, S k ω ∂P ≤ (4⁻¹ : ℝ≥0∞) ^ k := by
    intro k
    calc ∫⁻ ω, S k ω ∂P
        = ∑' j, ∫⁻ ω, (A k j).indicator (fun ω => Φ k j ω ^ ℓ) ω ∂P :=
          lintegral_tsum fun j =>
            ((hΦm k j).pow_const ℓ).indicator (measurableSet_ballEvent hh.1 m M K (s k j) (z k j))
      _ ≤ ∑' j, ENNReal.ofReal (s k j) ^ x := by
          refine ENNReal.tsum_le_tsum fun j => ?_
          refine (hC₂ P h hh (s k j) (hs k j) (hs12 k j) (z k j)).trans ?_
          rw [ENNReal.ofReal_rpow_of_nonneg (hs k j).le hxpos.le]
          apply ENNReal.ofReal_le_ofReal
          have := habs (ξ * (Q γ - M) * ℓ + ν) (s k j) (hs k j) (hsr1 k j)
          rwa [sub_sub_cancel] at this
      _ ≤ (4⁻¹ : ℝ≥0∞) ^ k := hsx k
  -- Markov and Borel–Cantelli
  have hmarkov : ∀ k, P {ω | (2⁻¹ : ℝ≥0∞) ^ k ≤ S k ω} ≤ (2⁻¹ : ℝ≥0∞) ^ k := by
    intro k
    have h2 : (2⁻¹ : ℝ≥0∞) ^ k ≠ 0 := (ENNReal.pow_pos (by norm_num) k).ne'
    have h2' : (2⁻¹ : ℝ≥0∞) ^ k ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
    refine (meas_ge_le_lintegral_div (hSm k) h2 h2').trans ?_
    calc (∫⁻ ω, S k ω ∂P) / (2⁻¹ : ℝ≥0∞) ^ k ≤ (4⁻¹ : ℝ≥0∞) ^ k / (2⁻¹ : ℝ≥0∞) ^ k := by
          gcongr; exact hSi k
      _ = (2⁻¹ : ℝ≥0∞) ^ k := by
          have : (4⁻¹ : ℝ≥0∞) ^ k = (2⁻¹ : ℝ≥0∞) ^ k * (2⁻¹ : ℝ≥0∞) ^ k := by
            rw [← mul_pow]
            congr 1
            rw [← ENNReal.mul_inv (by norm_num) (by norm_num)]
            norm_num
          rw [this, ENNReal.mul_div_cancel_right h2 h2']
  have hsumP : ∑' k, P {ω | (2⁻¹ : ℝ≥0∞) ^ k ≤ S k ω} ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hmarkov)
    rw [ENNReal.tsum_geometric]
    simp
  have hvers : ∀ᵐ ω ∂P, ∀ k j, H (2 * s k j) (z k j) ω = circleAvg (h ω) (2 * s k j) (z k j) ∧
      H 1 (z k j) ω = circleAvg (h ω) 1 (z k j) := by
    rw [ae_all_iff]; intro k
    rw [ae_all_iff]; intro j
    filter_upwards [hH.ae_eq (2 * s k j) (by linarith [hs k j]) (z k j),
      hH.ae_eq 1 one_pos (z k j)] with ω h1 h2
    exact ⟨h1, h2⟩
  filter_upwards [ae_eventually_notMem hsumP, hvers] with ω hω hvω hL23 hsup W hW
  have hω' : ∀ᶠ k : ℕ in atTop, S k ω ≤ (2⁻¹ : ℝ≥0∞) ^ k := by
    filter_upwards [hω] with k hk
    exact (not_le.1 hk).le
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := lem22 (α := α) hζ0 hζ1 hL23 W n
  -- the scales are eventually below `δ / 2`
  have hsmall : ∀ᶠ k : ℕ in atTop, ∀ j, s k j < δ / 2 := by
    have hlim : Tendsto (fun k : ℕ => (4⁻¹ : ℝ≥0∞) ^ k) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (δ / 2) ^ x :=
      ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (by linarith)) ENNReal.ofReal_ne_top
    filter_upwards [hlim.eventually (gt_mem_nhds hpos)] with k hk j
    have h1 : ENNReal.ofReal (s k j) ^ x < ENNReal.ofReal (δ / 2) ^ x :=
      lt_of_le_of_lt (ENNReal.le_tsum (f := fun j => ENNReal.ofReal (s k j) ^ x) j)
        (lt_of_le_of_lt (hsx k) hk)
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).1 ((ENNReal.rpow_lt_rpow_iff hxpos).1 h1)
  unfold dimQ
  set B := thickBlock (fun ε z => H ε z ω) α ζ n W with hB
  let t : ℕ → ℕ → Set (ContMetric.Space (D (h ω))) := fun k j =>
    if (Metric.ball (z k j) (s k j) ∩ B).Nonempty then (D (h ω)).pt '' Metric.ball (z k j) (s k j)
    else ∅
  refine dimH_le_of_covers hℓ0 t ?_ ?_
  · intro k y hy
    obtain ⟨y', hy', rfl⟩ := hy
    have hy'Y : y' ∈ Y := ⟨hW hy'.1, by simpa using hy'.2.1⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcover k hy'Y)
    refine Set.mem_iUnion.2 ⟨j, ?_⟩
    have hne' : (Metric.ball (z k j) (s k j) ∩ B).Nonempty := ⟨y', hj, hy'⟩
    simp only [t, hne', ite_true]
    exact Set.mem_image_of_mem _ hj
  · filter_upwards [hω', hsmall] with k hk hsk
    refine le_trans (ENNReal.tsum_le_tsum fun j => ?_) hk
    by_cases hne' : (Metric.ball (z k j) (s k j) ∩ B).Nonempty
    · simp only [t, hne', ite_true]
      obtain ⟨w, hwb, hwB⟩ := hne'
      have hwz : ‖z k j - w‖ ≤ 2 * (2 * s k j) := by
        have := Metric.mem_ball.1 hwb
        rw [dist_eq_norm, norm_sub_rev] at this
        linarith [hs k j]
      have hr : 2 * s k j < δ := by linarith [hsk j]
      obtain ⟨hlo, hhi⟩ := hδ (2 * s k j) (by linarith [hs k j]) hr w hwB (z k j) hwz
      have hzk : ‖z k j‖ ≤ n := by simpa using (hzY k j).2
      have hωA : ω ∈ A k j := by
        obtain ⟨e1, e2⟩ := hvω k j
        refine ⟨?_, ?_, ?_⟩
        · rw [← e1]; exact hlo
        · rw [← e1]; exact hhi
        · rw [← e2]; exact hsup _ hzk
      have : (A k j).indicator (fun ω => Φ k j ω ^ ℓ) ω = Φ k j ω ^ ℓ := Set.indicator_of_mem hωA _
      rw [this]
      exact ENNReal.rpow_le_rpow (ediam_ball_le_internalDiam _ (z k j) (s k j)) hℓ0.le
    · simp only [t, hne', ite_false]
      simp [ENNReal.zero_rpow_of_pos hℓ0]

theorem dimQ_mono' (D : ContMetric) {S T : Set ℂ} (h : S ⊆ T) :
    LQGMetricKPZ.dimQ D S ≤ LQGMetricKPZ.dimQ D T :=
  dimH_mono (Set.image_mono h)

/-- **Upper bound for one parameter set** `(ζ, ℓ, x, ν)`: almost surely
`dim^γ (X ∩ T^α) ≤ ℓ`. -/
theorem ae_dimQ_thick_le (hγ0 : 0 < γ) (hγ2 : γ < 2) (hD : IsStrongLQGMetric γ D)
    (hh : IsNormalizedWPGFF h P) (hH : DFGPS.IsCircleAvgVersion h P H) {X : Set ℂ}
    {α ζ ℓ x ν : ℝ} (hζ0 : 0 < ζ) (hζ2 : ζ ^ 2 < 1 / 2) (hℓ0 : 0 < ℓ)
    (hℓB : ℓ < 4 * dGamma γ / γ ^ 2) (hx : dimH X < ENNReal.ofReal x)
    (hν : ν = 0 ∨ (0 < mLo α ζ ∧ ν ≤ mLo α ζ ^ 2 / 2) ∨ (mHi α ζ < 0 ∧ ν ≤ mHi α ζ ^ 2 / 2))
    (hxe : x < xiGamma γ * (Q γ - mHi α ζ) * ℓ + ν) :
    ∀ᵐ ω ∂P, dimQ (D (h ω)) (X ∩ thickPts (fun ε z => H ε z ω) α) ≤ ENNReal.ofReal ℓ := by
  have hζ1 : ζ < 1 := by nlinarith
  have hall : ∀ᵐ ω ∂P, ∀ (n : ℕ) (K : ℕ), Lem23Event (fun ε z => H ε z ω) ζ →
      (∀ z : ℂ, ‖z‖ ≤ n → |H 1 z ω| ≤ K) → ∀ W : Set ℂ, W ⊆ X →
        dimQ (D (h ω)) (thickBlock (fun ε z => H ε z ω) α ζ n W) ≤ ENNReal.ofReal ℓ := by
    rw [ae_all_iff]; intro n
    rw [ae_all_iff]; intro K
    exact ae_block_dimQ_le hγ0 hγ2 hD hh hH hζ0 hζ1 hℓ0 hℓB hx hν hxe n K
  have h23 := lem23_circleAvg_continuity hh.1 hH (ρ := ζ ^ 2) (by positivity) hζ2
  filter_upwards [hall, h23] with ω hω h23ω
  have hL : Lem23Event (fun ε z => H ε z ω) ζ := fun R hR => h23ω R hR
  have hsub := inter_thickPts_subset_iUnion (fun ε z => H ε z ω) α hζ0 X
  refine (dimQ_mono' _ hsub).trans ?_
  rw [dimQ_iUnion_eq]
  refine iSup_le fun n => ?_
  -- a bound for `|H 1 z ω|` on the closed ball of radius `n`
  have hcont : ContinuousOn (fun z : ℂ => H 1 z ω) (Metric.closedBall 0 n) := by
    have : ContinuousOn (fun p : ℝ × ℂ => H p.1 p.2 ω) (Set.Ioi 0 ×ˢ Set.univ) := hH.cont ω
    refine this.comp (f := fun z : ℂ => ((1 : ℝ), z))
      (Continuous.continuousOn (continuous_const.prodMk continuous_id)) ?_
    intro z _
    exact ⟨show (0 : ℝ) < 1 from one_pos, Set.mem_univ _⟩
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) n).exists_bound_of_continuousOn hcont
  have hK : ∀ z : ℂ, ‖z‖ ≤ n → |H 1 z ω| ≤ (⌈C⌉₊ : ℕ) := by
    intro z hz
    have := hC z (by simpa using hz)
    rw [Real.norm_eq_abs] at this
    exact this.trans (Nat.le_ceil C)
  exact hω n ⌈C⌉₊ hL hK _ Set.inter_subset_left

end LQGMetricKPZ.Internal
