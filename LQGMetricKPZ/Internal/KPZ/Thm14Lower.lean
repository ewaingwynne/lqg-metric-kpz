import LQGMetricKPZ.Internal.KPZ.LowerReal
import LQGMetricKPZ.Internal.KPZ.LowerCover
import LQGMetricKPZ.Internal.Reduction.Normalize

/-!
# Theorem 1.4, lower-bound half (Gwynne–Pfeffer §3, tex:L995–1010)

For a normalized whole-plane GFF and a deterministic set `X`: a.s.
`dim^γ X ≤ d_γ` and `ξQ s - ξ² s²/2 ≤ dim_H X` for `s = dim^γ X`.

The proof follows S2 §2.3, with the repair P2 (all `ℓ ∈ (0, 4d_γ/γ²)`): for rational `ℓ` and `x`
with `dim_H X < x < F(ℓ)`, cover `X` by Euclidean balls with `∑ r_j^x` small and use Lemma 3.1,
Markov and Borel–Cantelli.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal

open LQGMetric LQGMetric.Blueprint MeasureTheory Filter Topology
open scoped ENNReal

/-- **Core step** (bounded `Y`, one pair `(ℓ, x)`). -/
theorem ae_dimQ_le_of_bounded {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) {Y : Set ℂ} {R : ℝ}
    (hY : Y ⊆ Metric.closedBall 0 R) {ℓ x : ℝ} (hℓ0 : 0 < ℓ) (hℓB : ℓ < 4 * dGamma γ / γ ^ 2)
    (hx : dimH Y < ENNReal.ofReal x) (hxF : x < kpzF γ ℓ) :
    ∀ᵐ ω ∂P, dimQ (D (h ω)) Y ≤ ENNReal.ofReal ℓ := by
  rcases Y.eq_empty_or_nonempty with rfl | hne
  · exact Eventually.of_forall fun ω => by simp [dimQ]
  have hxpos : 0 < x := ENNReal.ofReal_pos.1 (lt_of_le_of_lt bot_le hx)
  obtain ⟨r₀, hr₀, H⟩ := lem_3_1_internal hγ0 hγ2 hD hℓ0 hℓB
    (isCompact_closedBall (0 : ℂ) R) (sub_pos.2 hxF)
  -- covers at every scale `n`
  have hcov : ∀ n : ℕ, ∃ (z : ℕ → ℂ) (s : ℕ → ℝ), (∀ j, z j ∈ Y) ∧ (∀ j, 0 < s j) ∧
      Y ⊆ ⋃ j, Metric.ball (z j) (s j) ∧
      ∑' j, ENNReal.ofReal (s j) ^ x < min ((4⁻¹ : ℝ≥0∞) ^ n) (ENNReal.ofReal r₀ ^ x) := by
    intro n
    refine exists_ball_cover_centres hne hx (lt_min ?_ ?_)
    · exact ENNReal.pow_pos (by norm_num) n
    · exact ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hr₀) ENNReal.ofReal_ne_top
  choose z s hzY hs hcover hsum using hcov
  have hsr : ∀ n j, s n j < r₀ := by
    intro n j
    have h1 : ENNReal.ofReal (s n j) ^ x < ENNReal.ofReal r₀ ^ x :=
      lt_of_le_of_lt (ENNReal.le_tsum (f := fun j => ENNReal.ofReal (s n j) ^ x) j) (lt_of_lt_of_le (hsum n) (min_le_right _ _))
    have h2 := (ENNReal.rpow_lt_rpow_iff hxpos).1 h1
    exact (ENNReal.ofReal_lt_ofReal_iff hr₀).1 h2
  set Φ : ℕ → ℕ → Ω → ℝ≥0∞ := fun n j ω => internalDiam (D (h ω)) (Metric.ball (z n j) (s n j))
    (Metric.ball (z n j) (2 * s n j)) with hΦ
  have hΦm : ∀ n j, AEMeasurable (Φ n j) P := fun n j =>
    (H P h hh (s n j) (hs n j) (hsr n j) (z n j) (hY (hzY n j))).1
  have hΦi : ∀ n j, ∫⁻ ω, Φ n j ω ^ ℓ ∂P ≤ ENNReal.ofReal (s n j) ^ x := by
    intro n j
    have := (H P h hh (s n j) (hs n j) (hsr n j) (z n j) (hY (hzY n j))).2
    have e : xiGamma γ * Q γ * ℓ - xiGamma γ ^ 2 * ℓ ^ 2 / 2 - (kpzF γ ℓ - x) = x := by
      unfold kpzF; ring
    refine this.trans (le_of_eq ?_)
    rw [e, ENNReal.ofReal_rpow_of_nonneg (hs n j).le hxpos.le]
  set S : ℕ → Ω → ℝ≥0∞ := fun n ω => ∑' j, Φ n j ω ^ ℓ with hS
  have hSm : ∀ n, AEMeasurable (S n) P := fun n =>
    AEMeasurable.tsum fun j => (hΦm n j).pow_const ℓ
  have hSi : ∀ n, ∫⁻ ω, S n ω ∂P ≤ (4⁻¹ : ℝ≥0∞) ^ n := by
    intro n
    calc ∫⁻ ω, S n ω ∂P = ∑' j, ∫⁻ ω, Φ n j ω ^ ℓ ∂P :=
          lintegral_tsum fun j => (hΦm n j).pow_const ℓ
      _ ≤ ∑' j, ENNReal.ofReal (s n j) ^ x := ENNReal.tsum_le_tsum (hΦi n)
      _ ≤ (4⁻¹ : ℝ≥0∞) ^ n := (hsum n).le.trans (min_le_left _ _)
  -- Markov and Borel–Cantelli
  have hmarkov : ∀ n, P {ω | (2⁻¹ : ℝ≥0∞) ^ n ≤ S n ω} ≤ (2⁻¹ : ℝ≥0∞) ^ n := by
    intro n
    have h2 : (2⁻¹ : ℝ≥0∞) ^ n ≠ 0 := (ENNReal.pow_pos (by norm_num) n).ne'
    have h2' : (2⁻¹ : ℝ≥0∞) ^ n ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
    refine (meas_ge_le_lintegral_div (hSm n) h2 h2').trans ?_
    calc (∫⁻ ω, S n ω ∂P) / (2⁻¹ : ℝ≥0∞) ^ n ≤ (4⁻¹ : ℝ≥0∞) ^ n / (2⁻¹ : ℝ≥0∞) ^ n := by
          gcongr; exact hSi n
      _ = (2⁻¹ : ℝ≥0∞) ^ n := by
          have : (4⁻¹ : ℝ≥0∞) ^ n = (2⁻¹ : ℝ≥0∞) ^ n * (2⁻¹ : ℝ≥0∞) ^ n := by
            rw [← mul_pow]
            congr 1
            rw [← ENNReal.mul_inv (by norm_num) (by norm_num)]
            norm_num
          rw [this, ENNReal.mul_div_cancel_right h2 h2']
  have hsumP : ∑' n, P {ω | (2⁻¹ : ℝ≥0∞) ^ n ≤ S n ω} ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hmarkov)
    rw [ENNReal.tsum_geometric]
    simp
  filter_upwards [ae_eventually_notMem hsumP] with ω hω
  have hω' : ∀ᶠ n : ℕ in atTop, S n ω ≤ (2⁻¹ : ℝ≥0∞) ^ n := by
    filter_upwards [hω] with n hn
    exact (not_le.1 hn).le
  unfold dimQ
  refine dimH_le_of_covers hℓ0 (fun n j => (D (h ω)).pt '' Metric.ball (z n j) (s n j)) ?_ ?_
  · intro n y hy
    obtain ⟨y', hy', rfl⟩ := hy
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcover n hy')
    exact Set.mem_iUnion.2 ⟨j, Set.mem_image_of_mem _ hj⟩
  · filter_upwards [hω'] with n hn
    refine le_trans (ENNReal.tsum_le_tsum fun j => ?_) hn
    exact ENNReal.rpow_le_rpow (ediam_ball_le_internalDiam _ (z n j) (s n j)) hℓ0.le


/-- **Core step** (arbitrary `Y`, one pair `(ℓ, x)`): countable stability over the balls
`B̄(0,k)`. -/
theorem ae_dimQ_le {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) {Y : Set ℂ} {ℓ x : ℝ}
    (hℓ0 : 0 < ℓ) (hℓB : ℓ < 4 * dGamma γ / γ ^ 2) (hx : dimH Y < ENNReal.ofReal x)
    (hxF : x < kpzF γ ℓ) :
    ∀ᵐ ω ∂P, dimQ (D (h ω)) Y ≤ ENNReal.ofReal ℓ := by
  have hk : ∀ k : ℕ, ∀ᵐ ω ∂P, dimQ (D (h ω)) (Y ∩ Metric.closedBall 0 k) ≤ ENNReal.ofReal ℓ :=
    fun k => ae_dimQ_le_of_bounded hγ0 hγ2 hD hh (Set.inter_subset_right) hℓ0 hℓB
      (lt_of_le_of_lt (dimH_mono Set.inter_subset_left) hx) hxF
  filter_upwards [ae_all_iff.2 hk] with ω hω
  unfold dimQ
  have hU : (D (h ω)).pt '' Y = ⋃ k : ℕ, (D (h ω)).pt '' (Y ∩ Metric.closedBall 0 k) := by
    rw [← Set.image_iUnion, ← Set.inter_iUnion]
    congr 1
    ext y
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Metric.mem_closedBall, dist_zero_right,
      iff_self_and]
    intro _
    exact ⟨⌈‖y‖⌉₊, Nat.le_ceil _⟩
  rw [hU, dimH_iUnion]
  exact iSup_le fun k => hω k

/-- **The rational family of a.s. statements** for a normalized field and a deterministic set. -/
theorem ae_forall_rat_dimQ_le {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) (X : Set ℂ) :
    ∀ᵐ ω ∂P, ∀ ℓ x : ℚ, 0 < (ℓ : ℝ) → (ℓ : ℝ) < 4 * dGamma γ / γ ^ 2 →
      dimH X < ENNReal.ofReal x → (x : ℝ) < kpzF γ ℓ → dimQ (D (h ω)) X ≤ ENNReal.ofReal ℓ := by
  rw [ae_all_iff]; intro ℓ
  rw [ae_all_iff]; intro x
  by_cases h1 : 0 < (ℓ : ℝ) ∧ (ℓ : ℝ) < 4 * dGamma γ / γ ^ 2 ∧ dimH X < ENNReal.ofReal x ∧
      (x : ℝ) < kpzF γ ℓ
  · filter_upwards [ae_dimQ_le hγ0 hγ2 hD hh h1.1 h1.2.1 h1.2.2.1 h1.2.2.2] with ω hω
    intro _ _ _ _; exact hω
  · exact Eventually.of_forall fun ω h2 h3 h4 h5 => absurd ⟨h2, h3, h4, h5⟩ h1

/-- **Theorem 1.4, lower-bound half, normalized field.** -/
theorem thm_1_4_lower_normalized {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) (X : Set ℂ) :
    ∀ᵐ ω ∂P, dimQ (D (h ω)) X ≤ ENNReal.ofReal (dGamma γ) ∧
      kpzF γ (dimQ (D (h ω)) X).toReal ≤ (dimH X).toReal := by
  filter_upwards [ae_forall_rat_dimQ_le hγ0 hγ2 hD hh X] with ω hω
  exact derive_of_rational hγ0 hγ2 hω

/-- **Theorem 1.4, lower-bound half** (tex:L995–1010, with the extended range `ℓ ∈ (0, 4d_γ/γ²)`,
S2 repair P2), for a deterministic set `X` and a whole-plane GFF plus a continuous function:
almost surely `dim^γ X ≤ d_γ` and `ξQ s - ξ² s²/2 ≤ dim_H X` where `s = dim^γ X`. -/
theorem thm_1_4_lower {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsGFFPlusCont h P) (X : Set ℂ) :
    ∀ᵐ ω ∂P, dimQ (D (h ω)) X ≤ ENNReal.ofReal (dGamma γ) ∧
      xiGamma γ * Q γ * (dimQ (D (h ω)) X).toReal -
        xiGamma γ ^ 2 / 2 * (dimQ (D (h ω)) X).toReal ^ 2 ≤ (dimH X).toReal := by
  obtain ⟨g, hg, hgq⟩ := exists_normalized_ae_dimQ_eq hD hh
  filter_upwards [thm_1_4_lower_normalized hγ0 hγ2 hD hg X, hgq] with ω hω hq
  rw [hq X]
  refine ⟨hω.1, ?_⟩
  have h2 := hω.2
  unfold kpzF at h2
  linarith

end LQGMetricKPZ.Internal
