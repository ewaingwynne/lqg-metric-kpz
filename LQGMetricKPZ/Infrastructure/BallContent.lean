import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import LQGMetric.Statement.Metric

/-!
# The paper's ball-content Hausdorff dimension equals Mathlib's `dimH`

Gwynne–Pfeffer define the `Δ`-Hausdorff content of a metric space by covers with balls,
`C^Δ(X, D) := inf {∑ r_j^Δ : X is covered by D-balls of radii r_j}`, and the Hausdorff dimension as
`inf {Δ > 0 : C^Δ = 0}`.  We prove this agrees with Mathlib's `dimH`.

* `ballContent`, `ballDim`: the paper's notions (countable covers by open balls, radii `> 0`).
  A finite cover is a countable cover padded with tiny balls, so the infimum is unchanged.
* `ballContent_eq_zero_iff`: for `Δ > 0`, `ballContent Δ A = 0 ↔ μH[Δ] A = 0`.
* `ballDim_eq_dimH`: `ballDim A = dimH A`.
* `dimH_image_eq_ballDim`, `dimH_eq_ballDim_complex`: the corollaries used by the anchors.

Caveat: the definitions index covers by `c : ℕ → X`; on an empty type there are none, so
`ballContent = ⊤`.  Hence the results assume `[Nonempty X]` (the empty space is degenerate).
-/

namespace LQGMetricKPZ

open MeasureTheory Metric Set
open scoped ENNReal NNReal

/-- the paper's Δ-Hausdorff content by covers with (open) balls; countable covers, radii in (0,∞) -/
noncomputable def ballContent {X : Type*} [PseudoMetricSpace X] (Δ : ℝ) (A : Set X) : ℝ≥0∞ :=
  ⨅ (c : ℕ → X) (r : ℕ → ℝ) (_ : ∀ j, 0 < r j) (_ : A ⊆ ⋃ j, Metric.ball (c j) (r j)),
    ∑' j, ENNReal.ofReal (r j) ^ Δ

/-- the paper's Hausdorff dimension `inf {Δ > 0 : C^Δ(A) = 0}` -/
noncomputable def ballDim {X : Type*} [PseudoMetricSpace X] (A : Set X) : ℝ≥0∞ :=
  ⨅ (Δ : ℝ) (_ : 0 < Δ) (_ : ballContent Δ A = 0), ENNReal.ofReal Δ

section Content

variable {X : Type*} [MetricSpace X]

lemma ediam_ball_le_two_mul (x : X) (r : ℝ) :
    Metric.ediam (Metric.ball x r) ≤ 2 * ENNReal.ofReal r := by
  refine Metric.ediam_le fun a ha b hb => ?_
  have h1 : edist a x < ENNReal.ofReal r := by
    rw [edist_lt_ofReal]; exact ha
  have h2 : edist b x < ENNReal.ofReal r := by
    rw [edist_lt_ofReal]; exact hb
  calc edist a b ≤ edist a x + edist x b := edist_triangle _ _ _
    _ ≤ ENNReal.ofReal r + ENNReal.ofReal r := by
        rw [edist_comm x b]; exact add_le_add h1.le h2.le
    _ = 2 * ENNReal.ofReal r := (two_mul _).symm

variable [MeasurableSpace X] [BorelSpace X] in
/-- Zero ball content implies zero Hausdorff measure. -/
theorem hausdorffMeasure_eq_zero_of_ballContent_eq_zero {Δ : ℝ} (hΔ : 0 < Δ) {A : Set X}
    (h : ballContent Δ A = 0) : μH[Δ] A = 0 := by
  unfold Measure.hausdorffMeasure
  rw [Measure.mkMetric_apply]
  refine le_antisymm (iSup₂_le fun r hr => ?_) bot_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hK0 : (2 : ℝ≥0∞) ^ Δ ≠ 0 := (ENNReal.rpow_pos_of_nonneg (by norm_num) hΔ.le).ne'
  have hKT : (2 : ℝ≥0∞) ^ Δ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hΔ.le (by norm_num)
  have hr2 : 0 < r / 2 := ENNReal.div_pos hr.ne' (by norm_num)
  have hρ : 0 < min ((ε : ℝ≥0∞) / 2 ^ Δ) ((r / 2) ^ Δ) :=
    lt_min (ENNReal.div_pos (by exact_mod_cast hε.ne') hKT)
      (ENNReal.rpow_pos_of_nonneg hr2 hΔ.le)
  have h0 : ballContent Δ A < min ((ε : ℝ≥0∞) / 2 ^ Δ) ((r / 2) ^ Δ) := h ▸ hρ
  unfold ballContent at h0
  simp only [iInf_lt_iff] at h0
  obtain ⟨c, rr, hpos, hcov, hsum⟩ := h0
  have hlt : ∀ j, ENNReal.ofReal (rr j) < r / 2 := fun j => by
    have := lt_of_le_of_lt (ENNReal.le_tsum (f := fun j => ENNReal.ofReal (rr j) ^ Δ) j)
      (hsum.trans_le (min_le_right _ _))
    exact (ENNReal.rpow_lt_rpow_iff hΔ).1 this
  have hdiam : ∀ j, Metric.ediam (Metric.ball (c j) (rr j)) ≤ r := fun j => by
    refine (ediam_ball_le_two_mul _ _).trans ?_
    calc 2 * ENNReal.ofReal (rr j) ≤ 2 * (r / 2) := by gcongr; exact (hlt j).le
      _ = r := ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  refine iInf_le_of_le (fun j => Metric.ball (c j) (rr j)) (iInf_le_of_le hcov
    (iInf_le_of_le hdiam ?_))
  rw [zero_add]
  have hne : ∀ j, (Metric.ball (c j) (rr j)).Nonempty := fun j => ⟨c j, Metric.mem_ball_self (hpos j)⟩
  calc ∑' j, ⨆ _ : (Metric.ball (c j) (rr j)).Nonempty,
        Metric.ediam (Metric.ball (c j) (rr j)) ^ Δ
      ≤ ∑' j, (2 : ℝ≥0∞) ^ Δ * ENNReal.ofReal (rr j) ^ Δ := by
        refine ENNReal.tsum_le_tsum fun j => ?_
        simp only [iSup_pos (hne j)]
        calc _ ≤ (2 * ENNReal.ofReal (rr j)) ^ Δ :=
              ENNReal.rpow_le_rpow (ediam_ball_le_two_mul _ _) hΔ.le
          _ = _ := ENNReal.mul_rpow_of_nonneg _ _ hΔ.le
    _ = (2 : ℝ≥0∞) ^ Δ * ∑' j, ENNReal.ofReal (rr j) ^ Δ := ENNReal.tsum_mul_left
    _ ≤ (2 : ℝ≥0∞) ^ Δ * ((ε : ℝ≥0∞) / 2 ^ Δ) :=
        by gcongr; exact (hsum.trans_le (min_le_left _ _)).le
    _ = ε := ENNReal.mul_div_cancel hK0 hKT

/-- Choice of a ball around a set of finite diameter with controlled `Δ`-th power of the radius. -/
lemma exists_ball_cover_piece [Nonempty X] {Δ : ℝ} (hΔ : 0 < Δ) (t : Set X) {r : ℝ≥0∞}
    (hr : r ≠ ⊤) (ht : Metric.ediam t ≤ r) (η : ℝ≥0) (hη : 0 < η) :
    ∃ (c : X) (ρ : ℝ), 0 < ρ ∧ t ⊆ Metric.ball c ρ ∧
      ENNReal.ofReal ρ ^ Δ ≤ (2 : ℝ≥0∞) ^ Δ * (⨆ _ : t.Nonempty, Metric.ediam t ^ Δ) + η := by
  obtain ⟨x0⟩ := ‹Nonempty X›
  have hηΔ : 0 < (η : ℝ) ^ (1 / Δ) := Real.rpow_pos_of_pos (by exact_mod_cast hη) _
  have hηpow : ENNReal.ofReal ((η : ℝ) ^ (1 / Δ)) ^ Δ = η := by
    rw [ENNReal.ofReal_rpow_of_nonneg hηΔ.le hΔ.le, ← Real.rpow_mul (by positivity),
      one_div, inv_mul_cancel₀ hΔ.ne', Real.rpow_one]
    simp
  by_cases hne : t.Nonempty
  · obtain ⟨x, hx⟩ := hne
    have hdT : Metric.ediam t ≠ ⊤ := ne_top_of_le_ne_top hr ht
    set d := (Metric.ediam t).toReal with hd
    have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
    have hofd : ENNReal.ofReal d = Metric.ediam t := ENNReal.ofReal_toReal hdT
    refine ⟨x, max (2 * d) ((η : ℝ) ^ (1 / Δ)), lt_max_of_lt_right hηΔ, ?_, ?_⟩
    · intro y hy
      rw [Metric.mem_ball, dist_comm]
      have h1 : edist x y ≤ Metric.ediam t := Metric.edist_le_ediam_of_mem hx hy
      have h2 : dist x y ≤ d := by
        rw [dist_edist]; exact ENNReal.toReal_mono hdT h1
      refine lt_of_le_of_lt h2 ?_
      rcases hd0.eq_or_lt with h | h
      · exact lt_max_of_lt_right (h ▸ hηΔ)
      · exact lt_max_of_lt_left (by linarith)
    · have hn : t.Nonempty := ⟨x, hx⟩
      simp only [iSup_pos hn]
      rw [ENNReal.ofReal_max]
      rcases max_cases (ENNReal.ofReal (2 * d)) (ENNReal.ofReal ((η : ℝ) ^ (1 / Δ))) with
        ⟨h, _⟩ | ⟨h, _⟩
      · rw [h, ENNReal.ofReal_mul (by norm_num), hofd, ENNReal.mul_rpow_of_nonneg _ _ hΔ.le]
        simp
      · rw [h, hηpow]; exact le_add_self
  · refine ⟨x0, (η : ℝ) ^ (1 / Δ), hηΔ, ?_, ?_⟩
    · rw [Set.not_nonempty_iff_eq_empty.1 hne]; exact Set.empty_subset _
    · rw [hηpow]; exact le_add_self

variable [MeasurableSpace X] [BorelSpace X] in
/-- Zero Hausdorff measure implies zero ball content. -/
theorem ballContent_eq_zero_of_hausdorffMeasure_eq_zero [Nonempty X] {Δ : ℝ} (hΔ : 0 < Δ)
    {A : Set X} (h : μH[Δ] A = 0) : ballContent Δ A = 0 := by
  refine le_antisymm ?_ bot_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hK0 : (2 : ℝ≥0∞) ^ Δ ≠ 0 := (ENNReal.rpow_pos_of_nonneg (by norm_num) hΔ.le).ne'
  have hKT : (2 : ℝ≥0∞) ^ Δ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hΔ.le (by norm_num)
  have hε2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.div_pos (by exact_mod_cast hε.ne') (by norm_num)
  have hε1 : (0 : ℝ≥0∞) < (ε / 2) / 2 ^ Δ := ENNReal.div_pos hε2.ne' hKT
  -- cover by small-diameter sets
  have hc : ⨅ (t : ℕ → Set X) (_ : A ⊆ iUnion t) (_ : ∀ n, Metric.ediam (t n) ≤ 1),
      ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ Δ = 0 := by
    unfold Measure.hausdorffMeasure at h
    rw [Measure.mkMetric_apply] at h
    exact le_antisymm (h ▸ le_iSup₂ (f := fun (r : ℝ≥0∞) (_ : 0 < r) =>
      ⨅ (t : ℕ → Set X) (_ : A ⊆ iUnion t) (_ : ∀ n, Metric.ediam (t n) ≤ r),
        ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ Δ) 1 one_pos) bot_le
  have hc' : ⨅ (t : ℕ → Set X) (_ : A ⊆ iUnion t) (_ : ∀ n, Metric.ediam (t n) ≤ 1),
      ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ Δ < (ε / 2) / 2 ^ Δ := hc ▸ hε1
  simp only [iInf_lt_iff] at hc'
  obtain ⟨t, htA, htd, htsum⟩ := hc'
  obtain ⟨η, hηpos, hηsum⟩ := ENNReal.exists_pos_sum_of_countable hε2.ne' ℕ
  have hpiece := fun n => exists_ball_cover_piece (X := X) hΔ (t n) ENNReal.one_ne_top (htd n)
    (η n) (hηpos n)
  choose c ρ hρ hsub hbound using hpiece
  rw [zero_add]
  refine iInf_le_of_le c (iInf_le_of_le ρ (iInf_le_of_le hρ (iInf_le_of_le ?_ ?_)))
  · exact htA.trans (iUnion_mono hsub)
  · calc ∑' j, ENNReal.ofReal (ρ j) ^ Δ
        ≤ ∑' j, ((2 : ℝ≥0∞) ^ Δ * (⨆ _ : (t j).Nonempty, Metric.ediam (t j) ^ Δ) + η j) :=
          ENNReal.tsum_le_tsum hbound
      _ = (2 : ℝ≥0∞) ^ Δ * ∑' j, (⨆ _ : (t j).Nonempty, Metric.ediam (t j) ^ Δ)
            + ∑' j, (η j : ℝ≥0∞) := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
      _ ≤ (2 : ℝ≥0∞) ^ Δ * ((ε / 2) / 2 ^ Δ) + ε / 2 :=
          add_le_add (by gcongr) hηsum.le
      _ = ε := by
          rw [ENNReal.mul_div_cancel hK0 hKT, ENNReal.add_halves]

variable [MeasurableSpace X] [BorelSpace X] in
/-- For `Δ > 0`, the ball content vanishes iff the Hausdorff measure `μH[Δ]` does. -/
theorem ballContent_eq_zero_iff [Nonempty X] {Δ : ℝ} (hΔ : 0 < Δ) (A : Set X) :
    ballContent Δ A = 0 ↔ μH[Δ] A = 0 :=
  ⟨hausdorffMeasure_eq_zero_of_ballContent_eq_zero hΔ,
    ballContent_eq_zero_of_hausdorffMeasure_eq_zero hΔ⟩

variable [MeasurableSpace X] [BorelSpace X] in
theorem ballDim_eq_dimH_borel [Nonempty X] (A : Set X) : ballDim A = dimH A := by
  have key : ballDim A = ⨅ (Δ : ℝ) (_ : 0 < Δ) (_ : μH[Δ] A = 0), ENNReal.ofReal Δ := by
    unfold ballDim
    refine iInf_congr fun Δ => iInf_congr fun hΔ => ?_
    simp only [ballContent_eq_zero_iff hΔ]
  rw [key]
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
    obtain ⟨b, hb1, hb2⟩ := exists_between hc
    have hbT : b ≠ ⊤ := ne_top_of_lt hb2
    have hbpos : 0 < b.toReal := ENNReal.toReal_pos (pos_of_gt hb1).ne' hbT
    have hz : μH[(b.toNNReal : ℝ)] A = 0 := by
      refine hausdorffMeasure_of_dimH_lt (d := b.toNNReal) ?_
      rw [ENNReal.coe_toNNReal hbT]; exact hb1
    refine iInf₂_le_of_le (b.toNNReal : ℝ) (NNReal.coe_pos.2 (ENNReal.toNNReal_pos (pos_of_gt hb1).ne' hbT)) (iInf_le_of_le hz ?_)
    rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_toNNReal hbT]; exact hb2.le
  · refine le_iInf₂ fun Δ hΔ => le_iInf fun h0 => ?_
    by_contra hlt
    rw [not_le] at hlt
    have : (Δ.toNNReal : ℝ≥0∞) < dimH A := by
      rw [← ENNReal.ofReal.eq_1]; exact hlt
    have htop := hausdorffMeasure_of_lt_dimH this
    rw [Real.coe_toNNReal _ hΔ.le] at htop
    rw [htop] at h0
    exact ENNReal.top_ne_zero h0

end Content

/-- The paper's ball-content Hausdorff dimension equals Mathlib's `dimH` (on any nonempty
metric space; `dimH` itself uses the Borel `σ`-algebra, so no measurable structure is needed). -/
theorem ballDim_eq_dimH {X : Type*} [MetricSpace X] [Nonempty X] (A : Set X) :
    ballDim A = dimH A := by
  letI : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  exact ballDim_eq_dimH_borel A

/-- `dimH X = ballDim X` for subsets of `ℂ`. -/
theorem dimH_eq_ballDim_complex (X : Set ℂ) : dimH X = ballDim X :=
  (ballDim_eq_dimH X).symm

/-- For the anchors: `dimQ D X := dimH (D.pt '' X)` equals the ball-content dimension in
the metric space `(ℂ, D)`. -/
theorem dimH_image_eq_ballDim (D : LQGMetric.ContMetric) (X : Set ℂ) :
    dimH (D.pt '' X) = ballDim (D.pt '' X) := by
  have : Nonempty D.Space := ⟨D.pt 0⟩
  exact (ballDim_eq_dimH _).symm

end LQGMetricKPZ
