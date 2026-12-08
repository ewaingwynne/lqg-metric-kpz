import LQGMetricKPZ.Internal.Holder.Pathwise
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Dimension consequences of the bi-Hölder bounds (DFGPS Remark 1.9, deterministic and a.s.)

* `dimQ_le_of_holder`: a Hölder bound `D(u,v) ≤ C|u-v|^χ` on every ball gives
  `dim_D X ≤ dim X / χ`.
* `dimH_le_of_inv_holder`: an inverse bound `|u-v| ≤ C D(u,v)^{1/χ'}` gives `dim X / χ' ≤ dim_D X`.
* `holder_dim_bounds_ae`: the sharp a.s. statement for all `X ⊆ ℂ` simultaneously.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ

open LQGMetric MeasureTheory Filter Topology Metric Set
open scoped NNReal ENNReal

/-- every set is the union of its intersections with the integer balls -/
theorem eq_iUnion_ball (X : Set ℂ) : X = ⋃ n : ℕ, X ∩ closedBall (0 : ℂ) n := by
  ext x
  simp only [mem_iUnion, mem_inter_iff, mem_closedBall, dist_zero_right]
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
    exact ⟨n, hx, hn⟩
  · rintro ⟨_, hx, _⟩
    exact hx

/-- **(3a)** an upper Hölder bound on every ball bounds the dimension in the metric `D` -/
theorem dimQ_le_of_holder (D : ContMetric) {χ : ℝ} (hχ0 : 0 < χ)
    (H : ∀ R : ℝ, 0 < R → ∃ C : ℝ, ∀ u ∈ closedBall (0 : ℂ) R, ∀ v ∈ closedBall (0 : ℂ) R,
      D.1 (u, v) ≤ C * ‖u - v‖ ^ χ) (X : Set ℂ) :
    dimH (D.pt '' X) ≤ dimH X / ENNReal.ofReal χ := by
  have hr : (0 : ℝ≥0) < χ.toNNReal := Real.toNNReal_pos.mpr hχ0
  have hcast : ((χ.toNNReal : ℝ≥0) : ℝ) = χ := Real.coe_toNNReal _ hχ0.le
  have hE : ENNReal.ofReal χ = ((χ.toNNReal : ℝ≥0) : ℝ≥0∞) := rfl
  rw [hE]
  have hX : D.pt '' X = ⋃ n : ℕ, D.pt '' (X ∩ closedBall (0 : ℂ) n) := by
    rw [← image_iUnion, ← eq_iUnion_ball]
  rw [hX, dimH_iUnion]
  refine iSup_le fun n => ?_
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  obtain ⟨C, hC⟩ := H ((n : ℝ) + 1) hn
  have hHold : HolderOnWith C.toNNReal χ.toNNReal D.pt (X ∩ closedBall (0 : ℂ) n) := by
    intro u hu v hv
    have hu' : u ∈ closedBall (0 : ℂ) ((n : ℝ) + 1) :=
      closedBall_subset_closedBall (by linarith) hu.2
    have hv' : v ∈ closedBall (0 : ℂ) ((n : ℝ) + 1) :=
      closedBall_subset_closedBall (by linarith) hv.2
    have h1 := hC u hu' v hv'
    rw [edist_dist, hcast, edist_dist, dist_eq_norm]
    have e : dist (D.pt u) (D.pt v) = D.1 (u, v) := rfl
    rw [e, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hχ0.le]
    calc ENNReal.ofReal (D.1 (u, v)) ≤ ENNReal.ofReal (C * ‖u - v‖ ^ χ) :=
          ENNReal.ofReal_le_ofReal h1
      _ = ENNReal.ofReal C * ENNReal.ofReal (‖u - v‖ ^ χ) :=
          ENNReal.ofReal_mul' (Real.rpow_nonneg (norm_nonneg _) _)
      _ = _ := rfl
  calc dimH (D.pt '' (X ∩ closedBall (0 : ℂ) n)) ≤ dimH (X ∩ closedBall (0 : ℂ) n) / _ :=
        hHold.dimH_image_le hr
    _ ≤ dimH X / _ := by gcongr; exact inter_subset_left

/-- the identity `D.Space → ℂ` -/
def spaceToC (D : ContMetric) : D.Space → ℂ := fun x => x

/-- **(3b)** an inverse Hölder bound on every ball bounds the dimension from below -/
theorem dimH_le_of_inv_holder (D : ContMetric) {χ' : ℝ} (hχ' : 0 < χ')
    (H : ∀ R : ℝ, 0 < R → ∃ C : ℝ, ∀ u ∈ closedBall (0 : ℂ) R, ∀ v ∈ closedBall (0 : ℂ) R,
      ‖u - v‖ ≤ C * D.1 (u, v) ^ (1 / χ')) (X : Set ℂ) :
    dimH X / ENNReal.ofReal χ' ≤ dimH (D.pt '' X) := by
  have hr0 : (0 : ℝ) < 1 / χ' := by positivity
  have hr : (0 : ℝ≥0) < (1 / χ').toNNReal := Real.toNNReal_pos.mpr hr0
  have hcast : (((1 / χ').toNNReal : ℝ≥0) : ℝ) = 1 / χ' := Real.coe_toNNReal _ hr0.le
  have hconv : dimH X / ENNReal.ofReal χ' = dimH X * (((1 / χ').toNNReal : ℝ≥0) : ℝ≥0∞) := by
    rw [div_eq_mul_inv]
    congr 1
    rw [← ENNReal.ofReal_inv_of_pos hχ', one_div]
    rfl
  rw [hconv, ← ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hr.ne'))
    (Or.inl ENNReal.coe_ne_top)]
  conv_lhs => rw [eq_iUnion_ball X, dimH_iUnion]
  refine iSup_le fun n => ?_
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  obtain ⟨C, hC⟩ := H ((n : ℝ) + 1) hn
  set s : Set D.Space := D.pt '' (X ∩ closedBall (0 : ℂ) n) with hs
  have hHold : HolderOnWith C.toNNReal (1 / χ').toNNReal (spaceToC D) s := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    have hu' : u ∈ closedBall (0 : ℂ) ((n : ℝ) + 1) :=
      closedBall_subset_closedBall (by linarith) hu.2
    have hv' : v ∈ closedBall (0 : ℂ) ((n : ℝ) + 1) :=
      closedBall_subset_closedBall (by linarith) hv.2
    have h1 := hC u hu' v hv'
    have e : dist (D.pt u) (D.pt v) = D.1 (u, v) := rfl
    have e2 : edist (spaceToC D (D.pt u)) (spaceToC D (D.pt v)) = ENNReal.ofReal ‖u - v‖ := by
      show edist u v = _
      rw [edist_dist, dist_eq_norm]
    rw [e2, hcast, edist_dist, e,
      ENNReal.ofReal_rpow_of_nonneg (contMetric_nonneg D _ _) hr0.le]
    calc ENNReal.ofReal ‖u - v‖ ≤ ENNReal.ofReal (C * D.1 (u, v) ^ (1 / χ')) :=
          ENNReal.ofReal_le_ofReal h1
      _ = ENNReal.ofReal C * ENNReal.ofReal (D.1 (u, v) ^ (1 / χ')) :=
          ENNReal.ofReal_mul' (Real.rpow_nonneg (contMetric_nonneg D _ _) _)
      _ = _ := rfl
  have himg : (spaceToC D) '' s = X ∩ closedBall (0 : ℂ) n := by
    rw [hs, image_image]; simp [spaceToC, ContMetric.pt]
  have := hHold.dimH_image_le hr
  rw [himg] at this
  refine this.trans ?_
  gcongr
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨u, hu.1, rfl⟩

/-- **(4)** almost surely, for every `X ⊆ ℂ`, the sharp two-sided dimension bounds -/
theorem holder_dim_bounds_ae {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) :
    ∀ᵐ ω ∂P, ∀ X : Set ℂ,
      dimH X / ENNReal.ofReal (xiGamma γ * (Q γ + 2)) ≤ dimH ((D (h ω)).pt '' X) ∧
      dimH ((D (h ω)).pt '' X) ≤ dimH X / ENNReal.ofReal (xiGamma γ * (Q γ - 2)) := by
  have hξ := Base.xiGamma_pos hγ0
  have hQ := Base.Q_sub_two_pos hγ0 hγ2
  have hQ2 : 0 < Q γ + 2 := by linarith
  set a : ℝ := xiGamma γ * (Q γ - 2) with ha
  set b : ℝ := xiGamma γ * (Q γ + 2) with hb
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by positivity
  -- countable families of exponents approaching `a` from below and `b` from above
  have hup : ∀ k : ℕ, ∀ᵐ ω ∂P, ∀ R : ℝ, 0 < R → ∃ C : ℝ, ∀ u ∈ closedBall (0 : ℂ) R,
      ∀ v ∈ closedBall (0 : ℂ) R, (D (h ω)).1 (u, v) ≤ C * ‖u - v‖ ^ (a * (1 - 1 / (k + 2))) :=
    fun k => holder_upper_ae hγ0 hγ2 hD P hh (χ := a * (1 - 1 / (k + 2)))
      (by have : (1 : ℝ) / (k + 2) < 1 := by
            rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
          nlinarith)
      (by have : (0 : ℝ) < 1 / (k + 2) := by positivity
          nlinarith)
  have hlow : ∀ k : ℕ, ∀ᵐ ω ∂P, ∀ R : ℝ, 0 < R → ∃ C : ℝ, ∀ u ∈ closedBall (0 : ℂ) R,
      ∀ v ∈ closedBall (0 : ℂ) R, ‖u - v‖ ≤ C * (D (h ω)).1 (u, v) ^ (1 / (b * (1 + 1 / (k + 2)))) :=
    fun k => holder_lower_ae hγ0 hγ2 hD P hh (χ' := b * (1 + 1 / (k + 2)))
      (by have : (0 : ℝ) < 1 / (k + 2) := by positivity
          nlinarith)
  filter_upwards [ae_all_iff.mpr hup, ae_all_iff.mpr hlow] with ω h1 h2 X
  have e1 : ∀ k : ℕ, dimH ((D (h ω)).pt '' X) ≤ dimH X / ENNReal.ofReal (a * (1 - 1 / (k + 2))) :=
    fun k => dimQ_le_of_holder (D (h ω)) (by
        have : (1 : ℝ) / (k + 2) < 1 := by
          rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
        nlinarith) (h1 k) X
  have e2 : ∀ k : ℕ, dimH X / ENNReal.ofReal (b * (1 + 1 / (k + 2))) ≤ dimH ((D (h ω)).pt '' X) :=
    fun k => dimH_le_of_inv_holder (D (h ω)) (by
        have : (0 : ℝ) < 1 / (k + 2) := by positivity
        nlinarith) (by
        intro R hR
        obtain ⟨C, hC⟩ := h2 k R hR
        exact ⟨C, hC⟩) X
  have hk : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have tA : Tendsto (fun k : ℕ => ENNReal.ofReal (a * (1 - 1 / ((k : ℝ) + 2)))) atTop
      (𝓝 (ENNReal.ofReal a)) := by
    have := ENNReal.tendsto_ofReal (((tendsto_const_nhds (x := (1 : ℝ))).sub hk).const_mul a)
    simpa using this
  have tB : Tendsto (fun k : ℕ => ENNReal.ofReal (b * (1 + 1 / ((k : ℝ) + 2)))) atTop
      (𝓝 (ENNReal.ofReal b)) := by
    have := ENNReal.tendsto_ofReal (((tendsto_const_nhds (x := (1 : ℝ))).add hk).const_mul b)
    simpa using this
  have lim : ∀ {x : ℝ} (hx : 0 < x) {f : ℕ → ℝ≥0∞}, Tendsto f atTop (𝓝 (ENNReal.ofReal x)) →
      Tendsto (fun k => dimH X / f k) atTop (𝓝 (dimH X / ENNReal.ofReal x)) := by
    intro x hx f hf
    simp only [div_eq_mul_inv]
    refine ENNReal.Tendsto.const_mul hf.inv ?_
    exact Or.inl (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)
  exact ⟨le_of_tendsto' (lim hb0 tB) e2, ge_of_tendsto' (lim ha0 tA) e1⟩

end LQGMetricKPZ
