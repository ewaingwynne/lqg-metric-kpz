import LQGMetric.Metric.WeylLength
import LQGMetric.Metric.InternalC
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Weyl scaling by a continuous function preserves Hausdorff dimension in the metric

If `D` is a length metric on `ℂ`, `f` is continuous and `D'` is a continuous metric equal to the
Weyl scaling `e^{ξ f}·D`, then for every `X ⊆ ℂ` the sets `D.pt '' X` and `D'.pt '' X` have the
same Hausdorff dimension (in `(ℂ, D)` and `(ℂ, D')` respectively).  The proof shows that the
identity is locally bi-Lipschitz between `D` and `D'` (on small `D`-balls the internal metric in a
Euclidean ball agrees with the metric, and on the ball the Weyl factor is bounded above and below),
and then uses countable stability of `dimH`.

* `LQGMetricKPZ.Internal.internal_eq_ofReal_of_near`: locality of the internal metric.
* `LQGMetricKPZ.Internal.exists_nhds_bilip_of_weyl`: the local bi-Lipschitz statement.
* `LQGMetricKPZ.Internal.dimH_image_weyl_eq`: the dimension statement.
* `LQGMetricKPZ.Internal.dimH_image_smul_eq`: the constant-scaling case.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal

open LQGMetric Metric Set Filter Topology MetricGeometry
open scoped ENNReal NNReal

/-- **Locality of the internal metric.** For a length metric `E` and `z` in an open set `U`, there
is `δ > 0` such that for `x, y` both `E`-within `δ` of `z`, the internal metric `E(x, y; U)` equals
`E(x, y)`. -/
theorem internal_eq_ofReal_of_near {E : ContMetric} (hE : E.IsLength) {U : Set ℂ}
    (hU : IsOpen U) {z : ℂ} (hz : z ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℂ, E.1 (z, x) < δ → E.1 (z, y) < δ →
      E.internal U x y = ENNReal.ofReal (E.1 (x, y)) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU z hz
  obtain ⟨δ₀, hδ₀, hsm⟩ := E.2.euclidean_of_small z ε hε
  refine ⟨δ₀ / 3, by positivity, fun x y hx hy => ?_⟩
  have hsub : Metric.eball (E.pt x) (ENNReal.ofReal (2 * (δ₀ / 3))) ⊆ E.pt '' U := by
    intro p hp
    rw [Metric.mem_eball, edist_comm, edist_dist] at hp
    have hp' : E.1 (x, E.unpt p) < 2 * (δ₀ / 3) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hp
    have hzp : E.1 (z, E.unpt p) < δ₀ := by
      have h1 := E.2.triangle z x (E.unpt p)
      linarith
    have : ‖z - E.unpt p‖ < ε := hsm _ hzp
    refine ⟨E.unpt p, hball ?_, rfl⟩
    rw [Metric.mem_ball, Complex.dist_eq, norm_sub_rev]
    exact this
  have hxy : edist (E.pt x) (E.pt y) < ENNReal.ofReal (2 * (δ₀ / 3)) := by
    rw [edist_dist]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
    have h1 := E.2.triangle x z y
    have h2 : E.1 (x, z) = E.1 (z, x) := E.2.symm x z
    show E.1 (x, y) < _
    linarith
  have := internalEDist_eq_edist_of_ball_subset hE hsub hxy
  rw [edist_dist] at this
  exact this

/-- **Local bi-Lipschitz equivalence.** If `D'` is the Weyl scaling of the length metric `D` by a
continuous `f`, every point has a Euclidean neighbourhood on which `D` and `D'` are bi-Lipschitz
equivalent. -/
theorem exists_nhds_bilip_of_weyl {D D' : ContMetric} (hD : D.IsLength) {ξ : ℝ} {f : C(ℂ, ℝ)}
    (hD' : ∀ z w : ℂ, ENNReal.ofReal (D'.1 (z, w)) = weylScale ξ f D z w) (z : ℂ) :
    ∃ S ∈ 𝓝 z, ∃ K : ℝ, 0 < K ∧ ∀ x ∈ S, ∀ y ∈ S,
      D'.1 (x, y) ≤ K * D.1 (x, y) ∧ D.1 (x, y) ≤ K * D'.1 (x, y) := by
  have hD'l : D'.IsLength := isLength_of_eq_weylScale D' hD'
  set U : Set ℂ := Metric.ball z 1 with hUdef
  have hU : IsOpen U := Metric.isOpen_ball
  have hzU : z ∈ U := Metric.mem_ball_self one_pos
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x ∈ Metric.closedBall z 1, ‖ξ * f x‖ ≤ M :=
    (isCompact_closedBall z 1).exists_bound_of_continuousOn
      ((continuous_const.mul f.continuous).continuousOn)
  obtain ⟨δ, hδ, hloc⟩ := internal_eq_ofReal_of_near hD hU hzU
  obtain ⟨δ', hδ', hloc'⟩ := internal_eq_ofReal_of_near hD'l hU hzU
  have hc : Continuous fun x : ℂ => D.1 (z, x) := D.1.continuous.comp (continuous_const.prodMk continuous_id)
  have hc' : Continuous fun x : ℂ => D'.1 (z, x) := D'.1.continuous.comp (continuous_const.prodMk continuous_id)
  have hS : IsOpen {x : ℂ | D.1 (z, x) < δ ∧ D'.1 (z, x) < δ'} :=
    (isOpen_lt hc continuous_const).inter (isOpen_lt hc' continuous_const)
  have hzS : z ∈ {x : ℂ | D.1 (z, x) < δ ∧ D'.1 (z, x) < δ'} := by
    simp only [mem_ofPred_eq, D.2.self_eq_zero, D'.2.self_eq_zero]; exact ⟨hδ, hδ'⟩
  refine ⟨_, hS.mem_nhds hzS, Real.exp M, Real.exp_pos M, fun x hx y hy => ?_⟩
  have hUM : ∀ x ∈ U, |ξ * f x| ≤ M := fun x hx =>
    hM x (Metric.ball_subset_closedBall hx)
  have hlo : ∀ x ∈ U, -M ≤ ξ * f x := fun x hx => by linarith [(abs_le.1 (hUM x hx)).1]
  have hhi : ∀ x ∈ U, ξ * f x ≤ M := fun x hx => (abs_le.1 (hUM x hx)).2
  obtain ⟨h1, h2⟩ := internal_mem_Icc_of_le D' hD' hU hlo hhi x y
  rw [hloc x y hx.1 hy.1, hloc' x y hx.2 hy.2] at *
  have hd : 0 ≤ D.1 (x, y) := dist_nonneg (x := D.pt x) (y := D.pt y)
  have hd' : 0 ≤ D'.1 (x, y) := dist_nonneg (x := D'.pt x) (y := D'.pt y)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos _).le hd)] at h2
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_le_ofReal_iff hd'] at h1
  refine ⟨h2, ?_⟩
  have : Real.exp M * Real.exp (-M) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos M, Real.exp_pos (-M), mul_le_mul_of_nonneg_left h1 (Real.exp_pos M).le]

/-- A one-sided Lipschitz bound `E' ≤ K E` on `T` gives `dim_{E'} T ≤ dim_E T`. -/
theorem dimH_image_le_of_dist_le {E E' : ContMetric} {T : Set ℂ} {K : ℝ} (hK : 0 < K)
    (h : ∀ x ∈ T, ∀ y ∈ T, E'.1 (x, y) ≤ K * E.1 (x, y)) :
    dimH (E'.pt '' T) ≤ dimH (E.pt '' T) := by
  have hL : LipschitzOnWith ⟨K, hK.le⟩ (fun p : E.Space => E'.pt (E.unpt p)) (E.pt '' T) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact h x hx y hy
  have himg : (fun p : E.Space => E'.pt (E.unpt p)) '' (E.pt '' T) = E'.pt '' T := by
    rw [image_image]; rfl
  simpa only [himg] using hL.dimH_image_le

/-- **Dimension invariance under Weyl scaling.** If `D` is a length metric and the continuous
metric `D'` equals `e^{ξ f}·D` for a continuous `f`, then `D.pt '' X` and `D'.pt '' X` have the
same Hausdorff dimension, for every `X ⊆ ℂ`. -/
theorem dimH_image_weyl_eq {D D' : ContMetric} (hD : D.IsLength) {ξ : ℝ} {f : C(ℂ, ℝ)}
    (hD' : ∀ z w : ℂ, ENNReal.ofReal (D'.1 (z, w)) = weylScale ξ f D z w) (X : Set ℂ) :
    dimH (D'.pt '' X) = dimH (D.pt '' X) := by
  choose S hS K hK hbi using exists_nhds_bilip_of_weyl hD hD'
  obtain ⟨s, hsc, hs⟩ := TopologicalSpace.countable_cover_nhds hS
  have hX : ∀ {E : ContMetric}, E.pt '' X = ⋃ z ∈ s, E.pt '' (X ∩ S z) := by
    intro E
    rw [← image_iUnion₂, ← inter_iUnion₂, hs, inter_univ]
  rw [hX (E := D'), hX (E := D), dimH_bUnion hsc, dimH_bUnion hsc]
  refine le_antisymm (iSup₂_mono fun z _ => ?_) (iSup₂_mono fun z _ => ?_)
  · exact dimH_image_le_of_dist_le (hK z) fun x hx y hy =>
      (hbi z x hx.2 y hy.2).1
  · exact dimH_image_le_of_dist_le (hK z) fun x hx y hy =>
      (hbi z x hx.2 y hy.2).2

/-- **Constant scaling**: if `D' = C · D` with `C > 0` and `D` a length metric, then `D'` and `D`
give every set the same Hausdorff dimension. -/
theorem dimH_image_smul_eq {D D' : ContMetric} (hD : D.IsLength) {C : ℝ} (hC : 0 < C)
    (hD' : ∀ z w : ℂ, D'.1 (z, w) = C * D.1 (z, w)) (X : Set ℂ) :
    dimH (D'.pt '' X) = dimH (D.pt '' X) := by
  refine dimH_image_weyl_eq hD (ξ := 1) (f := ContinuousMap.const ℂ (Real.log C)) ?_ X
  intro z w
  rw [weylScale_const_of_isLength hD, hD', one_mul, Real.exp_log hC]

end LQGMetricKPZ.Internal
