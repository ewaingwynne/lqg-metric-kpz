import LQGMetric.Statement.LQGMetric
import LQGMetric.Metric.CurveNatural
import Mathlib.Topology.MetricSpace.HausdorffDimension
import LQGMetricKPZ.Frozen.Defs.DimQ

/-!
# Rectifiable paths have quantum dimension at most one

A continuous curve of finite `D`-length is the image of an interval `[0, L]` under a `1`-Lipschitz
map (arc-length reparametrization, `MetricGeometry.lengthParam`), so its Hausdorff dimension in
`(ℂ, D)` is at most `1`.  We also record that `D`-continuity of a path implies Euclidean continuity
(`D` induces the Euclidean topology), so the image of a compact interval is compact, hence Borel.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace LQGMetricKPZ.Internal.Cor

open LQGMetric Set MeasureTheory
open scoped ENNReal

/-- `D`-continuity of a path implies Euclidean continuity. -/
theorem continuousOn_of_D {D : ContMetric} {η : ℝ → ℂ} {s : Set ℝ}
    (hc : ContinuousOn (D.pt ∘ η) s) : ContinuousOn η s := by
  rw [Metric.continuousOn_iff] at hc ⊢
  intro x hx ε hε
  obtain ⟨δ, hδ, hsmall⟩ := D.2.euclidean_of_small (η x) ε hε
  obtain ⟨δ', hδ', hcl⟩ := hc x hx δ hδ
  refine ⟨δ', hδ', fun y hy hyx => ?_⟩
  have h1 := hcl y hy hyx
  have h2 : D.1 (η x, η y) < δ := by
    have : dist ((D.pt ∘ η) y) ((D.pt ∘ η) x) = D.1 (η y, η x) := rfl
    rw [this, D.2.symm] at h1
    exact h1
  have := hsmall (η y) h2
  rw [dist_eq_norm, norm_sub_rev]
  exact this

/-- The Euclidean image of a compact interval under a `D`-continuous path is Borel. -/
theorem measurableSet_image_Icc {D : ContMetric} {η : ℝ → ℂ} {a b : ℝ}
    (hc : ContinuousOn (D.pt ∘ η) (Icc a b)) : MeasurableSet (η '' Icc a b) :=
  ((isCompact_Icc.image_of_continuousOn (continuousOn_of_D hc)).isClosed).measurableSet

/-- A curve of finite `D`-length has quantum dimension at most `1`. -/
theorem dimQ_image_le_one {D : ContMetric} {η : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn (D.pt ∘ η) (Icc a b)) (hL : D.len η a b ≠ ⊤) :
    dimQ D (η '' Icc a b) ≤ 1 := by
  unfold dimQ
  have hL' : MetricGeometry.curveLength (D.pt ∘ η) a b ≠ ⊤ := hL
  set L := (MetricGeometry.curveLength (D.pt ∘ η) a b).toReal
  have hlip := MetricGeometry.lipschitzOnWith_lengthParam hab hc hL'
  have hsub : D.pt '' (η '' Icc a b) ⊆
      MetricGeometry.lengthParam (D.pt ∘ η) a b '' Icc 0 L := by
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨variationOnFromTo (D.pt ∘ η) (Icc a b) a t, ?_, ?_⟩
    · rw [← MetricGeometry.variationOnFromTo_image_Icc hab hc hL']
      exact ⟨t, ht, rfl⟩
    · exact MetricGeometry.lengthParam_variationOnFromTo hL' ht
  calc dimH (D.pt '' (η '' Icc a b))
      ≤ dimH (MetricGeometry.lengthParam (D.pt ∘ η) a b '' Icc 0 L) := dimH_mono hsub
    _ ≤ dimH (Icc (0 : ℝ) L) := hlip.dimH_image_le
    _ ≤ dimH (univ : Set ℝ) := dimH_mono (subset_univ _)
    _ = 1 := Real.dimH_univ

end LQGMetricKPZ.Internal.Cor

end
