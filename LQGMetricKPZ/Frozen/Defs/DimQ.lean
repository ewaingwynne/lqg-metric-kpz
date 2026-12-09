/-
KPZ formulas for the Liouville quantum gravity metric (Gwynne–Pfeffer, arXiv:1905.11790):
a Lean formalization.
-/
import LQGMetric.Statement.Metric
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Quantum dimension
-/

noncomputable section

open LQGMetric
open scoped ENNReal

namespace LQGMetricKPZ

/-- Quantum dimension `dim^γ_H X` (paper.txt:L303-L314; tex:L360-L366): the Hausdorff dimension of `X`
as a subset of the metric space `(ℂ, D)`. -/
def dimQ (D : ContMetric) (X : Set ℂ) : ℝ≥0∞ := dimH (D.pt '' X)

end LQGMetricKPZ

end
