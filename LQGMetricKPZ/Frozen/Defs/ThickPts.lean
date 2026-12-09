/-
KPZ formulas for the Liouville quantum gravity metric (Gwynne–Pfeffer, arXiv:1905.11790):
a Lean formalization.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Thick points
-/

noncomputable section

open Filter Topology

namespace LQGMetricKPZ

/-- α-thick points (paper.txt:L336-L344, PDF (1.10); tex:L384-L387) of a circle-average process `H ε z`
(AUTO-3: `H` is a version of the circle-average process of the field). -/
def thickPts (H : ℝ → ℂ → ℝ) (α : ℝ) : Set ℂ :=
  {z | Tendsto (fun ε => H ε z / Real.log ε⁻¹) (𝓝[>] 0) (𝓝 α)}

end LQGMetricKPZ

end
