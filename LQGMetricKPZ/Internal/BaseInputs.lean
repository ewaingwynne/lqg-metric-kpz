import LQGMetric.Assembly.MainFinal
import LQGMetric.Papers.DFGPS.DFGPSM2Asm2
import LQGMetric.Papers.GM.S1.Eq115
import LQGMetric.Papers.GM.S4.Iterate6Main
import LQGMetric.Papers.DG.XiQBound

/-!
# Unconditional base inputs

Re-creations (under distinct names) of the one-line wrappers of
`SmallGammaGeodesics/Core/GMInputs.lean` in the base dependency, which discharge the Ding–Gwynne
and DFGPS inputs of `LQGMetric.DFGPS.dfgpsProp3_18_cited`.  Nothing here is new mathematics.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Base

open LQGMetric LQGMetric.Blueprint

/-- the DZZ-level inputs of the Ding–Gwynne chain -/
theorem dzzInputsDGForm : DG.DZZInputsDGForm :=
  DG.dzzInputsDGForm_of (DZZ.dzzInputsDG_of_exp (DZZ.dzzLem53ExpAll_of_hbadB l53HbadBAll_proved))

/-- Ding–Gwynne Theorem 1.5, uniform form -/
theorem dgThm1_5KU : DGThm1_5KU :=
  DG.wire_dgThm1_5KU_of DG.L37Q.dgLem3_7 (DG.dgProp3_16_of_lem37 DG.L37Q.dgLem3_7)
    dzzInputsDGForm

/-- Ding–Gwynne Proposition 3.21 -/
theorem dgProp3_21 : DGProp3_21 :=
  DG.wire_dgProp3_21_of DG.L37Q.dgLem3_7 dzzInputsDGForm

/-- **DFGPS Proposition 3.18**, unconditionally. -/
theorem dfgpsProp3_18 : DFGPSProp3_18 :=
  DFGPS.dfgpsProp3_18_cited LM.lmLem3_1a dgThm1_5KU dgProp3_21

/-- `0 < ξ(γ)` for `γ > 0`. -/
theorem xiGamma_pos {γ : ℝ} (hγ : 0 < γ) : 0 < xiGamma γ := DG.xiGamma_pos hγ

/-- `0 < Q γ - 2` for `γ ∈ (0,2)`. -/
theorem Q_sub_two_pos {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) : 0 < Q γ - 2 :=
  GM.gm_Q_sub_two_pos hγ hγ2

end LQGMetricKPZ.Base
