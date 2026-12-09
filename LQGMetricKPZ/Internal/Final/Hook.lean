import LQGMetricKPZ.Internal.Final.Cor
import LQGMetricKPZ.Internal.Final.Thm15
import LQGMetricKPZ.Internal.Thick.LowerAS

/-!
# Discharging the (1.11) hypothesis of the conditional assembly lemmas

`alphaStar_dimH_mem`: the exponent `α* = Q − √(Q² − 2 dim_H X)` lies in `[−2, 2]`, so the (1.11)
lower bound `thick_lower_ae_gffPlusCont` applies at `α*`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal.Final

open LQGMetric MeasureTheory Set
open scoped ENNReal

theorem alphaStar_dimH_mem {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) (X : Set ℂ) :
    Q γ - Real.sqrt (Q γ ^ 2 - 2 * (dimH X).toReal) ∈ Icc (-2 : ℝ) 2 :=
  alphaStar_mem hγ0 hγ2 ENNReal.toReal_nonneg
    (ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using Internal.dimH_le_two X))

end LQGMetricKPZ.Internal.Final
