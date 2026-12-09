import LQGMetricKPZ.Internal.Tiling.Basic
import LQGMetricKPZ.Internal.BaseInputs

/-!
# Lemma 4.1: geometry of the closed vs the open centred square (S2 P7, G5)

`sqCentred_eq`: the base open square `DFGPS.sqCentred |S| (centre S)` is the interior of `S`.
`qdiam_le_of_internalDiam`: if `D_h(·,·; int S)`-diameter of the open square is `≤ c` then the
global diameter of the closed square is `≤ c`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal

open LQGMetric LQGMetric.Blueprint Set Metric Complex
open scoped ENNReal

lemma sqCentred_eq (q : DSq) : DFGPS.sqCentred q.side q.center =
    Ioo ((q.i : ℝ) * q.side) ((q.i + 1) * q.side) ×ℂ
      Ioo ((q.j : ℝ) * q.side) ((q.j + 1) * q.side) := by
  have hs := q.side_pos
  ext w
  unfold DFGPS.sqCentred
  rw [DFGPS.mem_scaleSet_iff hs, mem_reProdIm]
  simp only [DSq.center, Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.I_re,
    Complex.I_im, mem_ofPred_eq, mem_Ioo]
  rw [lt_div_iff₀ hs, div_lt_iff₀ hs, lt_div_iff₀ hs, div_lt_iff₀ hs]
  constructor
  · rintro ⟨a, b, c, e⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨⟨a, b⟩, c, e⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

lemma DSq.set_subset_closure_open (q : DSq) :
    q.set ⊆ closure (DFGPS.sqCentred q.side q.center) := by
  have hs := q.side_pos
  rw [sqCentred_eq, closure_reProdIm, closure_Ioo (by nlinarith), closure_Ioo (by nlinarith),
    DSq.set_eq_reProdIm]

lemma DSq.center_mem_unitSq {q : DSq} (hq : q.InUnit) : q.center ∈ unitSq := by
  have hs := q.side_pos
  have := DSq.set_subset_unitSq hq
  apply this
  rw [DSq.mem_set]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [DSq.center] <;> nlinarith

/-- the global quantum diameter of the closed square is at most the internal diameter of the open
centred square -/
theorem qdiam_le_of_internalDiam (d : ContMetric) (q : DSq) {c : ℝ≥0∞}
    (h : internalDiam d (DFGPS.sqCentred q.side q.center)
      (DFGPS.sqCentred q.side q.center) ≤ c) : qdiam d q.set ≤ c := by
  unfold qdiam
  refine iSup₂_le fun u hu => iSup₂_le fun v hv => ?_
  set O := DFGPS.sqCentred q.side q.center
  have hcl : IsClosed {p : ℂ × ℂ | ENNReal.ofReal (d.1 p) ≤ c} :=
    isClosed_le (ENNReal.continuous_ofReal.comp d.1.continuous) continuous_const
  have hsub : O ×ˢ O ⊆ {p : ℂ × ℂ | ENNReal.ofReal (d.1 p) ≤ c} := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    have h1 : ENNReal.ofReal (d.1 (a, b)) ≤ d.internal O a b := by
      have := MetricGeometry.edist_le_internalEDist (d.pt '' O) (d.pt a) (d.pt b)
      rw [edist_dist] at this
      exact this
    refine h1.trans (le_trans ?_ h)
    unfold internalDiam
    exact le_iSup₂_of_le a ha (le_iSup₂_of_le b hb le_rfl)
  have := closure_minimal hsub hcl
  rw [closure_prod_eq] at this
  exact this ⟨q.set_subset_closure_open hu, q.set_subset_closure_open hv⟩

end LQGMetricKPZ.Internal
