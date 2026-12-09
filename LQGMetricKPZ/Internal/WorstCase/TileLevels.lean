import LQGMetricKPZ.Internal.Tiling.Basic
import LQGMetricKPZ.Internal.WorstCase.SmallCovers
import LQGMetricKPZ.Internal.WorstCase.Levels

/-!
# Euclidean dimension from covers by neighbourhoods of tiles
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal.WC

open LQGMetric MeasureTheory Set Finset Metric
open scoped ENNReal NNReal

lemma DSq.norm_sub_le {q : DSq} {p p' : ℂ} (hp : p ∈ q.set) (hp' : p' ∈ q.set) :
    ‖p - p'‖ ≤ 2 * q.side := by
  rw [DSq.mem_set] at hp hp'
  have h1 : |p.re - p'.re| ≤ q.side := by
    rw [abs_le]; constructor <;> nlinarith [hp.1, hp.2.1, hp'.1, hp'.2.1]
  have h2 : |p.im - p'.im| ≤ q.side := by
    rw [abs_le]; constructor <;> nlinarith [hp.2.2.1, hp.2.2.2, hp'.2.2.1, hp'.2.2.2]
  calc ‖p - p'‖ ≤ |(p - p').re| + |(p - p').im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 2 * q.side := by simp only [Complex.sub_re, Complex.sub_im]; linarith

lemma ediam_thickening_le (q : DSq) :
    Metric.ediam (thickening (4 * q.side) q.set) ≤ ENNReal.ofReal (10 * q.side) := by
  refine Metric.ediam_le fun u hu v hv => ?_
  rw [Metric.mem_thickening_iff] at hu hv
  obtain ⟨p, hp, hup⟩ := hu
  obtain ⟨p', hp', hvp⟩ := hv
  rw [edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  have := DSq.norm_sub_le hp hp'
  have h3 : dist u v ≤ dist u p + dist p p' + dist p' v := dist_triangle4 _ _ _ _
  have h4 : dist p p' = ‖p - p'‖ := dist_eq_norm _ _
  rw [dist_comm p' v] at h3
  linarith

/-- **From neighbourhoods of tiles with small `x`-sums to a bound on `dim_H`.** -/
theorem dimH_le_of_tile_levels {X : Set ℂ} {x : ℝ} (hx : 0 < x)
    (H : ∀ η : ℝ, 0 < η → ∃ T : ℕ → Finset DSq,
      X ⊆ (⋃ m, ⋃ q ∈ T m, thickening (4 * q.side) q.set) ∧
      ∑' m, ∑ q ∈ T m, ENNReal.ofReal q.side ^ x ≤ ENNReal.ofReal η) :
    dimH X ≤ ENNReal.ofReal x := by
  classical
  have hnull : μH[x] X = 0 := by
    refine hausdorffMeasure_eq_zero_of_small_covers' (ι := ℕ × DSq) hx ?_
    intro r hr ε hε
    set ρ : ℝ := (min r 1).toReal with hρ
    have hρ0 : 0 < ρ := ENNReal.toReal_pos (lt_min hr one_pos).ne' (ne_top_of_le_ne_top
      ENNReal.one_ne_top (min_le_right _ _))
    have hρr : ENNReal.ofReal ρ ≤ r := by
      rw [hρ, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))]
      exact min_le_left _ _
    set η : ℝ := min ((ε : ℝ) / 10 ^ x) ((ρ / 10) ^ x) with hη
    have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
    have hη0 : 0 < η := lt_min (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
    obtain ⟨T, hcov, hsum⟩ := H η hη0
    refine ⟨fun i => if i.2 ∈ T i.1 then thickening (4 * i.2.side) i.2.set else ∅, ?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨n, hn⟩ := mem_iUnion.1 (hcov hy)
      obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1 hn
      exact mem_iUnion.2 ⟨(n, q), by simp only [hq, ite_true]; exact hyq⟩
    · intro i
      by_cases hi : i.2 ∈ T i.1
      · simp only [hi, ite_true]
        refine (ediam_thickening_le i.2).trans ?_
        have h1 : ENNReal.ofReal i.2.side ^ x ≤ ENNReal.ofReal η :=
          calc ENNReal.ofReal i.2.side ^ x ≤ ∑ q ∈ T i.1, ENNReal.ofReal q.side ^ x :=
                Finset.single_le_sum (f := fun q : DSq => ENNReal.ofReal q.side ^ x)
                  (fun _ _ => bot_le) hi
            _ ≤ ∑' n, ∑ q ∈ T n, ENNReal.ofReal q.side ^ x :=
                ENNReal.le_tsum (f := fun n => ∑ q ∈ T n, ENNReal.ofReal q.side ^ x) i.1
            _ ≤ _ := hsum
        rw [ENNReal.ofReal_rpow_of_nonneg i.2.side_pos.le hx.le,
          ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
        have h2 : i.2.side ^ x ≤ (ρ / 10) ^ x := h1.trans (min_le_right _ _)
        have h3 : i.2.side ≤ ρ / 10 := (Real.rpow_le_rpow_iff i.2.side_pos.le (by positivity) hx).1 h2
        exact (ENNReal.ofReal_le_ofReal (by linarith)).trans hρr
      · simp [hi]
    · have hz : ∀ i : ℕ × DSq, Metric.ediam (if i.2 ∈ T i.1 then thickening (4 * i.2.side) i.2.set
            else ∅) ^ x ≤ if i.2 ∈ T i.1 then ENNReal.ofReal 10 ^ x * ENNReal.ofReal i.2.side ^ x
            else 0 := by
        intro i
        by_cases hi : i.2 ∈ T i.1
        · simp only [hi, ite_true]
          calc _ ≤ ENNReal.ofReal (10 * i.2.side) ^ x := ENNReal.rpow_le_rpow
                (ediam_thickening_le i.2) hx.le
            _ = _ := by
              rw [ENNReal.ofReal_mul (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ hx.le]
        · simp [hi, ENNReal.zero_rpow_of_pos hx]
      calc ∑' i : ℕ × DSq, Metric.ediam (if i.2 ∈ T i.1 then thickening (4 * i.2.side) i.2.set
            else ∅) ^ x
          ≤ ∑' i : ℕ × DSq, (if i.2 ∈ T i.1 then ENNReal.ofReal 10 ^ x *
              ENNReal.ofReal i.2.side ^ x else 0) := ENNReal.tsum_le_tsum hz
        _ = ∑' n : ℕ, ∑ q ∈ T n, ENNReal.ofReal 10 ^ x * ENNReal.ofReal q.side ^ x := by
            have this : ∀ n : ℕ, ∑' q : DSq, (if q ∈ T n then ENNReal.ofReal 10 ^ x *
                ENNReal.ofReal q.side ^ x else 0) =
                ∑ q ∈ T n, ENNReal.ofReal 10 ^ x * ENNReal.ofReal q.side ^ x := by
              intro n
              rw [tsum_eq_sum (s := T n) (fun q hq => by simp [hq])]
              exact Finset.sum_congr rfl fun q hq => by simp [hq]
            refine (ENNReal.tsum_prod (f := fun n q => if q ∈ T n then ENNReal.ofReal 10 ^ x *
              ENNReal.ofReal q.side ^ x else 0)).trans ?_
            simp only [this]
        _ = ENNReal.ofReal 10 ^ x * ∑' n : ℕ, ∑ q ∈ T n, ENNReal.ofReal q.side ^ x := by
            simp only [← Finset.mul_sum]
            rw [ENNReal.tsum_mul_left]
        _ ≤ ENNReal.ofReal 10 ^ x * ENNReal.ofReal η := by gcongr
        _ ≤ ε := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by norm_num) hx.le,
              ← ENNReal.ofReal_mul (by positivity)]
            have : (10 : ℝ) ^ x * η ≤ ε := by
              have h10 : (0 : ℝ) < 10 ^ x := by positivity
              calc (10 : ℝ) ^ x * η ≤ 10 ^ x * ((ε : ℝ) / 10 ^ x) :=
                    mul_le_mul_of_nonneg_left (min_le_left _ _) h10.le
                _ = ε := by field_simp
            exact (ENNReal.ofReal_le_ofReal this).trans (by simp)
  have hne : μH[x] X ≠ ⊤ := by rw [hnull]; exact ENNReal.zero_ne_top
  have := dimH_le_of_hausdorffMeasure_ne_top (d := x.toNNReal) (s := X)
    (by rwa [Real.coe_toNNReal _ hx.le])
  simpa [ENNReal.ofReal] using this

end LQGMetricKPZ.Internal.WC
