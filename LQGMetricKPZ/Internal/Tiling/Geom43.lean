import LQGMetricKPZ.Internal.Tiling.Basic
import LQGMetric.Papers.DFGPS.Defs

/-!
# Lemma 4.3: geometry (`lem:4.3#direct-geometry`, S2 G9)

`boundaryDist_ge_setDistIn`: for a length metric `d` and a dyadic square `S` with centre `z` and
side `s`,
`D(B̄_{3s/4}(z), ∂B_{3s/2}(z); B_{2s}(z)) ≤ D(S, ∂B_s(S))`,
the quantity to which DFGPS Proposition 3.1 applies (`prop3_1_centre_ann`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal

open LQGMetric LQGMetric.Blueprint Set Metric Complex Filter Topology
open scoped ENNReal

open MetricGeometry in
/-- a short path from `u` (inside `B_b(z)`) to `w` (outside) hits `∂B_b(z)`, and the part before
that has internal (in `B_c(z)`, `c > b`) length at most the path length. -/
theorem setDistIn_le_edist {d : ContMetric} (hd : d.IsLength) {A : Set ℂ} {z : ℂ} {b c : ℝ}
    (hbc : b < c) {u w : ℂ} (hu : u ∈ A) (huz : ‖u - z‖ < b) (hw : b ≤ ‖w - z‖) :
    DFGPS.setDistIn d A (sphere z b) (ball z c) ≤ edist (d.pt u) (d.pt w) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨γ, hγ⟩ := hd (d.pt u) (d.pt w) ε (by exact_mod_cast hε)
  rw [ENNReal.ofReal_coe_nnreal] at hγ
  set P : ℝ → d.Space := ⇑γ.extend with hPdef
  have hPc : Continuous P := γ.continuous_extend
  have hA : IsClosed (d.pt '' ball z b)ᶜ := (d.isOpen_image_pt isOpen_ball).isClosed_compl
  have h1 : P 1 ∈ (d.pt '' ball z b)ᶜ := by
    rw [hPdef, Path.extend_one]
    intro h
    have := (d.mem_image_pt (z := w)).1 h
    rw [mem_ball, dist_eq_norm] at this
    linarith
  obtain ⟨s₀, hs, hsA, hbefore⟩ := exists_first_hit hPc.continuousOn hA ⟨1, ⟨zero_le_one, le_rfl⟩, h1⟩
  have hin : ∀ t ∈ Ico 0 s₀, P t ∈ d.pt '' ball z b := fun t ht => not_not.1 (hbefore t ht)
  have hP0 : P 0 = d.pt u := Path.extend_zero γ
  have hs0 : 0 < s₀ := by
    rcases hs.1.eq_or_lt with h | h
    · exfalso
      rw [← h, hP0] at hsA
      exact hsA ⟨u, by rw [mem_ball, dist_eq_norm]; exact huz, rfl⟩
    · exact h
  have hnorm : ∀ t ∈ Ico 0 s₀, ‖d.unpt (P t) - z‖ < b := fun t ht => by
    have : d.unpt (P t) ∈ ball z b := d.mem_image_pt.1 (hin t ht)
    rwa [mem_ball, dist_eq_norm] at this
  have hg : Continuous fun t => ‖d.unpt (P t) - z‖ :=
    (continuous_norm.comp ((d.continuous_unpt.comp hPc).sub continuous_const))
  have hne : (𝓝[Ico 0 s₀] s₀).NeBot := right_nhdsWithin_Ico_neBot hs0
  have hle : ‖d.unpt (P s₀) - z‖ ≤ b :=
    le_of_tendsto ((hg.tendsto s₀).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun t ht => (hnorm t ht).le)
  have hge : b ≤ ‖d.unpt (P s₀) - z‖ := by
    by_contra hlt
    push Not at hlt
    exact hsA (d.mem_image_pt (z := d.unpt (P s₀)) |>.2 (by rw [mem_ball, dist_eq_norm]; exact hlt))
  have hq : d.unpt (P s₀) ∈ sphere z b := by
    rw [mem_sphere, dist_eq_norm]; exact le_antisymm hle hge
  have hmaps : MapsTo P (Icc 0 s₀) (d.pt '' ball z c) := by
    intro t ht
    rcases ht.2.eq_or_lt with h | h
    · rw [h]
      refine (d.mem_image_pt (z := d.unpt (P s₀))).2 ?_
      rw [mem_ball, dist_eq_norm]; linarith
    · refine (d.mem_image_pt (z := d.unpt (P t))).2 ?_
      rw [mem_ball, dist_eq_norm]; linarith [hnorm t ⟨ht.1, h⟩]
  have hint := internalEDist_le_curveLength hs.1 hPc.continuousOn hmaps
  rw [hP0] at hint
  have hlen : curveLength P 0 s₀ ≤ pathLength γ := curveLength_mono P le_rfl hs.2
  calc DFGPS.setDistIn d A (sphere z b) (ball z c)
      ≤ d.internal (ball z c) u (d.unpt (P s₀)) :=
        (iInf₂_le u hu).trans (iInf₂_le (d.unpt (P s₀)) hq)
    _ ≤ pathLength γ := hint.trans hlen
    _ ≤ _ := hγ

lemma ab_bound (s a b : ℝ) (hs : 0 < s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : (a + s/2)^2 + (b + s/2)^2 < (3/2*s)^2) : a^2 + b^2 < s^2 := by
  by_contra hc
  push Not at hc
  have hab : s ≤ a + b := by nlinarith
  nlinarith

lemma clamp_bound (s x y : ℝ) (hs : 0 < s) (h : x^2 + y^2 < (3/2*s)^2) :
    ∃ cx cy : ℝ, -(s/2) ≤ cx ∧ cx ≤ s/2 ∧ -(s/2) ≤ cy ∧ cy ≤ s/2 ∧
      (x-cx)^2 + (y-cy)^2 < s^2 := by
  have hx2 : x^2 < (3/2*s)^2 := by nlinarith [sq_nonneg y]
  have hy2 : y^2 < (3/2*s)^2 := by nlinarith [sq_nonneg x]
  have hxb : -(3/2*s) < x ∧ x < 3/2*s := abs_lt.1 (sq_lt_sq.1 (by simpa using hx2) |>.trans_eq (abs_of_pos (by positivity)))
  have hyb : -(3/2*s) < y ∧ y < 3/2*s := abs_lt.1 (sq_lt_sq.1 (by simpa using hy2) |>.trans_eq (abs_of_pos (by positivity)))
  rcases le_or_gt x (-(s/2)) with hx1 | hx1
  · rcases le_or_gt y (-(s/2)) with hy1 | hy1
    · refine ⟨-(s/2), -(s/2), by linarith, by linarith, by linarith, by linarith, ?_⟩
      have := ab_bound s (-x - s/2) (-y - s/2) hs (by linarith) (by linarith) (by nlinarith)
      nlinarith
    · rcases le_or_gt y (s/2) with hy3 | hy3
      · refine ⟨-(s/2), y, by linarith, by linarith, by linarith, by linarith, ?_⟩
        nlinarith
      · refine ⟨-(s/2), s/2, by linarith, by linarith, by linarith, by linarith, ?_⟩
        have := ab_bound s (-x - s/2) (y - s/2) hs (by linarith) (by linarith) (by nlinarith)
        nlinarith
  · rcases le_or_gt x (s/2) with hx3 | hx3
    · rcases le_or_gt y (-(s/2)) with hy1 | hy1
      · refine ⟨x, -(s/2), by linarith, by linarith, by linarith, by linarith, ?_⟩
        nlinarith
      · rcases le_or_gt y (s/2) with hy3 | hy3
        · exact ⟨x, y, by linarith, by linarith, by linarith, by linarith, by nlinarith⟩
        · refine ⟨x, s/2, by linarith, by linarith, by linarith, by linarith, ?_⟩
          nlinarith
    · rcases le_or_gt y (-(s/2)) with hy1 | hy1
      · refine ⟨s/2, -(s/2), by linarith, by linarith, by linarith, by linarith, ?_⟩
        have := ab_bound s (x - s/2) (-y - s/2) hs (by linarith) (by linarith) (by nlinarith)
        nlinarith
      · rcases le_or_gt y (s/2) with hy3 | hy3
        · refine ⟨s/2, y, by linarith, by linarith, by linarith, by linarith, ?_⟩
          nlinarith
        · refine ⟨s/2, s/2, by linarith, by linarith, by linarith, by linarith, ?_⟩
          have := ab_bound s (x - s/2) (y - s/2) hs (by linarith) (by linarith) (by nlinarith)
          nlinarith

/-- the square lies in `B̄_{3s/4}(z)` -/
lemma DSq.set_subset_closedBall (q : DSq) : q.set ⊆ closedBall q.center (3 / 4 * q.side) := by
  intro x hx
  have hs := q.side_pos
  rw [DSq.mem_set] at hx
  rw [mem_closedBall, dist_eq_norm, Complex.norm_def, Real.sqrt_le_left (by positivity)]
  simp only [DSq.center, Complex.sub_re, Complex.sub_im, Complex.normSq_apply]
  nlinarith [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]

/-- points of `∂B_s(S)` lie outside `B_{3s/2}(z)` -/
lemma DSq.nbhdFrontier_far (q : DSq) {w : ℂ} (hw : w ∈ nbhdFrontier q.set q.side) :
    3 / 2 * q.side ≤ ‖w - q.center‖ := by
  have hs := q.side_pos
  unfold nbhdFrontier at hw
  rw [frontier, isOpen_thickening.interior_eq] at hw
  by_contra hlt
  push Not at hlt
  apply hw.2
  rw [mem_thickening_iff]
  have hn : (w.re - q.center.re) ^ 2 + (w.im - q.center.im) ^ 2 < (3 / 2 * q.side) ^ 2 := by
    have h1 : ‖w - q.center‖ ^ 2 < (3 / 2 * q.side) ^ 2 := by
      have := norm_nonneg (w - q.center)
      nlinarith
    rwa [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      ← sq, ← sq] at h1
  obtain ⟨cx, cy, h1, h2, h3, h4, h5⟩ := clamp_bound q.side _ _ hs hn
  refine ⟨⟨q.center.re + cx, q.center.im + cy⟩, ?_, ?_⟩
  · rw [DSq.mem_set]
    simp only [DSq.center] at h1 h2 h3 h4 ⊢
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rw [Complex.dist_eq, Complex.norm_def, Real.sqrt_lt' hs, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    nlinarith

/-- **Geometry** (`lem:4.3#direct-geometry`): the annulus distance bounds `D(S, ∂B_{|S|}(S))` from
below, for a length metric. -/
theorem setDistIn_le_boundaryDist {d : ContMetric} (hd : d.IsLength) (q : DSq) :
    DFGPS.setDistIn d (closedBall q.center (3 / 4 * q.side)) (sphere q.center (3 / 2 * q.side))
      (ball q.center (2 * q.side)) ≤ boundaryDist d q.set q.side := by
  have hs := q.side_pos
  unfold boundaryDist setDist
  refine MetricGeometry.le_setEDist.2 fun x hx y hy => ?_
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨w, hw, rfl⟩ := hy
  have hu' := DSq.set_subset_closedBall q hu
  rw [mem_closedBall, dist_eq_norm] at hu'
  exact setDistIn_le_edist hd (A := closedBall q.center (3 / 4 * q.side)) (by linarith)
    (mem_closedBall.2 (by rwa [dist_eq_norm])) (by linarith) (q.nbhdFrontier_far hw)

end LQGMetricKPZ.Internal
