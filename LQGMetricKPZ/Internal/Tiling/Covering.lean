import LQGMetricKPZ.Internal.Tiling.Basic
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Covering of `[0,1]²` by `ℛ_m` (`def:Rm#covering`, S2 §4.2, G10, P12)

For every continuous metric `d` there is `m₁` such that for all `m ≥ m₁` the squares of `ℛ_m`
cover `[0,1]²` (`tilingOf_covers`).  The claim of the paper that the squares of `ℛ_m` "intersect
only along their boundaries" is **not** proved (S2 F2: it does not follow from the definition) and
is not used.  No length property is needed for the covering.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal

open LQGMetric LQGMetric.Blueprint Set Metric Complex Filter
open scoped ENNReal Topology

lemma norm_mk_sub_mk_horiz (x x' y : ℝ) : ‖(⟨x, y⟩ : ℂ) - ⟨x', y⟩‖ = |x - x'| := by
  have : (⟨x, y⟩ : ℂ) - ⟨x', y⟩ = ((x - x' : ℝ) : ℂ) := by apply Complex.ext <;> simp
  rw [this, Complex.norm_real, Real.norm_eq_abs]

/-- a point of `∂B_{|S|}(S)` at distance `|S|` to the right of `S`, near a corner of `S` -/
lemma DSq.exists_frontier_pt (q : DSq) :
    ∃ p ∈ q.set, ∃ w ∈ nbhdFrontier q.set q.side, ‖w - p‖ ≤ 2 * q.side := by
  have hs := q.side_pos
  set s := q.side with hsdef
  let p : ℂ := ⟨q.i * s, q.j * s⟩
  let p' : ℂ := ⟨(q.i + 1) * s, q.j * s⟩
  let w : ℂ := ⟨(q.i + 2) * s, q.j * s⟩
  have hp : p ∈ q.set := by
    rw [DSq.mem_set]; refine ⟨le_rfl, ?_, le_rfl, ?_⟩ <;> dsimp [p] <;> nlinarith
  have hp' : p' ∈ q.set := by
    rw [DSq.mem_set]; refine ⟨?_, le_rfl, ?_, ?_⟩ <;> dsimp [p'] <;> nlinarith
  refine ⟨p, hp, w, ?_, ?_⟩
  · unfold nbhdFrontier
    rw [frontier, isOpen_thickening.interior_eq]
    constructor
    · rw [Metric.mem_closure_iff]
      intro ε hε
      set t := min (ε / 2) (s / 2) with ht
      have ht0 : 0 < t := lt_min (by linarith) (by linarith)
      have ht1 : t ≤ ε / 2 := min_le_left _ _
      have ht2 : t ≤ s / 2 := min_le_right _ _
      refine ⟨⟨(q.i + 2) * s - t, q.j * s⟩, ?_, ?_⟩
      · rw [mem_thickening_iff]
        refine ⟨p', hp', ?_⟩
        rw [Complex.dist_eq]
        simp only [p']
        rw [norm_mk_sub_mk_horiz, show ((q.i : ℝ) + 2) * s - t - (q.i + 1) * s = s - t by ring,
          abs_of_nonneg (by linarith)]
        linarith
      · rw [Complex.dist_eq]
        simp only [w]
        rw [norm_mk_sub_mk_horiz, show (q.i + 2 : ℝ) * s - ((q.i + 2) * s - t) = t by ring,
          abs_of_nonneg ht0.le]
        linarith
    · intro hw
      rw [mem_thickening_iff] at hw
      obtain ⟨y, hy, hyw⟩ := hw
      rw [DSq.mem_set] at hy
      rw [Complex.dist_eq] at hyw
      have := Complex.abs_re_le_norm (w - y)
      simp only [Complex.sub_re, w] at this
      rw [abs_of_nonneg (by nlinarith [hy.2.1])] at this
      rw [hsdef] at this
      nlinarith [hy.2.1]
  · simp only [p, w]
    rw [norm_mk_sub_mk_horiz, show ((q.i : ℝ) + 2) * s - q.i * s = 2 * s by ring,
      abs_of_nonneg (by linarith)]

/-- smallness of `d(S, ∂B_{|S|}(S))` uniformly for small squares -/
lemma boundaryDist_small (d : ContMetric) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ q : DSq, q.InUnit → N ≤ q.n → boundaryDist d q.set q.side ≤ ENNReal.ofReal ε := by
  set K : Set (ℂ × ℂ) := closedBall (0 : ℂ) 4 ×ˢ closedBall (0 : ℂ) 4 with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have huc := hKc.uniformContinuousOn_of_continuous d.1.continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ'⟩ := huc ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by linarith : 0 < δ / 4) (by norm_num : (2⁻¹ : ℝ) < 1)
  refine ⟨N, fun q hq hn => ?_⟩
  obtain ⟨p, hp, w, hw, hpw⟩ := q.exists_frontier_pt
  have hsmall : q.side ≤ (2⁻¹ : ℝ) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  have hcl : ∀ x ∈ q.set, ‖x‖ ≤ 2 := by
    intro x hx
    have hx' := DSq.set_subset_unitSq hq hx
    rw [mem_unitSq] at hx'
    refine (Complex.norm_le_abs_re_add_abs_im x).trans ?_
    rw [abs_of_nonneg hx'.1, abs_of_nonneg hx'.2.2.1]; linarith [hx'.2.1, hx'.2.2.2]
  have hpn := hcl p hp
  have hwn : ‖w‖ ≤ 4 := by
    calc ‖w‖ = ‖(w - p) + p‖ := by ring_nf
      _ ≤ ‖w - p‖ + ‖p‖ := norm_add_le _ _
      _ ≤ 2 * q.side + 2 := by linarith
      _ ≤ 4 := by linarith [q.side_le_one]
  have hlt : dist (p, w) (p, p) < δ := by
    rw [Prod.dist_eq]
    simp only [dist_self]
    rw [max_eq_right dist_nonneg, Complex.dist_eq]
    have := pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) N
    linarith
  have hd := hδ' (p, w) ⟨by simpa using (by linarith : ‖p‖ ≤ 4), by simpa using hwn⟩ (p, p)
    ⟨by simpa using (by linarith : ‖p‖ ≤ 4), by simpa using (by linarith : ‖p‖ ≤ 4)⟩ hlt
  rw [Real.dist_eq, d.2.self_eq_zero, sub_zero] at hd
  unfold boundaryDist setDist
  refine (MetricGeometry.setEDist_le_edist (A := d.pt '' q.set) (B := d.pt '' nbhdFrontier q.set q.side)
    (x := d.pt p) (y := d.pt w) ⟨p, hp, rfl⟩ ⟨w, hw, rfl⟩).trans ?_
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans hd.le)

/-- the parent of the root square has positive boundary distance -/
lemma boundaryDist_root_pos (d : ContMetric) :
    0 < boundaryDist d (DSq.mk 0 0 0).parentSet (2 * (DSq.mk 0 0 0).side) := by
  set P := (DSq.mk 0 0 0).parentSet with hP
  set r := 2 * (DSq.mk 0 0 0).side with hr
  have hr0 : 0 < r := by have := (DSq.mk 0 0 0).side_pos; linarith
  have hPc : IsCompact P := DSq.isCompact_parentSet _
  have hFc : IsCompact (nbhdFrontier P r) :=
    (hPc.cthickening (r := r)).of_isClosed_subset isClosed_frontier
      (fun x hx => closure_thickening_subset_cthickening r P hx.1)
  have hdisj : Disjoint P (nbhdFrontier P r) := by
    rw [Set.disjoint_left]
    intro x hx hxF
    unfold nbhdFrontier at hxF
    rw [frontier, isOpen_thickening.interior_eq] at hxF
    exact hxF.2 (self_subset_thickening hr0 _ hx)
  unfold boundaryDist setDist
  by_cases hne : (nbhdFrontier P r).Nonempty
  · have hPne : P.Nonempty := ⟨(0 : ℂ), by
      rw [hP, DSq.mem_parentSet]; simp [DSq.side]⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := MetricGeometry.IsCompact.exists_setEDist_eq_edist
      (hPc.image d.continuous_pt) (hFc.image d.continuous_pt) (hPne.image _) (hne.image _)
    rw [hxy]
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    refine edist_pos.2 fun h => ?_
    have : u = v := h
    exact Set.disjoint_left.1 hdisj hu (this ▸ hv)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Set.image_empty, MetricGeometry.setEDist_empty_right]
    exact ENNReal.zero_lt_top

/-- **Covering** (`def:Rm#covering`): for `m` large the squares of `ℛ_m` cover `[0,1]²`. -/
theorem tilingOf_covers (d : ContMetric) :
    ∃ m₁ : ℕ, ∀ m ≥ m₁, unitSq ⊆ ⋃ q ∈ tilingOf d m, q.set := by
  set c := boundaryDist d (DSq.mk 0 0 0).parentSet (2 * (DSq.mk 0 0 0).side) with hc
  have hc0 := boundaryDist_root_pos d
  have ht : Tendsto (fun m : ℕ => ENNReal.ofReal ((2⁻¹ : ℝ) ^ m)) atTop (𝓝 0) := by
    have := (ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num))
    have h : Tendsto (fun m : ℕ => ENNReal.ofReal ((2⁻¹ : ℝ) ^ m)) atTop
        (𝓝 (ENNReal.ofReal 0)) := this
    rwa [ENNReal.ofReal_zero] at h
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hc0))
  refine ⟨m₁, fun m hm z hz => ?_⟩
  have hmc := hm₁ m hm
  obtain ⟨N, hN⟩ := boundaryDist_small d (by positivity : (0 : ℝ) < (2⁻¹ : ℝ) ^ m)
  have hex : ∃ n : ℕ, ∃ q ∈ dyadicIdx n, z ∈ q.set ∧
      boundaryDist d q.set q.side ≤ ENNReal.ofReal ((2⁻¹ : ℝ) ^ m) := by
    obtain ⟨q, hq, hzq⟩ := exists_mem_dyadicIdx hz N
    rw [mem_dyadicIdx] at hq
    exact ⟨N, q, mem_dyadicIdx.2 hq, hzq, hN q hq.2 (le_of_eq hq.1.symm)⟩
  classical
  obtain ⟨q, hq, hzq, hbd⟩ := Nat.find_spec hex
  have hmin : ∀ k < Nat.find hex, ¬ ∃ q ∈ dyadicIdx k, z ∈ q.set ∧
      boundaryDist d q.set q.side ≤ ENNReal.ofReal ((2⁻¹ : ℝ) ^ m) := fun k hk => Nat.find_min hex hk
  rw [mem_dyadicIdx] at hq
  refine mem_iUnion₂.2 ⟨q, ⟨hq.2, hbd, ?_⟩, hzq⟩
  obtain ⟨hqn, hin⟩ := hq
  rcases Nat.eq_zero_or_pos q.n with h0 | hpos
  · have : q = DSq.mk 0 0 0 := by
      obtain ⟨a, b, c', e⟩ := hin
      rw [h0] at b e
      simp at b e
      exact DSq.ext h0 (by show q.i = 0; omega) (by show q.j = 0; omega)
    rw [this]; exact hmc
  · obtain ⟨k, hk⟩ : ∃ k, q.n = k + 1 := ⟨q.n - 1, by omega⟩
    set q' : DSq := ⟨k, q.i / 2, q.j / 2⟩ with hq'
    have hside : 2 * q.side = q'.side := by
      simp only [DSq.side, hq', hk]; rw [pow_succ]; ring
    have hpar : q.parentSet = q'.set := by
      simp only [DSq.parentSet, DSq.set, hq', hside]
    have hq'in : q' ∈ dyadicIdx k := by
      rw [mem_dyadicIdx]
      refine ⟨rfl, ?_⟩
      obtain ⟨a, b, c', e⟩ := hin
      rw [hk] at b e
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [hq'] <;> rw [pow_succ] at * <;> omega
    have := hmin k (by omega)
    push Not at this
    have h2 := this q' hq'in (q.set_subset_parentSet hzq |> fun h => by rwa [hpar] at h)
    rw [hpar, ← hside] at *
    exact h2
end LQGMetricKPZ.Internal
