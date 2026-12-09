import LQGMetricKPZ.Internal.Tiling.Basic

/-!
# Lemma 4.2 (deterministic) and the boundary-distance step

* `setDist_compl_eq_nbhdFrontier` (`lem:4.2#boundary-distance`, S2 G8): for a length metric `d`,
  `d(A, ℂ ∖ V) = d(A, ∂V)` for `A ⊆ V` open.
* `lem_4_2` (**Lemma 4.2**, tex:L1190–L1197): if `S ∈ ℛ_m` and `A ⊆ ℂ` has `d`-diameter at most
  `2⁻ᵐ` and meets `S`, then `A ⊆ B_{4|S|}(S)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal

open LQGMetric LQGMetric.Blueprint Set Metric Complex
open scoped ENNReal

/-- `lem:4.2#boundary-distance`: for a length metric, the distance from `A ⊆ V` to the complement
of the open set `V` equals the distance to its frontier. -/
theorem setDist_compl_eq_frontier {d : ContMetric} (hd : d.IsLength) {V A : Set ℂ}
    (hV : IsOpen V) (hA : A ⊆ V) : setDist d A Vᶜ = setDist d A (frontier V) := by
  unfold setDist MetricGeometry.setEDist
  refine iInf_congr fun x => iInf_congr fun hx => ?_
  obtain ⟨u, hu, rfl⟩ := hx
  have hcompl : d.pt '' Vᶜ = (d.pt '' V)ᶜ := d.ptHomeomorph.image_compl V
  have hfr : d.pt '' frontier V = frontier (d.pt '' V) := d.ptHomeomorph.image_frontier V
  rw [hcompl, hfr]
  exact MetricGeometry.infEDist_compl_eq_infEDist_frontier hd (d.isOpen_image_pt hV)
    ⟨u, hA hu, rfl⟩

/-- Every point of the parent lies within `2|S|` of `S` -/
lemma DSq.exists_near_parent (q : DSq) {y : ℂ} (hy : y ∈ q.parentSet) :
    ∃ p ∈ q.set, ‖y - p‖ ≤ 2 * q.side := by
  have key : ∀ (a s lo hi y : ℝ), 0 < s → lo ≤ a → a + s ≤ hi → hi - lo = 2 * s → lo ≤ y → y ≤ hi →
      ∃ p, a ≤ p ∧ p ≤ a + s ∧ |y - p| ≤ s := by
    intro a s lo hi y hs h1 h2 h3 h4 h5
    refine ⟨max a (min (a + s) y), le_max_left _ _, max_le (by linarith) (min_le_left _ _), ?_⟩
    rw [abs_le]
    rcases le_total y a with h | h
    · have : min (a + s) y = y := min_eq_right (by linarith)
      rw [this, max_eq_left h]; constructor <;> linarith
    · rcases le_total y (a + s) with h' | h'
      · rw [min_eq_right h', max_eq_right h]; constructor <;> linarith
      · rw [min_eq_left h', max_eq_right (by linarith)]; constructor <;> linarith
  rw [DSq.mem_parentSet] at hy
  obtain ⟨hy1, hy2, hy3, hy4⟩ := hy
  obtain ⟨h1, h2⟩ := DSq.two_mul_ediv_le q.i
  obtain ⟨h3, h4⟩ := DSq.two_mul_ediv_le q.j
  have h1' : (2 : ℝ) * ((q.i / 2 : ℤ) : ℝ) ≤ q.i := by exact_mod_cast h1
  have h2' : (q.i : ℝ) ≤ 2 * ((q.i / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast h2
  have h3' : (2 : ℝ) * ((q.j / 2 : ℤ) : ℝ) ≤ q.j := by exact_mod_cast h3
  have h4' : (q.j : ℝ) ≤ 2 * ((q.j / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast h4
  have hs := q.side_pos
  obtain ⟨p1, a1, a2, a3⟩ := key (q.i * q.side) q.side (((q.i / 2 : ℤ) : ℝ) * (2 * q.side))
    ((((q.i / 2 : ℤ) : ℝ) + 1) * (2 * q.side)) y.re hs (by nlinarith) (by nlinarith) (by ring)
    hy1 hy2
  obtain ⟨p2, b1, b2, b3⟩ := key (q.j * q.side) q.side (((q.j / 2 : ℤ) : ℝ) * (2 * q.side))
    ((((q.j / 2 : ℤ) : ℝ) + 1) * (2 * q.side)) y.im hs (by nlinarith) (by nlinarith) (by ring)
    hy3 hy4
  refine ⟨⟨p1, p2⟩, ?_, ?_⟩
  · rw [DSq.mem_set]; exact ⟨a1, by linarith, b1, by linarith⟩
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.sub_re, Complex.sub_im]
    linarith

lemma thickening_parent_subset (q : DSq) :
    thickening (2 * q.side) q.parentSet ⊆ thickening (4 * q.side) q.set := by
  intro x hx
  rw [mem_thickening_iff] at hx ⊢
  obtain ⟨y, hy, hxy⟩ := hx
  obtain ⟨p, hp, hyp⟩ := q.exists_near_parent hy
  refine ⟨p, hp, ?_⟩
  rw [dist_eq_norm] at hxy ⊢
  calc ‖x - p‖ = ‖(x - y) + (y - p)‖ := by ring_nf
    _ ≤ ‖x - y‖ + ‖y - p‖ := norm_add_le _ _
    _ < 4 * q.side := by linarith

/-- **Lemma 4.2** (tex:L1190–L1197). -/
theorem lem_4_2 {d : ContMetric} (hd : d.IsLength) {m : ℕ} {q : DSq} (hq : q ∈ tilingOf d m)
    {A : Set ℂ} (hA : ∀ u ∈ A, ∀ v ∈ A, d.1 (u, v) ≤ (2⁻¹ : ℝ) ^ m)
    (hne : (A ∩ q.set).Nonempty) : A ⊆ thickening (4 * q.side) q.set := by
  obtain ⟨u, huA, huS⟩ := hne
  intro v hv
  by_contra hvn
  have hs2 : 0 < 2 * q.side := by linarith [q.side_pos]
  have hvV : v ∈ (thickening (2 * q.side) q.parentSet)ᶜ := fun h => hvn (thickening_parent_subset q h)
  have hsub : q.parentSet ⊆ thickening (2 * q.side) q.parentSet := self_subset_thickening hs2 _
  have huP : u ∈ q.parentSet := q.set_subset_parentSet huS
  have h1 := hq.2.2
  unfold boundaryDist nbhdFrontier at h1
  rw [← setDist_compl_eq_frontier hd isOpen_thickening hsub] at h1
  have h2 : setDist d q.parentSet (thickening (2 * q.side) q.parentSet)ᶜ ≤
      ENNReal.ofReal (d.1 (u, v)) := by
    unfold setDist
    refine (MetricGeometry.setEDist_le_edist (A := d.pt '' q.parentSet)
      (B := d.pt '' (thickening (2 * q.side) q.parentSet)ᶜ) (x := d.pt u) (y := d.pt v)
      ⟨u, huP, rfl⟩ ⟨v, hvV, rfl⟩).trans_eq ?_
    rw [edist_dist]; rfl
  exact absurd (h1.trans_le (h2.trans (ENNReal.ofReal_le_ofReal (hA u huA v hv)))) (lt_irrefl _)

end LQGMetricKPZ.Internal
