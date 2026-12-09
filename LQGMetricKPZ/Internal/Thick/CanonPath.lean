import Mathlib.Topology.DenseEmbedding
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Analysis.Complex.Basic

/-!
# Packet T3b: the canonical path space of circle-average versions

The paths are the real functions on the countable set `CIdx` of rational parameters
`(ε, z)`, `ε > 0`, `z ∈ ℚ + iℚ`.  `CPath x` says that `x` is the restriction of a function that is
continuous on `(0, ∞) × ℂ`; it is a measurable subset of the path space (a countable family of
uniform-continuity conditions on boxes).  For `x` with `CPath x` the continuous extension is
`cext x`; `canonH ε z x` is the extension evaluated at `(ε, z)` (and `0` off `CPath`), a function
that is jointly continuous in `(ε, z)` on `(0, ∞) × ℂ` for **every** path `x`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory Metric

namespace LQGMetricKPZ.Internal

/-- the parameter space `(0, ∞) × ℂ` as a type -/
abbrev CUPos : Type := ↥((Ioi (0 : ℝ)) ×ˢ (univ : Set ℂ))

/-- rational parameters -/
def CRat : Set CUPos :=
  {b | b.1.1 ∈ range ((↑) : ℚ → ℝ) ∧ b.1.2.re ∈ range ((↑) : ℚ → ℝ) ∧
    b.1.2.im ∈ range ((↑) : ℚ → ℝ)}

/-- the countable index set of the canonical path space -/
abbrev CIdx : Type := ↥CRat

/-- the parameter `(ε, z)` of an index, as a point of `ℝ × ℂ` -/
def cpt (t : CIdx) : ℝ × ℂ := t.1.1

lemma cpt_fst_pos (t : CIdx) : 0 < (cpt t).1 := t.1.2.1

lemma dense_cRat : Dense CRat := by
  have h1 : Dense (range ((↑) : ℚ → ℝ)) := Rat.isDenseEmbedding_coe_real.dense
  have h2 : Dense {z : ℂ | z.re ∈ range ((↑) : ℚ → ℝ) ∧ z.im ∈ range ((↑) : ℚ → ℝ)} :=
    (h1.prod h1).preimage Complex.equivRealProdCLM.toHomeomorph.isOpenMap
  have h3 : Dense (range ((↑) : ℚ → ℝ) ×ˢ
      {z : ℂ | z.re ∈ range ((↑) : ℚ → ℝ) ∧ z.im ∈ range ((↑) : ℚ → ℝ)}) := h1.prod h2
  have hU : IsOpen ((Ioi (0 : ℝ)) ×ˢ (univ : Set ℂ)) := isOpen_Ioi.prod isOpen_univ
  have h4 := h3.preimage hU.isOpenMap_subtype_val
  exact h4

instance : Countable CIdx := by
  classical
  let f : CIdx → ℚ × ℚ × ℚ := fun t =>
    (Classical.choose t.2.1, Classical.choose t.2.2.1, Classical.choose t.2.2.2)
  refine Function.Injective.countable (f := f) fun t t' h => ?_
  simp only [f, Prod.mk.injEq] at h
  have e1 := Classical.choose_spec t.2.1
  have e2 := Classical.choose_spec t.2.2.1
  have e3 := Classical.choose_spec t.2.2.2
  have e1' := Classical.choose_spec t'.2.1
  have e2' := Classical.choose_spec t'.2.2.1
  have e3' := Classical.choose_spec t'.2.2.2
  rw [h.1] at e1
  rw [h.2.1] at e2
  rw [h.2.2] at e3
  refine Subtype.ext (Subtype.ext (Prod.ext (e1.symm.trans e1') (Complex.ext (e2.symm.trans e2')
    (e3.symm.trans e3'))))

/-- boxes exhausting the parameter space -/
def cBox (N : ℕ) : Set (ℝ × ℂ) :=
  Icc (1 / ((N : ℝ) + 1)) ((N : ℝ) + 1) ×ˢ closedBall (0 : ℂ) ((N : ℝ) + 1)

lemma isCompact_cBox (N : ℕ) : IsCompact (cBox N) :=
  isCompact_Icc.prod (isCompact_closedBall _ _)

lemma cBox_subset (N : ℕ) : cBox N ⊆ (Ioi (0 : ℝ)) ×ˢ (univ : Set ℂ) := by
  intro p hp
  exact ⟨lt_of_lt_of_le (by positivity) hp.1.1, mem_univ _⟩

lemma exists_cBox_ball (p : ℝ × ℂ) (hp : 0 < p.1) :
    ∃ N : ℕ, ∃ r : ℝ, 0 < r ∧ ball p r ⊆ cBox N := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max (2 / p.1) (max (p.1 + 1) (‖p.2‖ + 1)))
  refine ⟨N, min (p.1 / 2) 1, lt_min (by positivity) one_pos, fun q hq => ?_⟩
  rw [mem_ball, Prod.dist_eq] at hq
  have hq1 : dist q.1 p.1 < min (p.1 / 2) 1 := (le_max_left _ _).trans_lt hq
  have hq2 : dist q.2 p.2 < min (p.1 / 2) 1 := (le_max_right _ _).trans_lt hq
  rw [Real.dist_eq, abs_lt] at hq1
  rw [dist_eq_norm] at hq2
  have m1 := min_le_left (p.1 / 2) 1
  have m2 := min_le_right (p.1 / 2) 1
  have hN1 : 2 / p.1 ≤ N := (le_max_left _ _).trans hN
  have hN2 : p.1 + 1 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN3 : ‖p.2‖ + 1 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have : 1 / ((N : ℝ) + 1) ≤ p.1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have := (div_le_iff₀ hp).1 hN1
      nlinarith
    linarith [hq1.1]
  · linarith [hq1.2]
  · rw [mem_closedBall, dist_zero_right]
    have : ‖q.2‖ ≤ ‖q.2 - p.2‖ + ‖p.2‖ := by
      have := norm_add_le (q.2 - p.2) p.2
      simpa using this
    linarith

/-- paths that are restrictions of functions continuous on `(0, ∞) × ℂ` (uniform continuity on
every box, for the rational parameters in the box) -/
def CPath (x : CIdx → ℝ) : Prop :=
  ∀ N : ℕ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t t' : CIdx, cpt t ∈ cBox N → cpt t' ∈ cBox N →
    dist (cpt t) (cpt t') < δ → |x t - x t'| < ε

/-- the countable form of `CPath` -/
def CPathN (x : CIdx → ℝ) : Prop :=
  ∀ N k : ℕ, ∃ m : ℕ, ∀ t t' : CIdx, cpt t ∈ cBox N → cpt t' ∈ cBox N →
    dist (cpt t) (cpt t') < 1 / ((m : ℝ) + 1) → |x t - x t'| ≤ 1 / ((k : ℝ) + 1)

lemma cpath_iff (x : CIdx → ℝ) : CPath x ↔ CPathN x := by
  constructor
  · intro hx N k
    obtain ⟨δ, hδ, h⟩ := hx N (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    exact ⟨m, fun t t' ht ht' hd => (h t t' ht ht' (hd.trans hm)).le⟩
  · intro hx N ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨m, hm⟩ := hx N k
    exact ⟨1 / ((m : ℝ) + 1), by positivity, fun t t' ht ht' hd => (hm t t' ht ht' hd).trans_lt hk⟩

lemma measurableSet_cpath : MeasurableSet {x : CIdx → ℝ | CPath x} := by
  have : {x : CIdx → ℝ | CPath x} = ⋂ N : ℕ, ⋂ k : ℕ, ⋃ m : ℕ, ⋂ t : CIdx, ⋂ t' : CIdx,
      ⋂ (_ : cpt t ∈ cBox N ∧ cpt t' ∈ cBox N ∧ dist (cpt t) (cpt t') < 1 / ((m : ℝ) + 1)),
        {x : CIdx → ℝ | |x t - x t'| ≤ 1 / ((k : ℝ) + 1)} := by
    ext x
    simp only [mem_ofPred_eq, cpath_iff, CPathN, mem_iInter, mem_iUnion, and_imp]
  rw [this]
  refine MeasurableSet.iInter fun N => MeasurableSet.iInter fun k => MeasurableSet.iUnion fun m =>
    MeasurableSet.iInter fun t => MeasurableSet.iInter fun t' => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_le (((measurable_pi_apply (X := fun _ : CIdx => ℝ) t).sub (measurable_pi_apply t')).norm)
    measurable_const

/-- the continuous functions restrict to paths -/
lemma cpath_of_continuousOn {g : ℝ × ℂ → ℝ} (hg : ContinuousOn g ((Ioi (0 : ℝ)) ×ˢ (univ : Set ℂ))) :
    CPath (fun t => g (cpt t)) := by
  intro N ε hε
  have hu := (isCompact_cBox N).uniformContinuousOn_of_continuous (hg.mono (cBox_subset N))
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 hu ε hε
  exact ⟨δ, hδ, fun t t' ht ht' hd => by simpa [Real.dist_eq] using h _ ht _ ht' hd⟩

lemma CPath.add {x y : CIdx → ℝ} (hx : CPath x) (hy : CPath y) : CPath (x + y) := by
  intro N ε hε
  obtain ⟨δ₁, h₁, H₁⟩ := hx N (ε / 2) (by positivity)
  obtain ⟨δ₂, h₂, H₂⟩ := hy N (ε / 2) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min h₁ h₂, fun t t' ht ht' hd => ?_⟩
  have a1 := H₁ t t' ht ht' (hd.trans_le (min_le_left _ _))
  have a2 := H₂ t t' ht ht' (hd.trans_le (min_le_right _ _))
  simp only [Pi.add_apply]
  calc |x t + y t - (x t' + y t')| = |(x t - x t') + (y t - y t')| := by ring_nf
    _ ≤ |x t - x t'| + |y t - y t'| := abs_add_le _ _
    _ < ε := by linarith

lemma CPath.neg {x : CIdx → ℝ} (hx : CPath x) : CPath (-x) := by
  intro N ε hε
  obtain ⟨δ, h, H⟩ := hx N ε hε
  refine ⟨δ, h, fun t t' ht ht' hd => ?_⟩
  have := H t t' ht ht' hd
  simp only [Pi.neg_apply]
  rw [neg_sub_neg]; rwa [abs_sub_comm]

lemma CPath.continuous {x : CIdx → ℝ} (hx : CPath x) : Continuous x := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  obtain ⟨N, r, hr, hball⟩ := exists_cBox_ball (cpt t) (cpt_fst_pos t)
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := hx N ε hε
  refine ⟨min δ r, lt_min hδ hr, fun t' ht' => ?_⟩
  have hd : dist (cpt t') (cpt t) < min δ r := ht'
  rw [Real.dist_eq]
  exact H t' t (hball (mem_ball.2 (hd.trans_le (min_le_right _ _)))) (hball (mem_ball_self hr))
    (hd.trans_le (min_le_left _ _))

/-- a path restricted from a continuous function converges along the rational parameters -/
lemma CPath.tendsto {x : CIdx → ℝ} (hx : CPath x) (b : CUPos) :
    ∃ c, Tendsto x (comap ((↑) : CRat → CUPos) (𝓝 b)) (𝓝 c) := by
  have hne : NeBot (comap ((↑) : CRat → CUPos) (𝓝 b)) := dense_cRat.comap_val_nhds_neBot b
  obtain ⟨N, r, hr, hball⟩ := exists_cBox_ball b.1 b.2.1
  have hcau : Cauchy (map x (comap ((↑) : CRat → CUPos) (𝓝 b))) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨δ, hδ, H⟩ := hx N ε hε
    set ρ : ℝ := min (δ / 2) r with hρ
    have hρpos : 0 < ρ := lt_min (by positivity) hr
    refine ⟨x '' (((↑) : CRat → CUPos) ⁻¹' ball b ρ), image_mem_map
      (preimage_mem_comap (ball_mem_nhds b hρpos)), ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩
    have h1 : dist a.1 b < ρ := ha
    have h2 : dist a'.1 b < ρ := ha'
    have e1 : dist (cpt a) b.1 < ρ := h1
    have e2 : dist (cpt a') b.1 < ρ := h2
    rw [Real.dist_eq]
    refine H a a' (hball (mem_ball.2 (e1.trans_le (min_le_right _ _))))
      (hball (mem_ball.2 (e2.trans_le (min_le_right _ _)))) ?_
    calc dist (cpt a) (cpt a') ≤ dist (cpt a) b.1 + dist b.1 (cpt a') := dist_triangle _ _ _
      _ < ρ + ρ := by rw [dist_comm b.1]; linarith
      _ ≤ δ := by have := min_le_left (δ / 2) r; linarith
  obtain ⟨c, hc⟩ := cauchy_iff_exists_le_nhds.1 hcau
  exact ⟨c, hc⟩

/-- the continuous extension of a path (junk off `CPath`) -/
def cext (x : CIdx → ℝ) : CUPos → ℝ := dense_cRat.extend x

lemma CPath.continuous_cext {x : CIdx → ℝ} (hx : CPath x) : Continuous (cext x) :=
  dense_cRat.continuous_extend hx.tendsto

lemma CPath.cext_apply {x : CIdx → ℝ} (hx : CPath x) (t : CIdx) : cext x t.1 = x t :=
  dense_cRat.extend_eq hx.continuous t

lemma cext_eq_of_continuous {x : CIdx → ℝ} {g : CUPos → ℝ} (hg : Continuous g)
    (hgx : ∀ t : CIdx, g t.1 = x t) : cext x = g :=
  dense_cRat.extend_unique hgx hg

open Classical in
/-- **The canonical version.** `canonH ε z x` is the continuous extension of the path `x` evaluated
at `(ε, z)` (zero if `x` is not a continuous path or `ε ≤ 0`). -/
def canonH (ε : ℝ) (z : ℂ) (x : CIdx → ℝ) : ℝ :=
  if _ : CPath x then (if h : 0 < ε then cext x ⟨(ε, z), ⟨h, mem_univ _⟩⟩ else 0) else 0

lemma canonH_of_cpath {x : CIdx → ℝ} (hx : CPath x) {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    canonH ε z x = cext x ⟨(ε, z), ⟨hε, mem_univ _⟩⟩ := by
  simp [canonH, hx, hε]

lemma canonH_of_not_cpath {x : CIdx → ℝ} (hx : ¬ CPath x) (ε : ℝ) (z : ℂ) :
    canonH ε z x = 0 := by
  simp [canonH, hx]

lemma continuousOn_canonH (x : CIdx → ℝ) :
    ContinuousOn (fun p : ℝ × ℂ => canonH p.1 p.2 x) ((Ioi (0 : ℝ)) ×ˢ (univ : Set ℂ)) := by
  by_cases hx : CPath x
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (((Ioi (0 : ℝ)) ×ˢ (univ : Set ℂ)).domRestrict fun p : ℝ × ℂ => canonH p.1 p.2 x) =
        cext x := by
      funext b
      simp only [domRestrict_apply]
      rw [canonH_of_cpath hx b.2.1]
    rw [this]
    exact hx.continuous_cext
  · have : (fun p : ℝ × ℂ => canonH p.1 p.2 x) = fun _ => 0 := by
      funext p; exact canonH_of_not_cpath hx _ _
    rw [this]; exact continuousOn_const

lemma canonH_cpt {x : CIdx → ℝ} (hx : CPath x) (t : CIdx) :
    canonH (cpt t).1 (cpt t).2 x = x t := by
  rw [canonH_of_cpath hx (cpt_fst_pos t)]
  exact hx.cext_apply t

/-- A path obtained by restricting a function continuous on `(0, ∞) × ℂ` is a continuous path whose
canonical version is that function. -/
lemma canonH_of_continuousOn {x : CIdx → ℝ} {g : ℝ × ℂ → ℝ}
    (hg : ContinuousOn g ((Ioi (0 : ℝ)) ×ˢ (univ : Set ℂ))) (hgx : ∀ t : CIdx, g (cpt t) = x t) :
    CPath x ∧ ∀ ε : ℝ, 0 < ε → ∀ z : ℂ, canonH ε z x = g (ε, z) := by
  have hx : x = fun t => g (cpt t) := funext fun t => (hgx t).symm
  have hxp : CPath x := hx ▸ cpath_of_continuousOn hg
  refine ⟨hxp, fun ε hε z => ?_⟩
  rw [canonH_of_cpath hxp hε]
  have hc : Continuous (fun b : CUPos => g b.1) :=
    continuousOn_iff_continuous_domRestrict.1 hg
  rw [cext_eq_of_continuous hc hgx]

end LQGMetricKPZ.Internal
