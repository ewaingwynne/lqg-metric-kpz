import LQGMetricKPZ.Internal.Thick.BMEvents
import LQGMetricKPZ.Internal.Thick.CovZero

/-!
# Packet T1b: joint independence of events over separated annuli

For a version `H` of the circle averages of a whole-plane GFF, events of the form
`annEv H c b J f g = {ω | ∀ ε ∈ J, |H ε c ω - H b c ω - f ε| ≤ g ε}` (the increment of the circle
averages around the centre `c` between the radius `ε ∈ J ⊆ [a, b]` and `b`) are jointly
independent as soon as the radius ranges are pairwise separated (`AnnSep`):
`annEv_prod` is the product formula `P (⋂ k ∈ I, annEv k) = ∏ k ∈ I, P (annEv k)`.
Combines `isGaussianProcess` of the increments, `covariance_cInc`, `incCov_annuli_zero`,
`gauss_blocks_meas_biInter`, and continuity in the radius (rational radii suffice).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open LQGMetric

namespace LQGMetricKPZ.Internal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC} {H : ℝ → ℂ → Ω → ℝ}

/-- The annulus event: `|H ε c - H b c - f ε| ≤ g ε` for all radii `ε ∈ J`. -/
def annEv (H : ℝ → ℂ → Ω → ℝ) (c : ℂ) (b : ℝ) (J : Set ℝ) (f g : ℝ → ℝ) : Set Ω :=
  {ω | ∀ ε ∈ J, |H ε c ω - H b c ω - f ε| ≤ g ε}

/-- Separation of two radius ranges `[a₁, b₁]` around `c₁` and `[a₂, b₂]` around `c₂`:
one nested in the inner disc of the other, or the outer discs disjoint. -/
def AnnSep (c₁ : ℂ) (a₁ b₁ : ℝ) (c₂ : ℂ) (a₂ b₂ : ℝ) : Prop :=
  ‖c₁ - c₂‖ + b₁ ≤ a₂ ∨ ‖c₂ - c₁‖ + b₂ ≤ a₁ ∨ b₁ + b₂ ≤ ‖c₁ - c₂‖

/-- the radius attached to a rational `q`: `q` itself if it lies in `J`, otherwise `b` -/
def blkRad (J : Set ℝ) (b : ℝ) (q : ℚ) : ℝ := by
  classical exact if (q : ℝ) ∈ J then (q : ℝ) else b

lemma blkRad_of_mem {J : Set ℝ} {b : ℝ} {q : ℚ} (hq : (q : ℝ) ∈ J) : blkRad J b q = q := by
  simp [blkRad, hq]

lemma blkRad_of_notMem {J : Set ℝ} {b : ℝ} {q : ℚ} (hq : (q : ℝ) ∉ J) : blkRad J b q = b := by
  simp [blkRad, hq]

lemma blkRad_mem {J : Set ℝ} {a b : ℝ} (hab : a ≤ b) (hJ : J ⊆ Icc a b) (q : ℚ) :
    a ≤ blkRad J b q ∧ blkRad J b q ≤ b := by
  by_cases hq : (q : ℝ) ∈ J
  · rw [blkRad_of_mem hq]; exact hJ hq
  · rw [blkRad_of_notMem hq]; exact ⟨hab, le_rfl⟩

lemma blkRad_pos {J : Set ℝ} {b : ℝ} (hb : 0 < b) (hJ : J ⊆ Ioi 0) (q : ℚ) :
    0 < blkRad J b q := by
  by_cases hq : (q : ℝ) ∈ J
  · rw [blkRad_of_mem hq]; exact hJ hq
  · rw [blkRad_of_notMem hq]; exact hb

/-- Covariance of two increments with separated radius ranges vanishes. -/
lemma cov_ann_zero (hh : IsWholePlaneGFF h P) (hH : DFGPS.IsCircleAvgVersion h P H)
    {c₁ c₂ : ℂ} {a₁ b₁ a₂ b₂ r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (h₁ : a₁ ≤ r₁) (h₁' : r₁ ≤ b₁) (h₂ : a₂ ≤ r₂) (h₂' : r₂ ≤ b₂)
    (hsep : AnnSep c₁ a₁ b₁ c₂ a₂ b₂) :
    cov[fun ω => H r₁ c₁ ω - H b₁ c₁ ω, fun ω => H r₂ c₂ ω - H b₂ c₂ ω; P] = 0 := by
  have key : ∀ {c₁ c₂ : ℂ} {a₂ b₁ b₂ r₁ r₂ : ℝ}, 0 < r₁ → 0 < r₂ → 0 < b₁ → 0 < b₂ →
      r₁ ≤ b₁ → a₂ ≤ r₂ → r₂ ≤ b₂ → (‖c₁ - c₂‖ + b₁ ≤ a₂ ∨ b₁ + b₂ ≤ ‖c₁ - c₂‖) →
      cov[fun ω => H r₁ c₁ ω - H b₁ c₁ ω, fun ω => H r₂ c₂ ω - H b₂ c₂ ω; P] = 0 := by
    intro c₁ c₂ a₂ b₁ b₂ r₁ r₂ hr₁ hr₂ hb₁ hb₂ h₁' h₂ h₂' hs
    rw [CircleAvg.covariance_congr_ae (hH.sub_ae_eq hr₁ hb₁ c₁ c₁) (hH.sub_ae_eq hr₂ hb₂ c₂ c₂),
      CircleAvg.covariance_cInc hh hr₁ hb₁ hr₂ hb₂]
    refine incCov_annuli_zero hr₁ hb₁ hr₂ hb₂ ?_
    rcases hs with hs | hs
    · left
      rw [max_eq_right h₁']
      exact hs.trans (le_min h₂ (h₂.trans h₂'))
    · right
      rw [max_eq_right h₁', max_eq_right h₂']
      linarith
  rcases hsep with hs | hs | hs
  · exact key hr₁ hr₂ hb₁ hb₂ h₁' h₂ h₂' (Or.inl hs)
  · rw [covariance_comm]
    refine key hr₂ hr₁ hb₂ hb₁ h₂' h₁ h₁' (Or.inl hs)
  · exact key hr₁ hr₂ hb₁ hb₂ h₁' h₂ h₂' (Or.inr hs)

/-- Radii in `J ⊆ (0, ∞)` which are in the closure of the rational ones in `J`. -/
def RatClosed (J : Set ℝ) : Prop :=
  J ⊆ Ioi 0 ∧ J ⊆ closure {t | t ∈ J ∧ ∃ q : ℚ, (q : ℝ) = t}

lemma ratClosed_Icc {a b : ℝ} (ha : 0 < a) (hab : a < b) : RatClosed (Icc a b) :=
  ⟨fun _ ht => ha.trans_le ht.1, (ratDense_Icc ha.le hab).2⟩

lemma ratClosed_Ioc {b : ℝ} (hb : 0 < b) : RatClosed (Ioc 0 b) := by
  refine ⟨fun t ht => ht.1, ?_⟩
  have h1 : Ioo 0 b ⊆ closure (Ioo 0 b ∩ range ((↑) : ℚ → ℝ)) :=
    Dense.open_subset_closure_inter Rat.isDenseEmbedding_coe_real.dense isOpen_Ioo
  have h2 : closure (Ioo 0 b) ⊆ closure {t : ℝ | t ∈ Ioc 0 b ∧ ∃ q : ℚ, (q : ℝ) = t} :=
    closure_minimal (h1.trans (closure_mono fun _ ⟨ht, q, hq⟩ => ⟨⟨ht.1, ht.2.le⟩, q, hq⟩))
      isClosed_closure
  rw [closure_Ioo hb.ne] at h2
  intro t ht
  exact h2 ⟨ht.1.le, ht.2⟩

/-- For versions continuous in the radius, the annulus event only depends on rational radii. -/
lemma annEv_eq_rat (hH : DFGPS.IsCircleAvgVersion h P H) {c : ℂ} {b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
    (hJ : RatClosed J) (hf : ContinuousOn f (Ioi 0)) (hg : ContinuousOn g (Ioi 0)) :
    annEv H c b J f g = {ω | (fun q : ℚ => H (blkRad J b q) c ω - H b c ω) ∈ ratSet J f g} := by
  ext ω
  simp only [annEv, ratSet, mem_ofPred_eq]
  constructor
  · intro hω q hq
    rw [blkRad_of_mem hq]
    exact hω _ hq
  · intro hω ε hε
    set S : Set ℝ := {t | t ∈ J ∧ ∃ q : ℚ, (q : ℝ) = t} with hS
    have hHc : ContinuousOn (fun t : ℝ => H t c ω) (Ioi 0) := by
      have := (hH.cont ω).comp (continuousOn_id.prodMk (continuousOn_const (c := c)))
        (s := Ioi 0) (fun t ht => ⟨ht, mem_univ _⟩)
      exact this
    have hεpos : ε ∈ Ioi (0 : ℝ) := hJ.1 hε
    have hSsub : S ⊆ Ioi 0 := fun t ht => hJ.1 ht.1
    have c1 : ContinuousWithinAt (fun t => |H t c ω - H b c ω - f t|) S ε :=
      ((((hHc ε hεpos).sub continuousWithinAt_const).sub (hf ε hεpos)).abs).mono hSsub
    have c2 : ContinuousWithinAt g S ε := (hg ε hεpos).mono hSsub
    refine c1.closure_le (hJ.2 hε) c2 ?_
    rintro t ⟨htJ, q, rfl⟩
    have := hω q htJ
    rwa [blkRad_of_mem htJ] at this

/-- **Joint independence of annulus events** (`hmp10:lem3.3#annulus-indep`): events attached to
pairwise separated radius ranges (possibly around different centres) have the product law. -/
theorem annEv_prod (hh : IsWholePlaneGFF h P) (hH : DFGPS.IsCircleAvgVersion h P H)
    {κ : Type*} (I : Finset κ) (c : κ → ℂ) (a b : κ → ℝ) (J : κ → Set ℝ) (f g : κ → ℝ → ℝ)
    (hb : ∀ k ∈ I, 0 < b k) (hab : ∀ k ∈ I, a k ≤ b k) (hJab : ∀ k ∈ I, J k ⊆ Icc (a k) (b k))
    (hJ : ∀ k ∈ I, RatClosed (J k)) (hf : ∀ k ∈ I, ContinuousOn (f k) (Ioi 0))
    (hg : ∀ k ∈ I, ContinuousOn (g k) (Ioi 0))
    (hsep : ∀ k ∈ I, ∀ k' ∈ I, k ≠ k' → AnnSep (c k) (a k) (b k) (c k') (a k') (b k')) :
    P (⋂ k ∈ I, annEv H (c k) (b k) (J k) (f k) (g k)) =
      ∏ k ∈ I, P (annEv H (c k) (b k) (J k) (f k) (g k)) := by
  have := hh.gaussian.isProbabilityMeasure
  set X : (k : I) → ℚ → Ω → ℝ := fun k q ω =>
    H (blkRad (J k) (b k) q) (c k) ω - H (b k) (c k) ω with hX
  have hrad : ∀ (k : I) (q : ℚ), 0 < blkRad (J k) (b k) q := fun k q =>
    blkRad_pos (hb k k.2) (hJ k k.2).1 q
  have hGP : IsGaussianProcess (fun p : (k : I) × ℚ => X p.1 p.2) P := by
    have := hH.isGaussianProcess (T := (k : I) × ℚ) hh
      (fun p => ((⟨blkRad (J p.1) (b p.1) p.2, hrad p.1 p.2⟩, c p.1),
        (⟨b p.1, hb p.1 p.1.2⟩, c p.1)))
    exact this
  have mX : ∀ (k : I) (q : ℚ), AEMeasurable (X k q) P := fun k q =>
    (hGP.hasGaussianLaw_eval ⟨k, q⟩).aemeasurable
  have hcov : ∀ (k k' : I), k ≠ k' → ∀ (q q' : ℚ), cov[X k q, X k' q'; P] = 0 := by
    intro k k' hkk' q q'
    have h1 := blkRad_mem (hab k k.2) (hJab k k.2) q
    have h2 := blkRad_mem (hab k' k'.2) (hJab k' k'.2) q'
    exact cov_ann_zero hh hH (hrad k q) (hrad k' q') (hb k k.2) (hb k' k'.2) h1.1 h1.2 h2.1 h2.2
      (hsep k k.2 k' k'.2 fun e => hkk' (Subtype.ext e))
  have hprod := gauss_blocks_meas_biInter hGP mX hcov
    (fun k : I => ratSet (J k) (f k) (g k)) (fun k => measurableSet_ratSet _ _ _) Finset.univ
  have hev : ∀ k : I, annEv H (c k) (b k) (J k) (f k) (g k) =
      {ω | (fun q => X k q ω) ∈ ratSet (J k) (f k) (g k)} := fun k =>
    annEv_eq_rat hH (hJ k k.2) (hf k k.2) (hg k k.2)
  have e1 : (⋂ k ∈ I, annEv H (c k) (b k) (J k) (f k) (g k)) =
      ⋂ k ∈ (Finset.univ : Finset I), {ω | (fun q => X k q ω) ∈ ratSet (J k) (f k) (g k)} := by
    ext ω
    simp only [mem_iInter, Finset.mem_univ, true_implies, Subtype.forall]
    refine forall₂_congr fun k hk => ?_
    rw [hev ⟨k, hk⟩]
  rw [e1, hprod, ← Finset.prod_coe_sort I]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [hev k]

end LQGMetricKPZ.Internal
