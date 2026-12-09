import LQGMetricKPZ.Internal.Thick.NullMeas
import LQGMetricKPZ.Internal.Thick.CanonField

/-!
# Packet T3b: perfect-point events for a canonical version

* `perfEn_mem_congr`: membership in `E^n(z)` only depends on the increments of the positive-radius
  values, so it is unchanged by an additive constant.
* `nullMeasurableSet_perfEn_of_aemeas`: for a version continuous in `(ε, z)` for every sample point
  and with a.e.-measurable coordinates, the events `E^n(z)` are null measurable.
* `measure_preimage_eq_of_ae`: transport of null measurable sets under a measurable map.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace LQGMetricKPZ.Internal

section Congr

variable {Ω Ω' : Type*}

lemma perfEn_mem_congr {H : ℝ → ℂ → Ω → ℝ} {H' : ℝ → ℂ → Ω' → ℝ} {ω : Ω} {ω' : Ω'} {c : ℝ}
    {z : ℂ} (hc : ∀ ε : ℝ, 0 < ε → H ε z ω = H' ε z ω' + c) (α : ℝ) (n : ℕ) :
    ω ∈ perfEn H α n z ↔ ω' ∈ perfEn H' α n z := by
  have key : ∀ ε ε' : ℝ, 0 < ε → 0 < ε' → H ε z ω - H ε' z ω = H' ε z ω' - H' ε' z ω' := by
    intro ε ε' h1 h2
    rw [hc ε h1, hc ε' h2]; ring
  have p : ∀ j : ℕ, 0 < perfEps j := perfEps_pos
  simp only [perfEn, perfF, perfE, mem_inter_iff, mem_iInter, mem_ofPred_eq]
  refine and_congr (forall_congr' fun ε => forall_congr' fun hε => ?_)
    (forall₂_congr fun j _ => forall_congr' fun ε => forall_congr' fun hε => ?_)
  · rw [key ε _ hε.1 (p _)]
  · have hp : 0 < ε := (p _).trans_le hε.1
    rw [key ε _ hp (p _)]

end Congr

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ → ℂ → Ω → ℝ}

lemma annEv_eq_rat_of_cont
    (hcont : ∀ ω, ContinuousOn (fun p : ℝ × ℂ => H p.1 p.2 ω) ((Ioi (0 : ℝ)) ×ˢ (univ : Set ℂ)))
    {c : ℂ} {b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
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
      have := (hcont ω).comp (continuousOn_id.prodMk (continuousOn_const (c := c)))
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

lemma nullMeasurableSet_annEv_of_aemeas
    (hcont : ∀ ω, ContinuousOn (fun p : ℝ × ℂ => H p.1 p.2 ω) ((Ioi (0 : ℝ)) ×ˢ (univ : Set ℂ)))
    (hm : ∀ ε : ℝ, 0 < ε → ∀ z : ℂ, AEMeasurable (H ε z) P)
    {c : ℂ} {b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ} (hb : 0 < b) (hJ : RatClosed J)
    (hf : ContinuousOn f (Ioi 0)) (hg : ContinuousOn g (Ioi 0)) :
    NullMeasurableSet (annEv H c b J f g) P := by
  rw [annEv_eq_rat_of_cont hcont hJ hf hg]
  have hm' : AEMeasurable (fun ω => fun q : ℚ => H (blkRad J b q) c ω - H b c ω) P :=
    aemeasurable_pi_iff.2 fun q =>
      (hm _ (blkRad_pos hb hJ.1 q) c).sub (hm _ hb c)
  exact hm'.nullMeasurable (measurableSet_ratSet J f g)

/-- the events `E^n(z)` are null measurable for a continuous version with a.e.-measurable
coordinates -/
theorem nullMeasurableSet_perfEn_of_aemeas
    (hcont : ∀ ω, ContinuousOn (fun p : ℝ × ℂ => H p.1 p.2 ω) ((Ioi (0 : ℝ)) ×ˢ (univ : Set ℂ)))
    (hm : ∀ ε : ℝ, 0 < ε → ∀ z : ℂ, AEMeasurable (H ε z) P)
    (α : ℝ) (n : ℕ) (z : ℂ) : NullMeasurableSet (perfEn H α n z) P := by
  have hF : NullMeasurableSet (perfF H z (n + 1)) P := by
    rw [← annEv_none α n z]
    exact nullMeasurableSet_annEv_of_aemeas hcont hm (kB_pos n none) (kJ_ratClosed trivial)
      (kF_cont α none) (kG_cont n none)
  have hE : ∀ j ∈ Finset.Icc 1 n, NullMeasurableSet (perfE H α z j) P := by
    intro j hj
    have := Finset.mem_Icc.1 hj
    rw [← annEv_some α n z j]
    exact nullMeasurableSet_annEv_of_aemeas hcont hm (kB_pos n (some j))
      (kJ_ratClosed ⟨this.1, this.2⟩) (kF_cont α (some j)) (kG_cont n (some j))
  unfold perfEn
  exact hF.inter (Finset.nullMeasurableSet_biInter _ hE)

/-- transport of a null measurable set along a measurable map -/
lemma measure_preimage_eq_of_ae {Ω' : Type*} [MeasurableSpace Ω'] {Ψ : Ω → Ω'}
    (hΨ : Measurable Ψ) {S : Set Ω'} (hS : NullMeasurableSet S (P.map Ψ)) {E : Set Ω}
    (hE : Ψ ⁻¹' S =ᵐ[P] E) : (P.map Ψ) S = P E := by
  rw [Measure.map_apply₀ hΨ.aemeasurable hS]
  exact measure_congr hE

end LQGMetricKPZ.Internal
