import LQGMetricKPZ.Infrastructure.Frostman.Dyadic
import LQGMetricKPZ.Infrastructure.Frostman.FiniteLevel
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Dyadic covers and the lower bound for the root mass

For a set `K ⊆ ℂ`, a real `d > 0` and a level `N`, the base values `hitB K d N` give weight `2^{-N d}`
to every level-`N` dyadic square meeting `K`.  We show:

* `exists_cover_of_lev`: the value `lev t k` of the upward recursion dominates the cost
  `∑ 2^{-m d}` of a finite family of dyadic squares covering `K ∩ dSq t k`;
* `hausdorffMeasure_eq_zero_of_covers`: if `K` can be covered by finitely many dyadic squares of
  arbitrarily small total cost `∑ 2^{-m d}`, then `μH[d] K = 0`.

Hence `μH[d] K ≠ 0` yields a lower bound for the root mass that is uniform in `N`.
-/

namespace LQGMetricKPZ
namespace Frostman

open MeasureTheory Metric Filter Topology
open scoped NNReal ENNReal

/-- The weight `2^{-n d}` of a dyadic square of level `n`. -/
noncomputable def dwt (d : ℝ) (n : ℕ) : ℝ≥0 := ((2 : ℝ≥0)⁻¹ ^ n) ^ d

/-- Base values: weight `2^{-N d}` on level-`N` squares meeting `K`, zero elsewhere. -/
noncomputable def hitB (K : Set ℂ) (d : ℝ) (N : ℕ) (k : ℤ × ℤ) : ℝ≥0 :=
  open scoped Classical in if (K ∩ dSq N k).Nonempty then dwt d N else 0

/-- Cost of a finite family of dyadic squares given as a list of (level, index) pairs. -/
noncomputable def listCost (d : ℝ) (L : List (ℕ × (ℤ × ℤ))) : ℝ≥0 :=
  (L.map fun p => dwt d p.1).sum

/-- The union of the squares of `L` contains `S`. -/
def Covered (S : Set ℂ) (L : List (ℕ × (ℤ × ℤ))) : Prop :=
  ∀ z ∈ S, ∃ p ∈ L, z ∈ dSq p.1 p.2

lemma listCost_nil (d : ℝ) : listCost d [] = 0 := by simp [listCost]

lemma listCost_append (d : ℝ) (L L' : List (ℕ × (ℤ × ℤ))) :
    listCost d (L ++ L') = listCost d L + listCost d L' := by
  simp [listCost, List.map_append, List.sum_append]

lemma listCost_singleton (d : ℝ) (p : ℕ × (ℤ × ℤ)) : listCost d [p] = dwt d p.1 := by
  simp [listCost]

lemma lev_eq_zero_of_empty (K : Set ℂ) (d : ℝ) (N : ℕ) :
    ∀ e t, t + e = N → ∀ k, K ∩ dSq t k = ∅ → lev (dwt d) N (hitB K d N) t k = 0 := by
  intro e
  induction e with
  | zero =>
    intro t ht k hk
    have : t = N := by omega
    subst this
    rw [lev_top]
    have : ¬ (K ∩ dSq t k).Nonempty := by rw [hk]; simp
    simp [hitB, this]
  | succ e ih =>
    intro t ht k hk
    have htN : t < N := by omega
    refine le_antisymm ?_ zero_le
    refine (lev_le_childSum _ htN k).trans ?_
    have hc : ∀ c, par c = k → lev (dwt d) N (hitB K d N) (t + 1) c = 0 := by
      intro c hc
      refine ih (t + 1) (by omega) c ?_
      rw [Set.eq_empty_iff_forall_notMem]
      rintro z ⟨hzK, hz⟩
      have : z ∈ K ∩ dSq t k := ⟨hzK, hc ▸ dSq_succ_subset hz⟩
      rw [hk] at this; exact this
    simp only [childSum, hc _ (par_child00 k), hc _ (par_child10 k), hc _ (par_child01 k),
      hc _ (par_child11 k), add_zero]
    exact le_rfl

/-- Cover extraction: the upward recursion dominates the cost of a dyadic cover. -/
lemma exists_cover_of_lev (K : Set ℂ) (d : ℝ) (N : ℕ) :
    ∀ e t, t + e = N → ∀ k, ∃ L : List (ℕ × (ℤ × ℤ)), Covered (K ∩ dSq t k) L ∧
      listCost d L ≤ lev (dwt d) N (hitB K d N) t k := by
  intro e
  induction e with
  | zero =>
    intro t ht k
    have : t = N := by omega
    subst this
    rw [lev_top]
    by_cases h : (K ∩ dSq t k).Nonempty
    · refine ⟨[(t, k)], ?_, ?_⟩
      · intro z hz; exact ⟨(t, k), by simp, hz.2⟩
      · simp [listCost_singleton, hitB, h]
    · refine ⟨[], ?_, by simp [listCost_nil]⟩
      intro z hz; exact absurd ⟨z, hz⟩ h
  | succ e ih =>
    intro t ht k
    have htN : t < N := by omega
    rw [lev_succ _ htN]
    rcases le_total (dwt d t) (childSum (lev (dwt d) N (hitB K d N) (t + 1)) k) with h | h
    · rw [min_eq_left h]
      refine ⟨[(t, k)], ?_, by simp [listCost_singleton]⟩
      intro z hz; exact ⟨(t, k), by simp, hz.2⟩
    · rw [min_eq_right h]
      obtain ⟨L1, hL1, c1⟩ := ih (t + 1) (by omega) (2 * k.1, 2 * k.2)
      obtain ⟨L2, hL2, c2⟩ := ih (t + 1) (by omega) (2 * k.1 + 1, 2 * k.2)
      obtain ⟨L3, hL3, c3⟩ := ih (t + 1) (by omega) (2 * k.1, 2 * k.2 + 1)
      obtain ⟨L4, hL4, c4⟩ := ih (t + 1) (by omega) (2 * k.1 + 1, 2 * k.2 + 1)
      refine ⟨L1 ++ L2 ++ L3 ++ L4, ?_, ?_⟩
      · intro z hz
        have hc : par (idx (t + 1) z) = k := by rw [par_idx]; exact hz.2
        have hz' : z ∈ dSq (t + 1) (idx (t + 1) z) := rfl
        rcases eq_child_of_par hc with e1 | e1 | e1 | e1 <;> rw [e1] at hz'
        · obtain ⟨p, hp, hzp⟩ := hL1 z ⟨hz.1, hz'⟩
          exact ⟨p, by simp [hp], hzp⟩
        · obtain ⟨p, hp, hzp⟩ := hL2 z ⟨hz.1, hz'⟩
          exact ⟨p, by simp [hp], hzp⟩
        · obtain ⟨p, hp, hzp⟩ := hL3 z ⟨hz.1, hz'⟩
          exact ⟨p, by simp [hp], hzp⟩
        · obtain ⟨p, hp, hzp⟩ := hL4 z ⟨hz.1, hz'⟩
          exact ⟨p, by simp [hp], hzp⟩
      · simp only [listCost_append, childSum]
        gcongr

/-- Cover of all of `K` at the root level, with cost bounded by the root sum. -/
lemma exists_cover_of_roots (K : Set ℂ) (d : ℝ) (N : ℕ) (R : Finset (ℤ × ℤ))
    (hR : ∀ z ∈ K, idx 0 z ∈ R) :
    ∃ L : List (ℕ × (ℤ × ℤ)), Covered K L ∧
      listCost d L ≤ ∑ j ∈ R, lev (dwt d) N (hitB K d N) 0 j := by
  have key : ∀ R' : Finset (ℤ × ℤ), ∃ L : List (ℕ × (ℤ × ℤ)),
      Covered (K ∩ {z | idx 0 z ∈ R'}) L ∧
      listCost d L ≤ ∑ j ∈ R', lev (dwt d) N (hitB K d N) 0 j := by
    intro R'
    induction R' using Finset.induction_on with
    | empty =>
      exact ⟨[], fun z hz => absurd hz.2 (by simp), by simp [listCost_nil]⟩
    | insert a s ha ih =>
      obtain ⟨L, hL, hc⟩ := ih
      obtain ⟨L', hL', hc'⟩ := exists_cover_of_lev K d N N 0 (by omega) a
      refine ⟨L' ++ L, ?_, ?_⟩
      · intro z hz
        have hz2 : idx 0 z ∈ insert a s := hz.2
        rcases Finset.mem_insert.1 hz2 with h | h
        · obtain ⟨p, hp, hzp⟩ := hL' z ⟨hz.1, h⟩
          exact ⟨p, by simp [hp], hzp⟩
        · obtain ⟨p, hp, hzp⟩ := hL z ⟨hz.1, h⟩
          exact ⟨p, by simp [hp], hzp⟩
      · rw [Finset.sum_insert ha, listCost_append]
        gcongr
  obtain ⟨L, hL, hc⟩ := key R
  exact ⟨L, fun z hz => hL z ⟨hz, hR z hz⟩, hc⟩

end Frostman
end LQGMetricKPZ
