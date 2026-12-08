import LQGMetricKPZ.Infrastructure.Frostman.Dyadic

/-!
# Combinatorics of half-open dyadic squares for the net content

We index the half-open dyadic squares of `Dyadic.lean` by `Sq := ℕ × ℤ × ℤ` (level, index) and
record that they are nonempty, that two of them are nested or disjoint, that a square contained
in another one has a (weakly) larger level, and that the map `sq : Sq → Set ℂ` is injective.
These are the combinatorial inputs for `netContent` and the increasing sets lemma.
-/

namespace LQGMetricKPZ
namespace Frostman
namespace Net

/-- Index type of the dyadic squares: level and integer index. -/
abbrev Sq : Type := ℕ × ℤ × ℤ

/-- The half-open dyadic square with index `q : Sq`. -/
def sq (q : Sq) : Set ℂ := dSq q.1 q.2

lemma mem_sq {q : Sq} {z : ℂ} : z ∈ sq q ↔ idx q.1 z = q.2 := Iff.rfl

lemma idx_iter (n : ℕ) (z : ℂ) (e : ℕ) : idx n z = par^[e] (idx (n + e) z) := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [Function.iterate_succ_apply, show n + (e + 1) = (n + e) + 1 from rfl, par_idx]
    exact ih

lemma dSq_add_subset (n e : ℕ) (k : ℤ × ℤ) : dSq (n + e) k ⊆ dSq n (par^[e] k) := by
  intro z hz
  rw [mem_dSq] at hz ⊢
  rw [idx_iter n z e, hz]

lemma dSq_nonempty (n : ℕ) (k : ℤ × ℤ) : (dSq n k).Nonempty := by
  have hp : (2 : ℝ) ^ n ≠ 0 := by positivity
  refine ⟨⟨(k.1 : ℝ) / 2 ^ n, (k.2 : ℝ) / 2 ^ n⟩, ?_⟩
  rw [mem_dSq]
  unfold idx
  simp only [mul_div_cancel₀ _ hp, Int.floor_intCast]

lemma sq_nonempty (q : Sq) : (sq q).Nonempty := dSq_nonempty _ _

/-- If a point lies in a square of level `n` and a square of level `n + e`, the finer one is
contained in the coarser one. -/
lemma dSq_add_subset_of_mem {n e : ℕ} {k k' : ℤ × ℤ} {z : ℂ} (h1 : z ∈ dSq n k)
    (h2 : z ∈ dSq (n + e) k') : dSq (n + e) k' ⊆ dSq n k := by
  have h3 : z ∈ dSq n (par^[e] k') := dSq_add_subset n e k' h2
  rw [mem_dSq] at h1 h3
  have : par^[e] k' = k := h3.symm.trans h1
  rw [← this]
  exact dSq_add_subset n e k'

lemma sq_subset_or_subset {q q' : Sq} (h : ¬ Disjoint (sq q) (sq q')) :
    sq q ⊆ sq q' ∨ sq q' ⊆ sq q := by
  rw [Set.not_disjoint_iff] at h
  obtain ⟨z, hz, hz'⟩ := h
  rcases le_total q.1 q'.1 with hle | hle
  · right
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hle
    have : sq q' = dSq (q.1 + e) q'.2 := by unfold sq; rw [he]
    rw [this]
    exact dSq_add_subset_of_mem hz (this ▸ hz')
  · left
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hle
    have : sq q = dSq (q'.1 + e) q.2 := by unfold sq; rw [he]
    rw [this]
    exact dSq_add_subset_of_mem hz' (this ▸ hz)

lemma level_le_of_subset {q q' : Sq} (h : sq q ⊆ sq q') : q'.1 ≤ q.1 := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_lt hlt
  -- two distinct children of `q` at level `q.1 + 1`
  obtain ⟨z1, hz1⟩ := dSq_nonempty (q.1 + 1) (2 * q.2.1, 2 * q.2.2)
  obtain ⟨z2, hz2⟩ := dSq_nonempty (q.1 + 1) (2 * q.2.1 + 1, 2 * q.2.2)
  have hq1 : z1 ∈ sq q := by
    have := dSq_succ_subset hz1
    simpa [sq, par] using this
  have hq2 : z2 ∈ sq q := by
    have := dSq_succ_subset hz2
    simp only [par] at this
    have e1 : (2 * q.2.1 + 1) / 2 = q.2.1 := by omega
    have e2 : (2 * q.2.2) / 2 = q.2.2 := by omega
    rw [e1, e2] at this
    exact this
  have key : ∀ z, z ∈ sq q → z ∈ dSq (q.1 + 1) (par^[e] q'.2) := by
    intro z hz
    have h1 : z ∈ dSq (q'.1) q'.2 := h hz
    have h2 : q'.1 = (q.1 + 1) + e := by omega
    rw [h2] at h1
    exact dSq_add_subset _ _ _ h1
  have a1 := key z1 hq1
  have a2 := key z2 hq2
  rw [mem_dSq] at a1 a2 hz1 hz2
  have : (2 * q.2.1, 2 * q.2.2) = (2 * q.2.1 + 1, 2 * q.2.2) := by
    rw [← hz1, ← hz2, a1, a2]
  simp [Prod.ext_iff] at this

lemma eq_of_subset_of_level_eq {q q' : Sq} (h : sq q ⊆ sq q') (hl : q'.1 = q.1) : q = q' := by
  obtain ⟨z, hz⟩ := sq_nonempty q
  have hz' := h hz
  rw [mem_sq] at hz hz'
  rw [hl] at hz'
  exact Prod.ext hl.symm (hz.symm.trans hz')

lemma sq_injective : Function.Injective sq := by
  intro q q' h
  have h1 := level_le_of_subset (h.le : sq q ⊆ sq q')
  have h2 := level_le_of_subset (h.ge : sq q' ⊆ sq q)
  exact eq_of_subset_of_level_eq h.le (le_antisymm h2 h1 |>.symm)

/-- A family of squares is pairwise disjoint. -/
def Disj (𝒜 : Set Sq) : Prop := 𝒜.PairwiseDisjoint sq

/-- The maximal squares (for inclusion) of a family. -/
def maxSet (𝒜 : Set Sq) : Set Sq := {q | q ∈ 𝒜 ∧ ∀ q' ∈ 𝒜, sq q ⊆ sq q' → q' = q}

lemma maxSet_subset (𝒜 : Set Sq) : maxSet 𝒜 ⊆ 𝒜 := fun _ h => h.1

lemma disj_maxSet (𝒜 : Set Sq) : Disj (maxSet 𝒜) := by
  intro q hq q' hq' hne
  by_contra hnd
  rcases sq_subset_or_subset hnd with h | h
  · exact hne (hq.2 q' hq'.1 h).symm
  · exact hne (hq'.2 q hq.1 h)

lemma exists_maxSet {𝒜 : Set Sq} {q : Sq} (hq : q ∈ 𝒜) : ∃ q' ∈ maxSet 𝒜, sq q ⊆ sq q' := by
  classical
  have hex : ∃ n : ℕ, ∃ q' ∈ 𝒜, sq q ⊆ sq q' ∧ q'.1 = n := ⟨q.1, q, hq, Set.Subset.rfl, rfl⟩
  obtain ⟨q', hq'𝒜, hsub, hlev⟩ := Nat.find_spec hex
  refine ⟨q', ⟨hq'𝒜, fun q'' hq'' hsub'' => ?_⟩, hsub⟩
  have h1 : q''.1 ≤ q'.1 := level_le_of_subset hsub''
  have h2 : Nat.find hex ≤ q''.1 :=
    Nat.find_min' hex ⟨q'', hq'', hsub.trans hsub'', rfl⟩
  have h3 : q'.1 ≤ q''.1 := by omega
  exact (eq_of_subset_of_level_eq hsub'' (le_antisymm h1 h3)).symm

lemma iUnion_maxSet (𝒜 : Set Sq) : ⋃ q ∈ maxSet 𝒜, sq q = ⋃ q ∈ 𝒜, sq q := by
  apply Set.Subset.antisymm
  · exact Set.iUnion₂_mono' fun q hq => ⟨q, maxSet_subset 𝒜 hq, Set.Subset.rfl⟩
  · refine Set.iUnion₂_subset fun q hq => ?_
    obtain ⟨q', hq', hsub⟩ := exists_maxSet hq
    exact hsub.trans (Set.subset_biUnion_of_mem (u := sq) hq')

end Net
end Frostman
end LQGMetricKPZ
