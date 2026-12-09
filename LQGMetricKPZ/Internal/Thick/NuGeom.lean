import LQGMetricKPZ.Internal.Thick.Perfect
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-!
# Packet T3a: the half-open squares of the grid partition `[0,1)²`

`perfSqH n z`, `z ∈ perfGrid n`, are measurable, pairwise disjoint, contained in the closed squares
`perfSqC n z`, and cover `[0,1)²` (S3 finding P4).  `perfDfin K n` is the finite set of centres
whose closed square meets `K`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set

namespace LQGMetricKPZ.Internal

/-- the half-open unit square `[0,1)²` -/
def perfUnitHalfOpen : Set ℂ := {x | 0 ≤ x.re ∧ x.re < 1 ∧ 0 ≤ x.im ∧ x.im < 1}

lemma measurableSet_perfSqH (n : ℕ) (z : ℂ) : MeasurableSet (perfSqH n z) := by
  unfold perfSqH
  have h1 : MeasurableSet {x : ℂ | z.re - perfEps n / 2 ≤ x.re} :=
    measurableSet_le measurable_const Complex.measurable_re
  have h2 : MeasurableSet {x : ℂ | x.re < z.re + perfEps n / 2} :=
    measurableSet_lt Complex.measurable_re measurable_const
  have h3 : MeasurableSet {x : ℂ | z.im - perfEps n / 2 ≤ x.im} :=
    measurableSet_le measurable_const Complex.measurable_im
  have h4 : MeasurableSet {x : ℂ | x.im < z.im + perfEps n / 2} :=
    measurableSet_lt Complex.measurable_im measurable_const
  exact h1.inter (h2.inter (h3.inter h4))

lemma perfSqH_subset_perfSqC (n : ℕ) (z : ℂ) : perfSqH n z ⊆ perfSqC n z := by
  rintro x ⟨h1, h2, h3, h4⟩
  refine ⟨?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith

lemma perfGrid_finite (n : ℕ) : (perfGrid n).Finite := by
  have : perfGrid n ⊆ range (fun p : Fin n.factorial × Fin n.factorial =>
      (⟨((p.1 : ℕ) + 1 / 2 : ℝ) * perfEps n, ((p.2 : ℕ) + 1 / 2 : ℝ) * perfEps n⟩ : ℂ)) := by
    rintro z ⟨a, b, ha, hb, rfl⟩
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  exact (Set.finite_range _).subset this

/-- the finite set of centres of level `n` whose closed square meets `K` -/
def perfDfin (K : Set ℂ) (n : ℕ) : Finset ℂ :=
  ((perfGrid_finite n).subset (fun _ hz => hz.1 : perfD K n ⊆ perfGrid n)).toFinset

lemma mem_perfDfin {K : Set ℂ} {n : ℕ} {z : ℂ} : z ∈ perfDfin K n ↔ z ∈ perfD K n := by
  unfold perfDfin; simp

lemma exists_mem_perfSqH {n : ℕ} {x : ℂ} (hx : x ∈ perfUnitHalfOpen) :
    ∃ z ∈ perfGrid n, x ∈ perfSqH n z := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have he := perfEps_pos n
  have hn := perfEps_mul_factorial n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  set a := ⌊x.re * n.factorial⌋₊ with ha
  set b := ⌊x.im * n.factorial⌋₊ with hb
  have ha1 : (a : ℝ) ≤ x.re * n.factorial := Nat.floor_le (by positivity)
  have ha2 : x.re * n.factorial < a + 1 := Nat.lt_floor_add_one _
  have hb1 : (b : ℝ) ≤ x.im * n.factorial := Nat.floor_le (by positivity)
  have hb2 : x.im * n.factorial < b + 1 := Nat.lt_floor_add_one _
  have han : a < n.factorial := by
    rw [ha, Nat.floor_lt (by positivity)]
    nlinarith
  have hbn : b < n.factorial := by
    rw [hb, Nat.floor_lt (by positivity)]
    nlinarith
  refine ⟨⟨((a : ℝ) + 1 / 2) * perfEps n, ((b : ℝ) + 1 / 2) * perfEps n⟩,
    ⟨a, b, han, hbn, rfl⟩, ?_⟩
  have e1 : x.re = x.re * n.factorial * perfEps n := by nlinarith
  have e2 : x.im = x.im * n.factorial * perfEps n := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only <;> nlinarith

lemma perfSqH_disjoint {n : ℕ} {z w : ℂ} (hz : z ∈ perfGrid n) (hw : w ∈ perfGrid n) (hne : z ≠ w) :
    Disjoint (perfSqH n z) (perfSqH n w) := by
  rw [Set.disjoint_left]
  intro x hxz hxw
  obtain ⟨a, b, -, -, rfl⟩ := hz
  obtain ⟨a', b', -, -, rfl⟩ := hw
  have he := perfEps_pos n
  obtain ⟨h1, h2, h3, h4⟩ := hxz
  obtain ⟨h1', h2', h3', h4'⟩ := hxw
  simp only at h1 h2 h3 h4 h1' h2' h3' h4'
  have hab : a = a' := by
    have l1 : ((a : ℝ) - a') * perfEps n < perfEps n := by nlinarith
    have l2 : ((a' : ℝ) - a) * perfEps n < perfEps n := by nlinarith
    have l1' : (a : ℝ) - a' < 1 := by nlinarith
    have l2' : (a' : ℝ) - a < 1 := by nlinarith
    have : (a : ℤ) - a' < 1 := by exact_mod_cast l1'
    have : (a' : ℤ) - a < 1 := by exact_mod_cast l2'
    omega
  have hbb : b = b' := by
    have l1 : ((b : ℝ) - b') * perfEps n < perfEps n := by nlinarith
    have l2 : ((b' : ℝ) - b) * perfEps n < perfEps n := by nlinarith
    have l1' : (b : ℝ) - b' < 1 := by nlinarith
    have l2' : (b' : ℝ) - b < 1 := by nlinarith
    have : (b : ℤ) - b' < 1 := by exact_mod_cast l1'
    have : (b' : ℤ) - b < 1 := by exact_mod_cast l2'
    omega
  exact hne (by subst hab; subst hbb; rfl)

lemma perfDfin_pairwiseDisjoint (K : Set ℂ) (n : ℕ) :
    ((perfDfin K n : Finset ℂ) : Set ℂ).PairwiseDisjoint (perfSqH n) := by
  intro z hz w hw hne
  exact perfSqH_disjoint (mem_perfDfin.1 hz).1 (mem_perfDfin.1 hw).1 hne

lemma subset_biUnion_perfSqH {K : Set ℂ} (hK : K ⊆ perfUnitHalfOpen) (n : ℕ) :
    K ⊆ ⋃ z ∈ perfDfin K n, perfSqH n z := by
  intro x hx
  obtain ⟨z, hz, hxz⟩ := exists_mem_perfSqH (n := n) (hK hx)
  simp only [mem_iUnion]
  exact ⟨z, mem_perfDfin.2 ⟨hz, x, perfSqH_subset_perfSqC n z hxz, hx⟩, hxz⟩

end LQGMetricKPZ.Internal
