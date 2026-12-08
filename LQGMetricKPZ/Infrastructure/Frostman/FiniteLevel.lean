import LQGMetricKPZ.Infrastructure.Frostman.Dyadic
import Mathlib.Basic.NNReal.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Basic.ENNReal.Basic

/-!
# Finite-level mass distribution on the dyadic tree

Combinatorial part of the mass-distribution proof of Frostman's lemma.  Fix weights
`wt : ℕ → ℝ≥0` (to be `2^{-n d}`), a top level `N`, and base values `b : ℤ × ℤ → ℝ≥0` at level `N`.

* `lev wt N b t k` is the value at the square `(t, k)` of the upward min-recursion
  `lev N = b`, `lev t k = min (wt t) (∑ children lev (t+1))`;
* `mass wt N b t k` is the downward splitting of the root masses `lev 0`, proportionally to
  `lev (t+1)` on the children.

We prove `mass ≤ lev ≤ wt`, that the mass of a square is the sum of the masses of its children,
and the corresponding statements for `tsum`s over all squares of a level.
-/

namespace LQGMetricKPZ
namespace Frostman

open scoped NNReal ENNReal

/-- The sum of `F` over the four children of the square with index `j`. -/
def childSum (F : ℤ × ℤ → ℝ≥0) (j : ℤ × ℤ) : ℝ≥0 :=
  F (2 * j.1, 2 * j.2) + F (2 * j.1 + 1, 2 * j.2) + F (2 * j.1, 2 * j.2 + 1) +
    F (2 * j.1 + 1, 2 * j.2 + 1)

lemma par_child (j : ℤ × ℤ) (a b : ℤ) (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    par (2 * j.1 + a, 2 * j.2 + b) = j := by
  unfold par
  ext <;> simp <;> omega

lemma par_child00 (j : ℤ × ℤ) : par (2 * j.1, 2 * j.2) = j := by
  simpa using par_child j 0 0 le_rfl zero_le_one le_rfl zero_le_one

lemma par_child10 (j : ℤ × ℤ) : par (2 * j.1 + 1, 2 * j.2) = j := by
  simpa using par_child j 1 0 zero_le_one le_rfl le_rfl zero_le_one

lemma par_child01 (j : ℤ × ℤ) : par (2 * j.1, 2 * j.2 + 1) = j := by
  simpa using par_child j 0 1 le_rfl zero_le_one zero_le_one le_rfl

lemma par_child11 (j : ℤ × ℤ) : par (2 * j.1 + 1, 2 * j.2 + 1) = j := by
  simpa using par_child j 1 1 zero_le_one le_rfl zero_le_one le_rfl

lemma eq_child_of_par {c j : ℤ × ℤ} (h : par c = j) :
    c = (2 * j.1, 2 * j.2) ∨ c = (2 * j.1 + 1, 2 * j.2) ∨ c = (2 * j.1, 2 * j.2 + 1) ∨
      c = (2 * j.1 + 1, 2 * j.2 + 1) := by
  subst h
  unfold par
  obtain ⟨c1, c2⟩ := c
  simp only [Prod.mk.injEq]
  omega

/-- Equivalence `ℤ × ℤ ≃ (ℤ × ℤ) × (Bool × Bool)` splitting an index into parent and child
position. -/
def childEquiv : (ℤ × ℤ) × (Bool × Bool) ≃ ℤ × ℤ where
  toFun p := (2 * p.1.1 + if p.2.1 then 1 else 0, 2 * p.1.2 + if p.2.2 then 1 else 0)
  invFun k := ((k.1 / 2, k.2 / 2), (decide (k.1 % 2 = 1), decide (k.2 % 2 = 1)))
  left_inv := by
    rintro ⟨⟨j1, j2⟩, ⟨a, b⟩⟩
    cases a <;> cases b <;> simp <;> omega
  right_inv := by
    rintro ⟨k1, k2⟩
    simp only [Prod.mk.injEq]
    constructor <;> split_ifs <;> simp_all <;> omega

/-- Sum over all squares of a level, grouped by parents. -/
lemma tsum_eq_tsum_children (H : ℤ × ℤ → ℝ≥0∞) :
    ∑' k, H k = ∑' j : ℤ × ℤ, (H (2 * j.1, 2 * j.2) + H (2 * j.1 + 1, 2 * j.2) +
      H (2 * j.1, 2 * j.2 + 1) + H (2 * j.1 + 1, 2 * j.2 + 1)) := by
  rw [← childEquiv.tsum_eq, ENNReal.tsum_prod']
  refine tsum_congr fun j => ?_
  rw [tsum_fintype, Fintype.sum_prod_type]
  simp [childEquiv]
  ring

/-- Upward min-recursion indexed by height `e` (level `N - e`), with base values `b`. -/
def hgt (wtH : ℕ → ℝ≥0) (b : ℤ × ℤ → ℝ≥0) : ℕ → ℤ × ℤ → ℝ≥0
  | 0 => b
  | e + 1 => fun k => min (wtH (e + 1)) (childSum (hgt wtH b e) k)

/-- The upward recursion `lev N = b`, `lev t k = min (wt t) (childSum (lev (t+1)) k)`,
read at level `t`. -/
def lev (wt : ℕ → ℝ≥0) (N : ℕ) (b : ℤ × ℤ → ℝ≥0) (t : ℕ) : ℤ × ℤ → ℝ≥0 :=
  hgt (fun e => wt (N - e)) b (N - t)

lemma lev_top (wt : ℕ → ℝ≥0) (N : ℕ) (b : ℤ × ℤ → ℝ≥0) : lev wt N b N = b := by
  simp [lev, hgt]

lemma lev_succ {wt : ℕ → ℝ≥0} {N : ℕ} {t : ℕ} (b : ℤ × ℤ → ℝ≥0) (ht : t < N) (k : ℤ × ℤ) :
    lev wt N b t k = min (wt t) (childSum (lev wt N b (t + 1)) k) := by
  have h1 : N - t = (N - (t + 1)) + 1 := by omega
  have h2 : N - (N - (t + 1) + 1) = t := by omega
  unfold lev
  rw [h1]
  simp only [hgt, h2]

lemma lev_le_wt {wt : ℕ → ℝ≥0} {N t : ℕ} (b : ℤ × ℤ → ℝ≥0) (ht : t < N) (k : ℤ × ℤ) :
    lev wt N b t k ≤ wt t := by
  rw [lev_succ b ht]; exact min_le_left _ _

lemma lev_le_childSum {wt : ℕ → ℝ≥0} {N t : ℕ} (b : ℤ × ℤ → ℝ≥0) (ht : t < N) (k : ℤ × ℤ) :
    lev wt N b t k ≤ childSum (lev wt N b (t + 1)) k := by
  rw [lev_succ b ht]; exact min_le_right _ _

/-- The downward splitting of the root masses `lev 0`: the mass of a square is divided among its
children proportionally to `lev`. -/
noncomputable def mass (wt : ℕ → ℝ≥0) (N : ℕ) (b : ℤ × ℤ → ℝ≥0) : ℕ → ℤ × ℤ → ℝ≥0
  | 0 => lev wt N b 0
  | t + 1 => fun c =>
      mass wt N b t (par c) * lev wt N b (t + 1) c / childSum (lev wt N b (t + 1)) (par c)

lemma mass_zero (wt : ℕ → ℝ≥0) (N : ℕ) (b : ℤ × ℤ → ℝ≥0) : mass wt N b 0 = lev wt N b 0 := rfl

lemma mass_succ (wt : ℕ → ℝ≥0) (N : ℕ) (b : ℤ × ℤ → ℝ≥0) (t : ℕ) (c : ℤ × ℤ) :
    mass wt N b (t + 1) c =
      mass wt N b t (par c) * lev wt N b (t + 1) c / childSum (lev wt N b (t + 1)) (par c) := rfl

lemma mass_le_lev {wt : ℕ → ℝ≥0} {N : ℕ} (b : ℤ × ℤ → ℝ≥0) :
    ∀ t, t ≤ N → ∀ k, mass wt N b t k ≤ lev wt N b t k := by
  intro t
  induction t with
  | zero => intro _ k; exact le_rfl
  | succ t ih =>
    intro ht c
    rw [mass_succ]
    set S := childSum (lev wt N b (t + 1)) (par c) with hS
    by_cases h0 : S = 0
    · rw [h0, div_zero]; exact zero_le
    · rw [div_le_iff₀ (pos_iff_ne_zero.2 h0)]
      have h1 : mass wt N b t (par c) ≤ S :=
        (ih (by omega) (par c)).trans (lev_le_childSum (wt := wt) b (by omega) (par c))
      calc mass wt N b t (par c) * lev wt N b (t + 1) c ≤ S * lev wt N b (t + 1) c := by gcongr
        _ = lev wt N b (t + 1) c * S := mul_comm _ _

lemma childSum_mass {wt : ℕ → ℝ≥0} {N t : ℕ} (b : ℤ × ℤ → ℝ≥0) (ht : t < N) (j : ℤ × ℤ) :
    childSum (mass wt N b (t + 1)) j = mass wt N b t j := by
  unfold childSum
  simp only [mass_succ, par_child00, par_child10, par_child01, par_child11]
  set S := childSum (lev wt N b (t + 1)) j with hS
  by_cases h0 : S = 0
  · have hm : mass wt N b t j = 0 := by
      have := (mass_le_lev (wt := wt) b t ht.le j).trans (lev_le_childSum (wt := wt) b ht j)
      rw [← hS, h0] at this
      exact le_antisymm this (zero_le)
    rw [hm]; simp
  · have : mass wt N b t j * lev wt N b (t + 1) (2 * j.1, 2 * j.2) / S +
        mass wt N b t j * lev wt N b (t + 1) (2 * j.1 + 1, 2 * j.2) / S +
        mass wt N b t j * lev wt N b (t + 1) (2 * j.1, 2 * j.2 + 1) / S +
        mass wt N b t j * lev wt N b (t + 1) (2 * j.1 + 1, 2 * j.2 + 1) / S =
        mass wt N b t j * S / S := by
      rw [hS]; unfold childSum; ring
    rw [this, mul_div_cancel_right₀ _ h0]

lemma tsum_mass_succ {wt : ℕ → ℝ≥0} {N t : ℕ} (b : ℤ × ℤ → ℝ≥0) (ht : t < N) :
    ∑' k, (mass wt N b (t + 1) k : ℝ≥0∞) = ∑' j, (mass wt N b t j : ℝ≥0∞) := by
  rw [tsum_eq_tsum_children]
  refine tsum_congr fun j => ?_
  rw [← childSum_mass b ht j]
  simp [childSum, ENNReal.coe_add]

lemma tsum_mass_eq {wt : ℕ → ℝ≥0} {N : ℕ} (b : ℤ × ℤ → ℝ≥0) :
    ∀ t, t ≤ N → ∑' k, (mass wt N b t k : ℝ≥0∞) = ∑' j, (mass wt N b 0 j : ℝ≥0∞) := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih => intro ht; rw [tsum_mass_succ b (by omega), ih (by omega)]

/-- Descendant mass at level `t + e` of a square of level `t` is at most its mass. -/
lemma tsum_desc_le {wt : ℕ → ℝ≥0} {N : ℕ} (b : ℤ × ℤ → ℝ≥0) :
    ∀ e t, t + e ≤ N → ∀ i : ℤ × ℤ,
      ∑' k, (if par^[e] k = i then (mass wt N b (t + e) k : ℝ≥0∞) else 0) ≤ mass wt N b t i := by
  intro e
  induction e with
  | zero =>
    intro t _ i
    simp only [Function.iterate_zero, id_eq, Nat.add_zero]
    rw [tsum_eq_single i]
    · simp
    · intro k hk; simp [hk]
  | succ e ih =>
    intro t ht i
    have key : ∀ k, (if par^[e + 1] k = i then (mass wt N b (t + (e + 1)) k : ℝ≥0∞) else 0) =
        (if par^[e] (par k) = i then (mass wt N b (t + (e + 1)) k : ℝ≥0∞) else 0) := by
      intro k; rw [Function.iterate_succ_apply]
    simp only [key]
    rw [tsum_eq_tsum_children]
    simp only [par_child00, par_child10, par_child01, par_child11]
    have : ∀ j : ℤ × ℤ, (if par^[e] j = i then (mass wt N b (t + (e + 1)) (2 * j.1, 2 * j.2) : ℝ≥0∞) else 0) +
        (if par^[e] j = i then (mass wt N b (t + (e + 1)) (2 * j.1 + 1, 2 * j.2) : ℝ≥0∞) else 0) +
        (if par^[e] j = i then (mass wt N b (t + (e + 1)) (2 * j.1, 2 * j.2 + 1) : ℝ≥0∞) else 0) +
        (if par^[e] j = i then (mass wt N b (t + (e + 1)) (2 * j.1 + 1, 2 * j.2 + 1) : ℝ≥0∞) else 0)
        = if par^[e] j = i then (mass wt N b (t + e) j : ℝ≥0∞) else 0 := by
      intro j
      by_cases h : par^[e] j = i
      · simp only [h, ite_true]
        rw [← childSum_mass b (show t + e < N by omega) j]
        simp only [childSum, ENNReal.coe_add]
        rfl
      · simp [h]
    simp only [this]
    exact ih t (by omega) i

end Frostman
end LQGMetricKPZ
