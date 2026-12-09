import LQGMetricKPZ.Internal.Thick.FieldBlocks
import LQGMetricKPZ.Internal.Thick.Defs

/-!
# Packet T1b: the perfect-point events as annulus events, and their joint product laws

The events `F_{z,n+1}` (key `none`) and `E_{z,j}` (key `some j`, `1 ≤ j ≤ n`) of `E^n(z)` are
annulus events (`FieldBlocks.annEv`); the radius ranges `[ε_{j+1}, ε_j]` and `(0, ε_{n+1}]`
around one centre are pairwise separated.  Hence for one centre
`P(F ∩ ⋂_{j ∈ D} E_j) = P(F) ∏_{j ∈ D} P(E_j)` (`perfEvs_prob_eq`), and for two centres whose
retained scales are separated the product over both families (`perfEvs_pair_prob_eq`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
open LQGMetric

namespace LQGMetricKPZ.Internal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC} {H : ℝ → ℂ → Ω → ℝ}

/-- `F_{z,n+1} ∩ ⋂_{j ∈ D} E_{z,j}`; `E^n(z)` is the case `D = {1, …, n}`. -/
def perfEvs (H : ℝ → ℂ → Ω → ℝ) (α : ℝ) (n : ℕ) (z : ℂ) (D : Finset ℕ) : Set Ω :=
  perfF H z (n + 1) ∩ ⋂ j ∈ D, perfE H α z j

omit [MeasurableSpace Ω] in
lemma perfEn_eq_perfEvs (α : ℝ) (n : ℕ) (z : ℂ) : perfEn H α n z = perfEvs H α n z (Finset.Icc 1 n) :=
  rfl

lemma perfEps_antitone : Antitone perfEps := fun m n hmn => by
  unfold perfEps
  exact inv_anti₀ (by exact_mod_cast Nat.factorial_pos m) (by exact_mod_cast Nat.factorial_le hmn)

/-- lower end of the radius range of a key -/
def kA : Option ℕ → ℝ
  | none => 0
  | some j => perfEps (j + 1)

/-- upper end of the radius range (and the reference radius) of a key -/
def kB (n : ℕ) : Option ℕ → ℝ
  | none => perfEps (n + 1)
  | some j => perfEps j

/-- the radius set of a key -/
def kJ (n : ℕ) : Option ℕ → Set ℝ
  | none => Ioc 0 (perfEps (n + 1))
  | some j => Icc (perfEps (j + 1)) (perfEps j)

/-- the drift of a key -/
def kF (α : ℝ) : Option ℕ → ℝ → ℝ
  | none => fun _ => 0
  | some j => fun ε => α * (Real.log ε⁻¹ - Real.log (perfEps j)⁻¹)

/-- the tolerance of a key -/
def kG (n : ℕ) : Option ℕ → ℝ → ℝ
  | none => fun ε => Real.log ε⁻¹ - Real.log (perfEps (n + 1))⁻¹ + 1
  | some j => fun _ => Real.sqrt (Real.log (perfEps (j + 1))⁻¹ - Real.log (perfEps j)⁻¹)

omit [MeasurableSpace Ω] in
lemma annEv_none (α : ℝ) (n : ℕ) (z : ℂ) :
    annEv H z (kB n none) (kJ n none) (kF α none) (kG n none) = perfF H z (n + 1) := by
  ext ω; simp [annEv, perfF, kB, kJ, kF, kG]

omit [MeasurableSpace Ω] in
lemma annEv_some (α : ℝ) (n : ℕ) (z : ℂ) (j : ℕ) :
    annEv H z (kB n (some j)) (kJ n (some j)) (kF α (some j)) (kG n (some j)) = perfE H α z j := by
  ext ω; simp [annEv, perfE, kB, kJ, kF, kG]

omit [MeasurableSpace Ω] in
lemma annEv_key (α : ℝ) (n : ℕ) (z : ℂ) (k : Option ℕ) :
    annEv H z (kB n k) (kJ n k) (kF α k) (kG n k) =
      (match k with | none => perfF H z (n + 1) | some j => perfE H α z j) := by
  cases k
  · exact annEv_none α n z
  · exact annEv_some α n z _

/-- admissible keys: `F_{n+1}` and `E_j`, `1 ≤ j ≤ n` -/
def KValid (n : ℕ) : Option ℕ → Prop
  | none => True
  | some j => 1 ≤ j ∧ j ≤ n

lemma kB_pos (n : ℕ) (k : Option ℕ) : 0 < kB n k := by
  cases k <;> simp [kB, perfEps_pos]

lemma kA_le_kB {n : ℕ} {k : Option ℕ} (hk : KValid n k) : kA k ≤ kB n k := by
  cases k with
  | none => exact (kB_pos n none).le
  | some j =>
    simp only [kA, kB]
    rw [perfEps_succ]
    have : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    exact div_le_self (perfEps_pos j).le this

lemma kJ_sub {n : ℕ} {k : Option ℕ} : kJ n k ⊆ Icc (kA k) (kB n k) := by
  cases k with
  | none => exact fun t ht => ⟨ht.1.le, ht.2⟩
  | some j => exact fun t ht => ht

lemma kJ_ratClosed {n : ℕ} {k : Option ℕ} (hk : KValid n k) : RatClosed (kJ n k) := by
  cases k with
  | none => exact ratClosed_Ioc (perfEps_pos _)
  | some j =>
    refine ratClosed_Icc (perfEps_pos _) ?_
    rw [perfEps_succ]
    have : (1 : ℝ) < (j : ℝ) + 1 := by
      have : (1 : ℝ) ≤ j := by exact_mod_cast hk.1
      linarith
    exact div_lt_self (perfEps_pos j) this

lemma continuousOn_log_inv : ContinuousOn (fun ε : ℝ => Real.log ε⁻¹) (Ioi 0) := by
  simp only [Real.log_inv]
  exact (Real.continuousOn_log.mono fun t ht => ne_of_gt ht).neg

lemma kF_cont (α : ℝ) (k : Option ℕ) : ContinuousOn (kF α k) (Ioi 0) := by
  cases k with
  | none => exact continuousOn_const
  | some j => exact (continuousOn_log_inv.sub continuousOn_const).const_smul α

lemma kG_cont (n : ℕ) (k : Option ℕ) : ContinuousOn (kG n k) (Ioi 0) := by
  cases k with
  | none => exact (continuousOn_log_inv.sub continuousOn_const).add continuousOn_const
  | some j => exact continuousOn_const

/-- `k'` is an outer scale relative to `k`: its radius range lies above that of `k`. -/
def KOuter (n : ℕ) (k' k : Option ℕ) : Prop :=
  ∃ j', k' = some j' ∧ ((k = none ∧ j' ≤ n) ∨ ∃ j, k = some j ∧ j' < j)

lemma kB_le_kA {n : ℕ} {k' k : Option ℕ} (h : KOuter n k' k) : kB n k ≤ kA k' := by
  obtain ⟨j', rfl, h | ⟨j, rfl, h⟩⟩ := h
  · obtain ⟨rfl, hj⟩ := h
    exact (perfEps_antitone (by omega : j' + 1 ≤ n + 1))
  · exact perfEps_antitone (by omega : j' + 1 ≤ j)

lemma annSep_symm {c₁ c₂ : ℂ} {a₁ b₁ a₂ b₂ : ℝ} (h : AnnSep c₁ a₁ b₁ c₂ a₂ b₂) :
    AnnSep c₂ a₂ b₂ c₁ a₁ b₁ := by
  unfold AnnSep at *
  rw [norm_sub_rev c₂ c₁, add_comm b₂ b₁]
  rw [norm_sub_rev c₂ c₁] at h
  tauto

lemma annSep_same {n : ℕ} {z : ℂ} {k k' : Option ℕ} (hk : KValid n k) (hk' : KValid n k')
    (hne : k ≠ k') : AnnSep z (kA k) (kB n k) z (kA k') (kB n k') := by
  have key : ∀ {k k' : Option ℕ}, KOuter n k' k → AnnSep z (kA k) (kB n k) z (kA k') (kB n k') :=
    fun h => Or.inl (by simpa using kB_le_kA h)
  have hor : KOuter n k' k ∨ KOuter n k k' := by
    cases k with
    | none =>
      cases k' with
      | none => exact absurd rfl hne
      | some j' => exact Or.inl ⟨j', rfl, Or.inl ⟨rfl, hk'.2⟩⟩
    | some j =>
      cases k' with
      | none => exact Or.inr ⟨j, rfl, Or.inl ⟨rfl, hk.2⟩⟩
      | some j' =>
        have : j ≠ j' := fun e => hne (by rw [e])
        rcases lt_or_gt_of_ne this with h | h
        · exact Or.inr ⟨j, rfl, Or.inr ⟨j', rfl, h⟩⟩
        · exact Or.inl ⟨j', rfl, Or.inr ⟨j, rfl, h⟩⟩
  rcases hor with h | h
  · exact key h
  · exact annSep_symm (key h)

/-- the keys of `perfEvs … D` -/
def keysOf (D : Finset ℕ) : Finset (Option ℕ) := insert none (D.image some)

lemma mem_keysOf {D : Finset ℕ} {k : Option ℕ} :
    k ∈ keysOf D ↔ k = none ∨ ∃ j ∈ D, k = some j := by
  simp [keysOf, eq_comm]

omit [MeasurableSpace Ω] in
lemma iInter_keysOf (α : ℝ) (n : ℕ) (z : ℂ) (D : Finset ℕ) :
    (⋂ k ∈ keysOf D, annEv H z (kB n k) (kJ n k) (kF α k) (kG n k)) = perfEvs H α n z D := by
  simp only [keysOf, Finset.set_biInter_insert, Finset.set_biInter_finset_image, annEv_none,
    annEv_some, perfEvs]

lemma prod_keysOf (D : Finset ℕ) (f : Option ℕ → ℝ≥0∞) :
    ∏ k ∈ keysOf D, f k = f none * ∏ j ∈ D, f (some j) := by
  rw [keysOf, Finset.prod_insert (by simp), Finset.prod_image (fun a _ b _ h => Option.some.inj h)]

lemma keysOf_valid {n : ℕ} {D : Finset ℕ} (hD : ∀ j ∈ D, 1 ≤ j ∧ j ≤ n) {k : Option ℕ}
    (hk : k ∈ keysOf D) : KValid n k := by
  rcases mem_keysOf.1 hk with rfl | ⟨j, hj, rfl⟩
  · trivial
  · exact hD j hj

/-- One centre: product law of the events `F_{n+1}` and `E_j`, `j ∈ D`. -/
theorem perfEvs_prob_eq (hh : IsWholePlaneGFF h P) (hH : DFGPS.IsCircleAvgVersion h P H)
    (α : ℝ) (n : ℕ) (z : ℂ) (D : Finset ℕ) (hD : ∀ j ∈ D, 1 ≤ j ∧ j ≤ n) :
    P (perfEvs H α n z D) = P (perfF H z (n + 1)) * ∏ j ∈ D, P (perfE H α z j) := by
  have hv := fun k (hk : k ∈ keysOf D) => keysOf_valid hD hk
  have := annEv_prod hh hH (keysOf D) (fun _ => z) kA (kB n) (kJ n) (kF α) (kG n)
    (fun k _ => kB_pos n k) (fun k hk => kA_le_kB (hv k hk)) (fun k _ => kJ_sub)
    (fun k hk => kJ_ratClosed (hv k hk)) (fun k _ => kF_cont α k) (fun k _ => kG_cont n k)
    (fun k hk k' hk' hne => annSep_same (hv k hk) (hv k' hk') hne)
  rw [iInter_keysOf, prod_keysOf] at this
  rw [this, annEv_none]
  simp only [annEv_some]

/-- Two centres, with separated retained scales: the events are independent. -/
theorem perfEvs_pair_prob_eq (hh : IsWholePlaneGFF h P) (hH : DFGPS.IsCircleAvgVersion h P H)
    (α : ℝ) (n : ℕ) (z w : ℂ) (Dz Dw : Finset ℕ) (hDz : ∀ j ∈ Dz, 1 ≤ j ∧ j ≤ n)
    (hDw : ∀ j ∈ Dw, 1 ≤ j ∧ j ≤ n)
    (hcross : ∀ k ∈ keysOf Dz, ∀ k' ∈ keysOf Dw,
      AnnSep z (kA k) (kB n k) w (kA k') (kB n k')) :
    P (perfEvs H α n z Dz ∩ perfEvs H α n w Dw) =
      (P (perfF H z (n + 1)) * ∏ j ∈ Dz, P (perfE H α z j)) *
        (P (perfF H w (n + 1)) * ∏ j ∈ Dw, P (perfE H α w j)) := by
  classical
  have hvz := fun k (hk : k ∈ keysOf Dz) => keysOf_valid hDz hk
  have hvw := fun k (hk : k ∈ keysOf Dw) => keysOf_valid hDw hk
  set I : Finset (Bool × Option ℕ) :=
    (keysOf Dz).image (fun k => (true, k)) ∪ (keysOf Dw).image (fun k => (false, k)) with hI
  set cen : Bool × Option ℕ → ℂ := fun p => if p.1 then z else w with hcen
  have hv : ∀ p ∈ I, KValid n p.2 := by
    intro p hp
    rcases Finset.mem_union.1 hp with hp | hp <;>
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hp
    · exact hvz k hk
    · exact hvw k hk
  have hsep : ∀ p ∈ I, ∀ p' ∈ I, p ≠ p' →
      AnnSep (cen p) (kA p.2) (kB n p.2) (cen p') (kA p'.2) (kB n p'.2) := by
    intro p hp p' hp' hne
    rcases Finset.mem_union.1 hp with hp | hp <;> obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hp <;>
      rcases Finset.mem_union.1 hp' with hp' | hp' <;>
      obtain ⟨k', hk', rfl⟩ := Finset.mem_image.1 hp'
    · exact annSep_same (hvz k hk) (hvz k' hk') (fun e => hne (Prod.ext rfl e))
    · simpa [hcen] using hcross k hk k' hk'
    · simpa [hcen] using annSep_symm (hcross k' hk' k hk)
    · exact annSep_same (hvw k hk) (hvw k' hk') (fun e => hne (Prod.ext rfl e))
  have hmain := annEv_prod hh hH I cen (fun p => kA p.2) (fun p => kB n p.2) (fun p => kJ n p.2)
    (fun p => kF α p.2) (fun p => kG n p.2)
    (fun p hp => kB_pos n _) (fun p hp => kA_le_kB (hv p hp)) (fun p _ => kJ_sub)
    (fun p hp => kJ_ratClosed (hv p hp)) (fun p _ => kF_cont α _) (fun p _ => kG_cont n _) hsep
  have hdisj : Disjoint ((keysOf Dz).image (fun k => (true, k)))
      ((keysOf Dw).image (fun k => (false, k))) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨k', -, h'⟩ := Finset.mem_image.1 hp'
    simp at h'
  have e1 : (⋂ p ∈ I, annEv H (cen p) (kB n p.2) (kJ n p.2) (kF α p.2) (kG n p.2)) =
      perfEvs H α n z Dz ∩ perfEvs H α n w Dw := by
    have e : ∀ (A B : Finset (Bool × Option ℕ)) (F : Bool × Option ℕ → Set Ω),
        (⋂ p ∈ A ∪ B, F p) = (⋂ p ∈ A, F p) ∩ ⋂ p ∈ B, F p := by
      intro A B F
      ext ω
      simp only [mem_iInter, mem_inter_iff, Finset.mem_union, or_imp, forall_and]
    rw [hI, e, Finset.set_biInter_finset_image, Finset.set_biInter_finset_image]
    simp only [hcen, ite_true, Bool.false_eq_true, ite_false]
    rw [iInter_keysOf, iInter_keysOf]
  have e2 : ∏ p ∈ I, P (annEv H (cen p) (kB n p.2) (kJ n p.2) (kF α p.2) (kG n p.2)) =
      (P (perfF H z (n + 1)) * ∏ j ∈ Dz, P (perfE H α z j)) *
        (P (perfF H w (n + 1)) * ∏ j ∈ Dw, P (perfE H α w j)) := by
    simp only [hI]
    rw [Finset.prod_union hdisj, Finset.prod_image (fun a _ b _ h => (Prod.mk.inj h).2),
      Finset.prod_image (fun a _ b _ h => (Prod.mk.inj h).2)]
    simp only [hcen, ite_true, Bool.false_eq_true, ite_false]
    rw [prod_keysOf, prod_keysOf, annEv_none, annEv_none]
    simp only [annEv_some]
  rw [← e1, hmain, e2]

end LQGMetricKPZ.Internal
