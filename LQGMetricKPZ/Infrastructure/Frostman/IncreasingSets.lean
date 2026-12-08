import LQGMetricKPZ.Infrastructure.Frostman.NetContent

/-!
# The increasing sets lemma for the dyadic net content

If `E₀ ⊆ E₁ ⊆ …` then `netContent d (⋃ Eᵢ) = ⨆ netContent d Eᵢ`.  The proof follows
`review/plans/frostman-borel-design.md` §2: near optimal disjoint covers `𝒟ᵢ` of `Eᵢ` are
constructed inductively so that each square of `𝒟ᵢ` lies in a square of `𝒟ᵢ₊₁` (the
*coarsening step* `exists_coarsening`), and the squares that are eventually in all `𝒟ⱼ` form a
cover of `⋃ Eᵢ` of cost at most the limit (`exists_limit_family`).
-/

namespace LQGMetricKPZ

open MeasureTheory
open scoped ENNReal

namespace Frostman
namespace Net

/-- The net content of `E` is at most the sum of the net contents of its traces on a family of
squares covering `E`. -/
lemma netContent_le_tsum_trace (d : ℝ) {E : Set ℂ} {𝒟 : Set Sq} (h : E ⊆ ⋃ q ∈ 𝒟, sq q) :
    netContent d E ≤ ∑' Q, 𝒟.indicator (fun Q => netContent d (E ∩ sq Q)) Q := by
  rw [← tsum_subtype 𝒟 (fun Q => netContent d (E ∩ sq Q))]
  calc netContent d E ≤ netContent d (⋃ Q : 𝒟, E ∩ sq Q) := by
        apply measure_mono
        intro x hx
        obtain ⟨Q, hQ, hxQ⟩ := Set.mem_iUnion₂.1 (h hx)
        exact Set.mem_iUnion.2 ⟨⟨Q, hQ⟩, hx, hxQ⟩
    _ ≤ _ := measure_iUnion_le _

/-- **Coarsening step.**  Given a disjoint family `𝒟` and a cover `𝒞` of `E' ⊇ E`, the maximal
squares `𝒟'` of `𝒟 ∪ 𝒞` form a disjoint cover of `E'` each of whose squares contains a square of
`𝒟` or `𝒞`, every square of `𝒟` lies in a square of `𝒟'`, and
`cost 𝒟' + ∑_{Q ∈ 𝒟} M(E ∩ Q) ≤ cost 𝒞 + cost 𝒟`. -/
lemma exists_coarsening (d : ℝ) {E E' : Set ℂ} {𝒟 𝒞 : Set Sq} (hD : Disj 𝒟)
    (hC : E' ⊆ ⋃ q ∈ 𝒞, sq q) (hEE' : E ⊆ E') :
    ∃ 𝒟' : Set Sq, Disj 𝒟' ∧ E' ⊆ ⋃ q ∈ 𝒟', sq q ∧ (∀ Q ∈ 𝒟, ∃ Q' ∈ 𝒟', sq Q ⊆ sq Q') ∧
      cost d 𝒟' + ∑' Q, 𝒟.indicator (fun Q => netContent d (E ∩ sq Q)) Q ≤
        cost d 𝒞 + cost d 𝒟 := by
  classical
  set 𝒟' : Set Sq := maxSet (𝒟 ∪ 𝒞) with h𝒟'
  set T2 : Set Sq := {Q | Q ∈ 𝒟 ∧ ∀ C ∈ 𝒞, ¬ sq Q ⊆ sq C} with hT2
  refine ⟨𝒟', disj_maxSet _, ?_, ?_, ?_⟩
  · rw [h𝒟', iUnion_maxSet]
    exact hC.trans (Set.biUnion_subset_biUnion_left Set.subset_union_right)
  · intro Q hQ
    exact exists_maxSet (Set.mem_union_left _ hQ)
  -- the cost estimate
  have hT2D : T2 ⊆ 𝒟 := fun Q hQ => hQ.1
  have hT2𝒞 : ∀ Q ∈ T2, Q ∉ 𝒞 := fun Q hQ h𝒞 => hQ.2 Q h𝒞 Set.Subset.rfl
  -- (1) squares of `𝒟'` outside `𝒞` are in `T2`
  have h1 : 𝒟' ⊆ (𝒟' ∩ 𝒞) ∪ T2 := by
    intro q hq
    by_cases h𝒞 : q ∈ 𝒞
    · exact Or.inl ⟨hq, h𝒞⟩
    · right
      have hq𝒟 : q ∈ 𝒟 := by
        rcases hq.1 with h | h
        · exact h
        · exact absurd h h𝒞
      refine ⟨hq𝒟, fun C hC' hsub => h𝒞 ?_⟩
      have := hq.2 C (Set.mem_union_right _ hC') hsub
      exact this ▸ hC'
  have h2 : cost d 𝒟' ≤ cost d (𝒟' ∩ 𝒞) + cost d T2 :=
    (cost_mono d h1).trans (cost_union_le d _ _)
  -- (2) trace bound for squares of `T2`
  set 𝒞Q : Sq → Set Sq := fun Q => {C | C ∈ 𝒞 ∧ sq C ⊆ sq Q} with h𝒞Q
  have hZ : ∀ Q ∈ T2, netContent d (E ∩ sq Q) ≤ cost d (𝒞Q Q) := by
    intro Q hQ
    apply netContent_le_cost
    intro x ⟨hxE, hxQ⟩
    obtain ⟨C, hCC, hxC⟩ := Set.mem_iUnion₂.1 (hC (hEE' hxE))
    refine Set.mem_iUnion₂.2 ⟨C, ⟨hCC, ?_⟩, hxC⟩
    have hnd : ¬ Disjoint (sq Q) (sq C) := Set.not_disjoint_iff.2 ⟨x, hxQ, hxC⟩
    rcases sq_subset_or_subset hnd with h | h
    · exact absurd h (hQ.2 C hCC)
    · exact h
  -- (3) the subfamilies `𝒞Q Q` are disjoint from each other and from `𝒟' ∩ 𝒞`
  set g : Sq → Sq → ℝ≥0∞ := fun C Q => if (Q ∈ T2 ∧ C ∈ 𝒞 ∧ sq C ⊆ sq Q) then wt d C else 0
    with hg
  have hF1 : ∀ Q, T2.indicator (fun Q => cost d (𝒞Q Q)) Q = ∑' C, g C Q := by
    intro Q
    by_cases hQ : Q ∈ T2
    · simp only [Set.indicator_of_mem hQ, cost]
      refine tsum_congr fun C => ?_
      by_cases hc : C ∈ 𝒞 ∧ sq C ⊆ sq Q
      · simp [Set.indicator, hg, h𝒞Q, hc, hQ]
      · simp [Set.indicator, hg, h𝒞Q, hQ, hc]
    · simp [hg, hQ]
  have hF2 : ∀ C, ∑' Q, g C Q ≤ (if C ∈ 𝒞 ∧ C ∉ 𝒟' then wt d C else 0) := by
    intro C
    by_cases hc : C ∈ 𝒞
    swap
    · simp [hg, hc]
    by_cases hex : ∃ Q0 ∈ T2, sq C ⊆ sq Q0
    swap
    · push Not at hex
      have : ∀ Q, g C Q = 0 := fun Q => by
        simp only [hg]
        exact ite_eq_right_iff.2 fun h => absurd h.2.2 (hex Q h.1)
      simp [this]
    obtain ⟨Q0, hQ0, hsub0⟩ := hex
    rw [tsum_eq_single Q0]
    · have hnot : C ∉ 𝒟' := by
        intro hC𝒟'
        have := hC𝒟'.2 Q0 (Set.mem_union_left _ hQ0.1) hsub0
        subst this
        exact hT2𝒞 _ hQ0 hc
      simp [hg, hQ0, hc, hsub0, hnot]
    · intro Q hQne
      simp only [hg]
      refine ite_eq_right_iff.2 ?_
      rintro ⟨hQ, -, hsub⟩
      obtain ⟨z, hz⟩ := sq_nonempty C
      exact absurd (hsub0 hz) (Set.disjoint_left.1 (hD hQ.1 hQ0.1 hQne) (hsub hz))
  have h3 : cost d (𝒟' ∩ 𝒞) + ∑' Q, T2.indicator (fun Q => cost d (𝒞Q Q)) Q ≤ cost d 𝒞 := by
    simp only [hF1]
    rw [ENNReal.tsum_comm]
    unfold cost
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun C => ?_
    calc (𝒟' ∩ 𝒞).indicator (wt d) C + ∑' Q, g C Q
        ≤ (𝒟' ∩ 𝒞).indicator (wt d) C + (if C ∈ 𝒞 ∧ C ∉ 𝒟' then wt d C else 0) :=
          add_le_add le_rfl (hF2 C)
      _ ≤ 𝒞.indicator (wt d) C := by
          by_cases h𝒞 : C ∈ 𝒞 <;> by_cases h𝒟 : C ∈ 𝒟' <;>
            simp [Set.indicator, h𝒞, h𝒟]
  -- (4) pointwise comparison on `𝒟`
  have h4 : ∑' Q, 𝒟.indicator (fun Q => netContent d (E ∩ sq Q)) Q + cost d T2 ≤
      ∑' Q, T2.indicator (fun Q => cost d (𝒞Q Q)) Q + cost d 𝒟 := by
    unfold cost
    rw [← ENNReal.tsum_add, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun Q => ?_
    by_cases hQT : Q ∈ T2
    · have hQ𝒟 := hT2D hQT
      simp only [Set.indicator_of_mem hQT, Set.indicator_of_mem hQ𝒟]
      exact add_le_add (hZ Q hQT) le_rfl
    · by_cases hQ𝒟 : Q ∈ 𝒟
      · simp only [Set.indicator_of_notMem hQT, Set.indicator_of_mem hQ𝒟, zero_add, add_zero]
        exact ((measure_mono Set.inter_subset_right).trans
          ((netContent_le_pre d _).trans (pre_sq d Q).le))
      · simp [Set.indicator_of_notMem hQT, Set.indicator_of_notMem hQ𝒟]
  set S := ∑' Q, 𝒟.indicator (fun Q => netContent d (E ∩ sq Q)) Q with hS
  set U := ∑' Q, T2.indicator (fun Q => cost d (𝒞Q Q)) Q with hU
  calc cost d 𝒟' + S ≤ (cost d (𝒟' ∩ 𝒞) + cost d T2) + S := add_le_add h2 le_rfl
    _ = cost d (𝒟' ∩ 𝒞) + (S + cost d T2) := by ring
    _ ≤ cost d (𝒟' ∩ 𝒞) + (U + cost d 𝒟) := add_le_add le_rfl h4
    _ = (cost d (𝒟' ∩ 𝒞) + U) + cost d 𝒟 := by ring
    _ ≤ cost d 𝒞 + cost d 𝒟 := add_le_add h3 le_rfl

/-- **Limit step.**  Disjoint covers `𝒟 i` of an increasing sequence `E i`, each square of `𝒟 i`
lying in a square of `𝒟 (i + 1)` and each of cost `≤ B`, yield a cover of `⋃ E i` of cost
`≤ B` (the squares that eventually belong to every `𝒟 j`). -/
lemma exists_limit_family (d : ℝ) {E : ℕ → Set ℂ} {𝒟 : ℕ → Set Sq} {B : ℝ≥0∞}
    (hcov : ∀ i, E i ⊆ ⋃ q ∈ 𝒟 i, sq q)
    (hnest : ∀ i, ∀ Q ∈ 𝒟 i, ∃ Q' ∈ 𝒟 (i + 1), sq Q ⊆ sq Q')
    (hcost : ∀ i, cost d (𝒟 i) ≤ B) :
    ∃ 𝒜 : Set Sq, (⋃ i, E i) ⊆ ⋃ q ∈ 𝒜, sq q ∧ cost d 𝒜 ≤ B := by
  classical
  refine ⟨{q | ∀ᶠ j in Filter.atTop, q ∈ 𝒟 j}, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
    have hex : ∃ n : ℕ, ∃ j, i ≤ j ∧ ∃ Q ∈ 𝒟 j, x ∈ sq Q ∧ Q.1 = n := by
      obtain ⟨Q, hQ, hxQ⟩ := Set.mem_iUnion₂.1 (hcov i hi)
      exact ⟨Q.1, i, le_rfl, Q, hQ, hxQ, rfl⟩
    obtain ⟨J, hJ, Q, hQ, hxQ, hlev⟩ := Nat.find_spec hex
    have hstay : ∀ m, Q ∈ 𝒟 (J + m) := by
      intro m
      induction m with
      | zero => exact hQ
      | succ m ih =>
        obtain ⟨Q', hQ', hsub⟩ := hnest _ Q ih
        have h1 : Q'.1 ≤ Q.1 := level_le_of_subset hsub
        have h2 : Nat.find hex ≤ Q'.1 :=
          Nat.find_min' hex ⟨J + (m + 1), by omega, Q', hQ', hsub hxQ, rfl⟩
        have : Q = Q' := eq_of_subset_of_level_eq hsub (by omega)
        rw [this]
        exact hQ'
    refine Set.mem_iUnion₂.2 ⟨Q, ?_, hxQ⟩
    refine Filter.eventually_atTop.2 ⟨J, fun j hj => ?_⟩
    have := hstay (j - J)
    rwa [Nat.add_sub_cancel' hj] at this
  · unfold cost
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun F => ?_
    have hev : ∀ᶠ j in Filter.atTop, ∀ q ∈ F, q ∈ {q | ∀ᶠ j in Filter.atTop, q ∈ 𝒟 j} → q ∈ 𝒟 j :=
      (Filter.eventually_all_finset F).2 fun q _ => by
        by_cases hq : q ∈ {q | ∀ᶠ j in Filter.atTop, q ∈ 𝒟 j}
        · exact hq.mono fun j hj _ => hj
        · exact Filter.Eventually.of_forall fun j h => absurd h hq
    obtain ⟨j, hj⟩ := hev.exists
    calc ∑ q ∈ F, {q | ∀ᶠ j in Filter.atTop, q ∈ 𝒟 j}.indicator (wt d) q
        ≤ ∑ q ∈ F, (𝒟 j).indicator (wt d) q := by
          refine Finset.sum_le_sum fun q hq => ?_
          by_cases h : q ∈ {q | ∀ᶠ j in Filter.atTop, q ∈ 𝒟 j}
          · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hj q hq h)]
          · rw [Set.indicator_of_notMem h]; exact zero_le
      _ ≤ ∑' q, (𝒟 j).indicator (wt d) q := ENNReal.sum_le_tsum F
      _ ≤ B := hcost j

end Net
end Frostman

/-- **Increasing sets lemma** for the dyadic net content, valid for every real exponent. -/
theorem netContent_iUnion_of_monotone_real (d : ℝ) {E : ℕ → Set ℂ} (hE : Monotone E) :
    netContent d (⋃ i, E i) = ⨆ i, netContent d (E i) := by
  open Frostman.Net in
  apply le_antisymm
  swap
  · exact iSup_le fun i => measure_mono (Set.subset_iUnion E i)
  set L : ℝ≥0∞ := ⨆ i, netContent d (E i) with hL
  by_cases hLtop : L = ⊤
  · rw [hLtop]; exact le_top
  have hML : ∀ i, netContent d (E i) ≤ L := fun i => le_iSup (fun i => netContent d (E i)) i
  have hMfin : ∀ i, netContent d (E i) ≠ ⊤ := fun i => ne_top_of_le_ne_top hLtop (hML i)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨δ, hδpos, hδsum⟩ := ENNReal.exists_pos_sum_of_countable
    (ENNReal.coe_ne_zero.2 hε.ne') ℕ
  -- near optimal covers
  have hnear : ∀ i, ∃ 𝒞 : Set Sq, E i ⊆ ⋃ q ∈ 𝒞, sq q ∧
      cost d 𝒞 ≤ netContent d (E i) + δ i := by
    intro i
    have hlt : netContent d (E i) < netContent d (E i) + δ i :=
      ENNReal.lt_add_right (hMfin i) (by exact_mod_cast (hδpos i).ne')
    have hlt2 : (⨅ (𝒜 : Set Sq) (_ : E i ⊆ ⋃ q ∈ 𝒜, sq q), cost d 𝒜) <
        netContent d (E i) + δ i := by
      rw [← netContent_eq_iInf]; exact hlt
    obtain ⟨𝒞, h𝒞⟩ := iInf_lt_iff.1 hlt2
    obtain ⟨hc, h𝒞⟩ := iInf_lt_iff.1 h𝒞
    exact ⟨𝒞, hc, h𝒞.le⟩
  choose 𝒞 h𝒞cov h𝒞cost using hnear
  set η : ℕ → ℝ≥0∞ := fun i => ∑ j ∈ Finset.range (i + 1), (δ j : ℝ≥0∞) with hη
  have hηle : ∀ i, η i ≤ ε := fun i =>
    (ENNReal.sum_le_tsum _).trans hδsum.le
  -- the invariant
  let P : ℕ → Set Sq → Prop := fun i 𝒟 =>
    Disj 𝒟 ∧ E i ⊆ ⋃ q ∈ 𝒟, sq q ∧ cost d 𝒟 ≤ netContent d (E i) + η i
  have hbase : ∃ 𝒟, P 0 𝒟 := by
    refine ⟨maxSet (𝒞 0), disj_maxSet _, ?_, ?_⟩
    · rw [iUnion_maxSet]; exact h𝒞cov 0
    · calc cost d (maxSet (𝒞 0)) ≤ cost d (𝒞 0) := cost_mono d (maxSet_subset _)
        _ ≤ _ := by simpa [hη] using h𝒞cost 0
  have hstep : ∀ i (𝒟 : Set Sq), P i 𝒟 →
      ∃ 𝒟' : Set Sq, P (i + 1) 𝒟' ∧ ∀ Q ∈ 𝒟, ∃ Q' ∈ 𝒟', sq Q ⊆ sq Q' := by
    intro i 𝒟 ⟨hD, hcov, hcost⟩
    obtain ⟨𝒟', hD', hcov', hnest, hineq⟩ :=
      exists_coarsening d hD (h𝒞cov (i + 1)) (hE (Nat.le_succ i))
    refine ⟨𝒟', ⟨hD', hcov', ?_⟩, hnest⟩
    have h1 : netContent d (E i) ≤ ∑' Q, 𝒟.indicator (fun Q => netContent d (E i ∩ sq Q)) Q :=
      netContent_le_tsum_trace d hcov
    have h2 : cost d 𝒟' + netContent d (E i) ≤
        (netContent d (E (i + 1)) + η (i + 1)) + netContent d (E i) := by
      calc cost d 𝒟' + netContent d (E i)
          ≤ cost d 𝒟' + ∑' Q, 𝒟.indicator (fun Q => netContent d (E i ∩ sq Q)) Q :=
            add_le_add le_rfl h1
        _ ≤ cost d (𝒞 (i + 1)) + cost d 𝒟 := hineq
        _ ≤ (netContent d (E (i + 1)) + δ (i + 1)) + (netContent d (E i) + η i) :=
            add_le_add (h𝒞cost _) hcost
        _ = (netContent d (E (i + 1)) + η (i + 1)) + netContent d (E i) := by
            have : η (i + 1) = η i + δ (i + 1) := by
              simp only [hη]; rw [Finset.sum_range_succ _ (i + 1)]
            rw [this]; ring
    exact (ENNReal.add_le_add_iff_right (hMfin i)).1 h2
  choose! step hstepP hstepN using hstep
  obtain ⟨𝒟₀, h𝒟₀⟩ := hbase
  let seq : ℕ → Set Sq := fun i => Nat.rec 𝒟₀ (fun i 𝒟 => step i 𝒟) i
  have hseqP : ∀ i, P i (seq i) := by
    intro i
    induction i with
    | zero => exact h𝒟₀
    | succ i ih => exact hstepP i _ ih
  have hseqN : ∀ i, ∀ Q ∈ seq i, ∃ Q' ∈ seq (i + 1), sq Q ⊆ sq Q' :=
    fun i => hstepN i _ (hseqP i)
  obtain ⟨𝒜, h𝒜cov, h𝒜cost⟩ := exists_limit_family d (E := E) (𝒟 := seq) (B := L + ε)
    (fun i => (hseqP i).2.1) hseqN
    (fun i => (hseqP i).2.2.trans (add_le_add (hML i) (hηle i)))
  exact (netContent_le_cost h𝒜cov).trans h𝒜cost

/-- **Increasing sets lemma** for the dyadic net content: for an increasing sequence of arbitrary
sets, the net content of the union is the supremum of the net contents. -/
theorem netContent_iUnion_of_monotone {d : ℝ} (_hd : 0 < d) {E : ℕ → Set ℂ} (hE : Monotone E) :
    netContent d (⋃ i, E i) = ⨆ i, netContent d (E i) :=
  netContent_iUnion_of_monotone_real d hE

end LQGMetricKPZ
