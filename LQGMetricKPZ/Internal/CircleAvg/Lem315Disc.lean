import LQGMetricKPZ.Internal.CircleAvg.Lem315Net

/-!
# Packet G2: GHM15 Lemma 3.15, failure probability of the discrete-good event

`discrete_fail_prob` (`ghm15:lem3.15#route-pairfree`, `#pairfree-union`): for a whole-plane GFF, a
version `H`, `R > 0`, `r ∈ (0,1)` and `C ≥ 0`, there is `δ0` such that for `δ ≤ δ0` the event
`{ModBound with constant C} ∩ {¬ DEvent H R r δ}` has probability `≤ (2A+1) δ²`, `A = 4 (2R+5)²`.
The net has `≲ δ^(-3)` points, the same-centre terms give `δ^5` each (Brownian tail with
`a² = 10 r`) and the same-scale pair terms are `exp(-c (log δ⁻¹)²)` each.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory LQGMetric LQGMetric.DFGPS Filter Topology
open scoped NNReal ENNReal

namespace LQGMetricKPZ.Internal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {h : Ω → DistC}
  {H : ℝ → ℂ → Ω → ℝ}

/-- Size of the net: `#net ≤ A / δ^3`, `A = 4 (2R+5)^2`. -/
lemma card_net_le {R δ : ℝ} (hR : 0 < R) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ((netPts (netMesh δ) (⌈R / netMesh δ⌉₊ + 1)).card : ℝ) ≤ 4 * (2 * R + 5) ^ 2 / δ ^ 3 := by
  have hs := netMesh_pos hδ0
  have h32 := rpow_three_halves_le hδ0 hδ1
  have hs1 : netMesh δ ≤ 1 := by
    unfold netMesh; linarith [h32.trans hδ1.le]
  have hs2 : netMesh δ ^ 2 = δ ^ 3 / 4 := by
    unfold netMesh
    rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hδ0.le]
    norm_num
  have hc := card_netPts_le (netMesh δ) (⌈R / netMesh δ⌉₊ + 1)
  have hc' : ((netPts (netMesh δ) (⌈R / netMesh δ⌉₊ + 1)).card : ℝ) ≤
      (2 * ((⌈R / netMesh δ⌉₊ + 1 : ℕ) : ℝ) + 1) ^ 2 := by exact_mod_cast hc
  refine hc'.trans ?_
  have hceil : (⌈R / netMesh δ⌉₊ : ℝ) ≤ R / netMesh δ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h5 : 5 ≤ 5 / netMesh δ := by rw [le_div_iff₀ hs]; linarith
  have hb : 2 * ((⌈R / netMesh δ⌉₊ + 1 : ℕ) : ℝ) + 1 ≤ (2 * R + 5) / netMesh δ := by
    push_cast
    have : (2 * R + 5) / netMesh δ = 2 * (R / netMesh δ) + 5 / netMesh δ := by ring
    rw [this]; linarith
  have hnn : 0 ≤ 2 * ((⌈R / netMesh δ⌉₊ + 1 : ℕ) : ℝ) + 1 := by positivity
  calc (2 * ((⌈R / netMesh δ⌉₊ + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ ((2 * R + 5) / netMesh δ) ^ 2 :=
        pow_le_pow_left₀ hnn hb 2
    _ = 4 * (2 * R + 5) ^ 2 / δ ^ 3 := by
      rw [div_pow, hs2]; field_simp

/-- **Failure probability of the discrete-good event** (`ghm15:lem3.15#route-pairfree`): on the
modulus event, for small `δ` the discrete-good event fails with probability `≪ δ²`. -/
theorem discrete_fail_prob (hh : IsWholePlaneGFF h P) (hH : IsCircleAvgVersion h P H)
    {R r C : ℝ} (hR : 0 < R) (hr0 : 0 < r) (hr1 : r < 1) (hC : 0 ≤ C) :
    ∃ δ0 : ℝ, 0 < δ0 ∧ δ0 < 1 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ0 →
      P ({ω | ModBound H (R + 1) (1 / 3) C ω} ∩ {ω | ¬ DEvent H R r δ ω}) ≤
        ENNReal.ofReal ((2 * (4 * (2 * R + 5) ^ 2) + 1) * δ ^ 2) := by
  classical
  set a := Real.sqrt (10 * r) with ha
  have ha0 : 0 < a := Real.sqrt_pos.2 (by positivity)
  have ha2 : a ^ 2 = 10 * r := Real.sq_sqrt (by positivity)
  set A : ℝ := 4 * (2 * R + 5) ^ 2 with hA
  have hA0 : 0 < A := by positivity
  obtain ⟨L0, hL01, hL0⟩ := exp_decay_eventually (c := a ^ 2 / 64) (by positivity)
    (2 * A ^ 2) (by positivity)
  set Lmin := max L0 (4 * C / a) with hLmin
  have hLmin1 : 1 ≤ Lmin := hL01.trans (le_max_left _ _)
  refine ⟨Real.exp (-Lmin), Real.exp_pos _, Real.exp_lt_one_iff.2 (by linarith), fun δ hδ0 hδ => ?_⟩
  have hδ1 : δ < 1 := hδ.trans_lt (Real.exp_lt_one_iff.2 (by linarith))
  set L := Real.log δ⁻¹ with hLdef
  have hLneg : L = -Real.log δ := by rw [hLdef, Real.log_inv]
  have hLge : Lmin ≤ L := by
    have := Real.log_le_log hδ0 hδ
    rw [Real.log_exp] at this
    linarith
  have hL1 : 1 ≤ L := hLmin1.trans hLge
  have hδexp : δ = Real.exp (-L) := by
    rw [hLneg, neg_neg, Real.exp_log hδ0]
  have hδpow : ∀ n : ℕ, δ ^ n = Real.exp (-(n * L)) := by
    intro n
    rw [hδexp, ← Real.exp_nat_mul]; congr 1; ring
  have hC4 : 4 * C ≤ a * L := by
    have h1 : 4 * C / a ≤ L := (le_max_right _ _).trans hLge
    rw [div_le_iff₀ ha0] at h1; linarith
  have hL0' := hL0 L ((le_max_left _ _).trans hLge)
  set N : ℕ := ⌈R / netMesh δ⌉₊ + 1 with hNdef
  have hN : R / netMesh δ + 1 ≤ N := by
    rw [hNdef]; push_cast; linarith [Nat.le_ceil (R / netMesh δ)]
  set net := netPts (netMesh δ) N with hnet
  have hcard : (net.card : ℝ) ≤ A / δ ^ 3 := card_net_le hR hδ0 hδ1
  set pairs : Finset (ℂ × ℂ) := (net ×ˢ net).filter (fun p => ‖p.2 - p.1‖ ≤ 4 * δ) with hpairs
  have hpcard : (pairs.card : ℝ) ≤ (A / δ ^ 3) ^ 2 := by
    have : pairs.card ≤ net.card ^ 2 := by
      calc pairs.card ≤ (net ×ˢ net).card := Finset.card_filter_le _ _
        _ = net.card ^ 2 := by rw [Finset.card_product, sq]
    have h' : (pairs.card : ℝ) ≤ (net.card : ℝ) ^ 2 := by exact_mod_cast this
    exact h'.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2)
  -- the covering
  have hsub : {ω | ModBound H (R + 1) (1 / 3) C ω} ∩ {ω | ¬ DEvent H R r δ ω} ⊆
      (⋃ p ∈ pairs, {ω | a * L / 2 ≤ |H δ p.2 ω - H δ p.1 ω|}) ∪
        (⋃ z' ∈ net, {ω | a * L ≤ |H δ z' ω - H (δ ^ (1 - r)) z' ω|}) := by
    rintro ω ⟨hM, hD⟩
    by_contra hcon
    rw [Set.mem_union, not_or] at hcon
    obtain ⟨hc1, hc2⟩ := hcon
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hc1 hc2
    refine hD (dEvent_of_good hr0 hr1 hδ0 hδ1 hC hC4 hM hN ?_ ?_)
    · intro z' hz' w' hw' hzw
      exact hc1 (z', w') (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hz', hw'⟩, hzw⟩)
    · intro z' hz'
      exact hc2 z' hz'
  have hE1 : P (⋃ p ∈ pairs, {ω | a * L / 2 ≤ |H δ p.2 ω - H δ p.1 ω|}) ≤
      ENNReal.ofReal (δ ^ 2) := by
    refine (measure_biUnion_finset_le pairs _).trans ?_
    have hterm : ∀ p ∈ pairs, P {ω | a * L / 2 ≤ |H δ p.2 ω - H δ p.1 ω|} ≤
        ENNReal.ofReal (2 * Real.exp (-(a * L / 2) ^ 2 / (2 * 8))) := fun p hp =>
      circleAvg_sameScale_tail hh hH hδ0 (Finset.mem_filter.1 hp).2 (by positivity)
    refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
    rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    set E : ℝ := Real.exp L with hE
    have hE0 : 0 < E := Real.exp_pos _
    have hδE : δ = E⁻¹ := by rw [hδexp, Real.exp_neg]
    set X : ℝ := Real.exp (-(a ^ 2 / 64 * L ^ 2)) with hX
    have hX0 : 0 < X := Real.exp_pos _
    have hexpArg : -(a * L / 2) ^ 2 / (2 * 8) = -(a ^ 2 / 64 * L ^ 2) := by ring
    have h8 : Real.exp (8 * L - a ^ 2 / 64 * L ^ 2) = E ^ 8 * X := by
      rw [sub_eq_add_neg, Real.exp_add, hE, ← Real.exp_nat_mul]
      norm_num
      exact hX.symm
    rw [h8] at hL0'
    have key : 2 * A ^ 2 * (E ^ 8 * X) ≤ 1 := hL0'
    rw [hexpArg]
    calc (pairs.card : ℝ) * (2 * X) ≤ (A / δ ^ 3) ^ 2 * (2 * X) := by gcongr
      _ = (2 * A ^ 2 * (E ^ 8 * X)) * δ ^ 2 := by
        rw [hδE]; field_simp
      _ ≤ 1 * δ ^ 2 := by gcongr
      _ = δ ^ 2 := one_mul _
  have hE2 : P (⋃ z' ∈ net, {ω | a * L ≤ |H δ z' ω - H (δ ^ (1 - r)) z' ω|}) ≤
      ENNReal.ofReal (2 * A * δ ^ 2) := by
    refine (measure_biUnion_finset_le net _).trans ?_
    have hterm : ∀ z' ∈ net, P {ω | a * L ≤ |H δ z' ω - H (δ ^ (1 - r)) z' ω|} ≤
        ENNReal.ofReal (2 * δ ^ (a ^ 2 / (2 * r))) := fun z' _ =>
      circleAvg_sameCentre_tail hh hH hδ0 hδ1 hr0 hr1 ha0 z'
    refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
    rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 : δ ^ (a ^ 2 / (2 * r)) = δ ^ 5 := by
      have : a ^ 2 / (2 * r) = ((5 : ℕ) : ℝ) := by rw [ha2]; field_simp; norm_num
      rw [this, Real.rpow_natCast]
    rw [h5]
    calc (net.card : ℝ) * (2 * δ ^ 5) ≤ A / δ ^ 3 * (2 * δ ^ 5) := by gcongr
      _ = 2 * A * δ ^ 2 := by field_simp
  calc _ ≤ P _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (δ ^ 2) + ENNReal.ofReal (2 * A * δ ^ 2) := add_le_add hE1 hE2
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

end LQGMetricKPZ.Internal
