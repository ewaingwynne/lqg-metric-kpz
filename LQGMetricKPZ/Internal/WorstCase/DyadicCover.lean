import LQGMetricKPZ.Infrastructure.Frostman.NetContent
import LQGMetricKPZ.Infrastructure.Frostman.HContent
import LQGMetricKPZ.Internal.Tiling.Basic

/-!
# Dyadic covers of a Euclidean-null set (S2 G7)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal.WC

open LQGMetricKPZ MeasureTheory Set Finset
open scoped ENNReal

lemma netContent_eq_zero_of_hausdorff {x : ℝ} (hx : 0 < x) {X : Set ℂ} (hX : X ⊆ unitSq)
    (h0 : μH[x] X = 0) : netContent x X = 0 := by
  have hc : hContent x X = 0 := le_antisymm ((hContent_le_hausdorffMeasure hx X).trans h0.le) bot_le
  have hcov : X ⊆ ⋃ k ∈ ({(0, 0), (0, 1), (1, 0), (1, 1)} : Finset (ℤ × ℤ)),
      (X ∩ Frostman.dSq 0 k) := by
    intro z hz
    have hz' := mem_unitSq.1 (hX hz)
    have h1 : (0 : ℤ) ≤ ⌊z.re⌋ := Int.floor_nonneg.2 hz'.1
    have h2 : (0 : ℤ) ≤ ⌊z.im⌋ := Int.floor_nonneg.2 hz'.2.2.1
    have h3 : ⌊z.re⌋ ≤ 1 := by
      have := Int.floor_le_floor (R := ℝ) hz'.2.1; simpa using this
    have h4 : ⌊z.im⌋ ≤ 1 := by
      have := Int.floor_le_floor (R := ℝ) hz'.2.2.2; simpa using this
    simp only [mem_iUnion, mem_inter_iff, Frostman.mem_dSq, Frostman.idx, pow_zero, one_mul,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨(⌊z.re⌋, ⌊z.im⌋), ?_, hz, rfl⟩
    have : ⌊z.re⌋ = 0 ∨ ⌊z.re⌋ = 1 := by omega
    have : ⌊z.im⌋ = 0 ∨ ⌊z.im⌋ = 1 := by omega
    rcases ‹⌊z.re⌋ = 0 ∨ ⌊z.re⌋ = 1› with h | h <;> rcases this with h' | h' <;> simp [h, h']
  refine le_antisymm ?_ bot_le
  calc netContent x X ≤ netContent x (⋃ k ∈ ({(0, 0), (0, 1), (1, 0), (1, 1)} : Finset (ℤ × ℤ)),
        (X ∩ Frostman.dSq 0 k)) := measure_mono hcov
    _ ≤ ∑ k ∈ ({(0, 0), (0, 1), (1, 0), (1, 1)} : Finset (ℤ × ℤ)),
        netContent x (X ∩ Frostman.dSq 0 k) := measure_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ ({(0, 0), (0, 1), (1, 0), (1, 1)} : Finset (ℤ × ℤ)), 0 := by
        refine Finset.sum_le_sum fun k _ => ?_
        refine (netContent_le_hContent hx k inter_subset_right).trans ?_
        have : hContent x (X ∩ Frostman.dSq 0 k) = 0 :=
          le_antisymm (hc ▸ measure_mono inter_subset_left) bot_le
        rw [this, mul_zero]
    _ = 0 := by simp


/-- clamp a half-open square index to the closed unit-square range -/
def clampSq (r : ℕ × ℤ × ℤ) : DSq := ⟨r.1, min r.2.1 (2 ^ r.1 - 1), min r.2.2 (2 ^ r.1 - 1)⟩

lemma mem_clampSq_set {r : ℕ × ℤ × ℤ} {z : ℂ} (hz : z ∈ unitSq) (hr : z ∈ Frostman.dSq r.1 r.2) :
    (clampSq r).InUnit ∧ z ∈ (clampSq r).set := by
  obtain ⟨n, i, j⟩ := r
  have hz' := mem_unitSq.1 hz
  simp only [Frostman.mem_dSq, Frostman.idx, Prod.mk.injEq] at hr
  obtain ⟨hi, hj⟩ := hr
  have hpow : (0 : ℝ) < 2 ^ n := by positivity
  have hside : ((2⁻¹ : ℝ) ^ n) * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
  have key : ∀ (y : ℝ) (k : ℤ), 0 ≤ y → y ≤ 1 → ⌊(2 : ℝ) ^ n * y⌋ = k →
      0 ≤ min k (2 ^ n - 1) ∧ min k (2 ^ n - 1) < 2 ^ n ∧
      ((min k (2 ^ n - 1) : ℤ) : ℝ) * (2⁻¹ : ℝ) ^ n ≤ y ∧
      y ≤ (((min k (2 ^ n - 1) : ℤ) : ℝ) + 1) * (2⁻¹ : ℝ) ^ n := by
    intro y k hy0 hy1 hk
    have hk0 : 0 ≤ k := by rw [← hk]; exact Int.floor_nonneg.2 (by positivity)
    have hk1 : (k : ℝ) ≤ 2 ^ n * y := by rw [← hk]; exact Int.floor_le _
    have hk2 : 2 ^ n * y < (k : ℝ) + 1 := by rw [← hk]; exact Int.lt_floor_add_one _
    have hkn : k ≤ 2 ^ n := by
      have : (k : ℝ) ≤ 2 ^ n := hk1.trans (by nlinarith)
      exact_mod_cast this
    have hp1 : (1 : ℤ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have hs : 0 < (2⁻¹ : ℝ) ^ n := by positivity
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact le_min hk0 (by omega)
    · linarith [min_le_right k (2 ^ n - 1)]
    · rcases min_choice k (2 ^ n - 1) with h | h
      · rw [h]; nlinarith
      · rw [h]; push_cast
        have : (2 : ℝ) ^ n - 1 ≤ 2 ^ n * y := by
          have h5 : (2 ^ n - 1 : ℤ) ≤ k := by
            have := min_le_left k (2 ^ n - 1); rw [h] at this; exact this
          have : (2 : ℝ) ^ n - 1 ≤ k := by exact_mod_cast h5
          linarith
        nlinarith
    · rcases min_choice k (2 ^ n - 1) with h | h
      · rw [h]; nlinarith
      · rw [h]; push_cast
        nlinarith
  obtain ⟨a1, a2, a3, a4⟩ := key z.re i hz'.1 hz'.2.1 hi
  obtain ⟨b1, b2, b3, b4⟩ := key z.im j hz'.2.2.1 hz'.2.2.2 hj
  exact ⟨⟨a1, a2, b1, b2⟩, a3, a4, b3, b4⟩


open Classical in
/-- **Dyadic covers** (S2 G7): a Euclidean `μH[x]`-null subset of `[0,1]²` has, for every `n₀`, a
cover by closed dyadic squares of levels `≥ n₀` inside `[0,1]²` with at most `2^{xn}` squares of
level `n`. -/
theorem exists_dyadic_cover {x : ℝ} (hx : 0 < x) {X : Set ℂ} (hX : X ⊆ unitSq)
    (h0 : μH[x] X = 0) (n₀ : ℕ) :
    ∃ T : ℕ → Finset DSq, (∀ n, T n ⊆ dyadicIdx n) ∧ (∀ n < n₀, T n = ∅) ∧
      (X ⊆ ⋃ n, ⋃ q ∈ T n, q.set) ∧ ∀ n, ((T n).card : ℝ) ≤ (2 : ℝ) ^ (x * n) := by
  have hnet := netContent_eq_zero_of_hausdorff hx hX h0
  set ε : ℝ≥0∞ := ENNReal.ofReal ((1 / 2 : ℝ) ^ n₀) ^ x with hε
  have hε0 : 0 < ε := ENNReal.rpow_pos_of_nonneg (by simp) hx.le |>.trans_le' le_rfl
  have hε1 : ε ≤ 1 := by
    rw [hε]
    refine ENNReal.rpow_le_one (ENNReal.ofReal_le_one.2 (pow_le_one₀ (by norm_num) (by norm_num)))
      hx.le
  have hlt : netContent x X < ε := by rw [hnet]; exact hε0
  rw [netContent_eq_iInf_family] at hlt
  simp only [iInf_lt_iff] at hlt
  obtain ⟨𝒜, hcov, hcost⟩ := hlt
  set w : ℕ × ℤ × ℤ → ℝ≥0∞ := fun r => ENNReal.ofReal ((1 / 2 : ℝ) ^ r.1) ^ x with hw
  have hcost' : ∑' r : 𝒜, w r < ε := hcost
  have hwle : ∀ r ∈ 𝒜, w r < ε := fun r hr =>
    lt_of_le_of_lt (ENNReal.le_tsum (f := fun r : 𝒜 => w r) ⟨r, hr⟩) hcost'
  let T : ℕ → Finset DSq := fun n => (dyadicIdx n).filter fun q =>
    ∃ r ∈ 𝒜, r.1 = n ∧ (Frostman.dSq r.1 r.2 ∩ X).Nonempty ∧ clampSq r = q
  refine ⟨T, fun n => Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · intro n hn
    refine Finset.eq_empty_of_forall_notMem fun q hq => ?_
    simp only [T, Finset.mem_filter] at hq
    obtain ⟨-, r, hr, hrn, -, -⟩ := hq
    have := hwle r hr
    rw [hw, hε] at this
    simp only at this
    rw [ENNReal.rpow_lt_rpow_iff hx, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at this
    rw [hrn] at this
    have := (pow_lt_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)).1 this
    omega
  · intro z hz
    obtain ⟨r, hr, hzr⟩ := mem_iUnion₂.1 (hcov hz)
    obtain ⟨hin, hzs⟩ := mem_clampSq_set (hX hz) hzr
    refine mem_iUnion.2 ⟨r.1, mem_iUnion₂.2 ⟨clampSq r, ?_, hzs⟩⟩
    simp only [T, Finset.mem_filter]
    exact ⟨mem_dyadicIdx.2 ⟨rfl, hin⟩, r, hr, rfl, ⟨z, hzr, hz⟩, rfl⟩
  · intro n
    have hex : ∀ q ∈ T n, ∃ r ∈ 𝒜, r.1 = n ∧ clampSq r = q := by
      intro q hq
      simp only [T, Finset.mem_filter] at hq
      obtain ⟨-, r, hr, hrn, -, hc⟩ := hq
      exact ⟨r, hr, hrn, hc⟩
    choose! f hf using hex
    have hinj : Set.InjOn f (T n : Set DSq) := by
      intro a ha b hb hab
      have h1 := (hf a ha).2.2
      have h2 := (hf b hb).2.2
      rw [← h1, ← h2, hab]
    have hsum : ∑ q ∈ T n, w (f q) ≤ ∑' r : 𝒜, w r := by
      calc ∑ q ∈ T n, w (f q) = ∑ r ∈ (T n).image f, w r := (Finset.sum_image hinj).symm
        _ = ∑ r ∈ (T n).image f, 𝒜.indicator w r := by
            refine Finset.sum_congr rfl fun r hr => ?_
            obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hr
            rw [Set.indicator_of_mem (hf q hq).1]
        _ ≤ ∑' r, 𝒜.indicator w r := ENNReal.sum_le_tsum _
        _ = ∑' r : 𝒜, w r := (tsum_subtype 𝒜 w).symm
    have hconst : ∀ q ∈ T n, w (f q) = ENNReal.ofReal ((1 / 2 : ℝ) ^ n) ^ x := by
      intro q hq; simp only [hw, (hf q hq).2.1]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul] at hsum
    have h1 : ((T n).card : ℝ≥0∞) * ENNReal.ofReal ((1 / 2 : ℝ) ^ n) ^ x ≤ 1 :=
      hsum.trans (hcost'.le.trans hε1)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hx.le, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_one] at h1
    have e : ((1 / 2 : ℝ) ^ n) ^ x = ((2 : ℝ) ^ (x * n))⁻¹ := by
      rw [one_div, inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_natCast 2 n,
        ← Real.rpow_mul (by norm_num), mul_comm]
    rw [e, mul_inv_le_iff₀ (by positivity), one_mul] at h1
    exact h1

end LQGMetricKPZ.Internal.WC
