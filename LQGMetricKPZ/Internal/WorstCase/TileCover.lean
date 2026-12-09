import LQGMetricKPZ.Internal.WorstCase.TileLevels
import LQGMetricKPZ.Internal.Tiling.Lem42
import LQGMetricKPZ.Internal.Tiling.Covering

/-!
# From a small quantum cover to tiles of `ℛ_m` (S2 F3, G7)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal.WC

open LQGMetric MeasureTheory Set Finset Metric
open scoped ENNReal NNReal

/-- the dyadic scale of a positive number `b ≤ 2^{-m₀}` -/
lemma exists_scale {b : ℝ} (hb : 0 < b) {m₀ : ℕ} (hbm : b ≤ (2⁻¹ : ℝ) ^ m₀) :
    ∃ m : ℕ, m₀ ≤ m ∧ (2⁻¹ : ℝ) ^ (m + 1) < b ∧ b ≤ (2⁻¹ : ℝ) ^ m := by
  classical
  have hex : ∃ m : ℕ, (2⁻¹ : ℝ) ^ (m + 1) < b := by
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hb (by norm_num : (2⁻¹ : ℝ) < 1)
    exact ⟨m, by rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) m]⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    have h1 := Nat.find_spec hex
    have h2 : (2⁻¹ : ℝ) ^ m₀ ≤ (2⁻¹ : ℝ) ^ (Nat.find hex + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h, pow_zero]
      exact hbm.trans (pow_le_one₀ (by norm_num) (by norm_num))
    · have := Nat.find_min hex (by omega : Nat.find hex - 1 < Nat.find hex)
      rw [not_lt] at this
      have e : Nat.find hex - 1 + 1 = Nat.find hex := by omega
      rwa [e] at this


lemma tsum_half_pow_add_two : ∑' n : ℕ, ENNReal.ofReal ((2⁻¹ : ℝ) ^ (n + 2)) ≤ ENNReal.ofReal (1 / 2) := by
  have hs : Summable fun n : ℕ => (2⁻¹ : ℝ) ^ (n + 2) := by
    have h := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num)).mul_right ((2⁻¹ : ℝ) ^ 2)
    have e : (fun n : ℕ => (2⁻¹ : ℝ) ^ (n + 2)) = fun n : ℕ => (2⁻¹ : ℝ) ^ n * (2⁻¹ : ℝ) ^ 2 := by
      funext n; rw [pow_add]
    rw [e]; exact h
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  simp only [pow_add]
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

open Classical in
/-- **Tiles from a small quantum cover** (S2 F3: the count is `≤ 2^{ℓ(m+1)}`). -/
theorem exists_tile_cover {d : ContMetric} (hd : d.IsLength) {X : Set ℂ} (hX : X ⊆ unitSq)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hdim : dimH (d.pt '' X) < ENNReal.ofReal ℓ) {m₀ : ℕ}
    (hcov : ∀ m ≥ m₀, unitSq ⊆ ⋃ q ∈ tilingOf d m, q.set) :
    ∃ T : ℕ → Finset DSq, (∀ m, ∀ q ∈ T m, q ∈ tilingOf d m) ∧ (∀ m < m₀, T m = ∅) ∧
      X ⊆ (⋃ m, ⋃ q ∈ T m, thickening (4 * q.side) q.set) ∧
      ∀ m, ((T m).card : ℝ) ≤ (2 : ℝ) ^ (ℓ * (m + 1)) := by
  letI : MeasurableSpace d.Space := borel d.Space
  haveI : BorelSpace d.Space := ⟨rfl⟩
  have h0 : μH[ℓ] (d.pt '' X) = 0 := by
    have := hausdorffMeasure_of_dimH_lt (d := ℓ.toNNReal) (s := d.pt '' X)
      (by simpa [ENNReal.ofReal] using hdim)
    rwa [Real.coe_toNNReal _ hℓ.le] at this
  have hr0 : (0 : ℝ≥0∞) < ENNReal.ofReal ((2⁻¹ : ℝ) ^ (m₀ + 1)) := by
    rw [ENNReal.ofReal_pos]; positivity
  obtain ⟨t, hcovt, hdiam, hsum⟩ := exists_small_cover hℓ h0 _ hr0 (1 / 2 : ℝ≥0) (by norm_num)
  let A : ℕ → Set ℂ := fun n => t n
  set D : ℕ → ℝ≥0∞ := fun n => Metric.ediam (t n) with hD
  have hDfin : ∀ n, D n ≠ ⊤ := fun n => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdiam n)
  set dn : ℕ → ℝ := fun n => (D n).toReal with hdn
  set η : ℕ → ℝ := fun n => min ((2⁻¹ : ℝ) ^ (m₀ + 1)) (((2⁻¹ : ℝ) ^ (n + 2)) ^ (1 / ℓ)) with hη
  set b : ℕ → ℝ := fun n => max (dn n) (η n) with hb
  have hηpos : ∀ n, 0 < η n := fun n => lt_min (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
  have hbpos : ∀ n, 0 < b n := fun n => lt_of_lt_of_le (hηpos n) (le_max_right _ _)
  have hbm : ∀ n, b n ≤ (2⁻¹ : ℝ) ^ (m₀ + 1) := by
    intro n
    refine max_le ?_ (min_le_left _ _)
    have h : D n ≤ ENNReal.ofReal ((2⁻¹ : ℝ) ^ (m₀ + 1)) := hdiam n
    rw [← ENNReal.ofReal_toReal (hDfin n)] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h
  have hDb : ∀ n, D n ≤ ENNReal.ofReal (b n) := by
    intro n
    rw [← ENNReal.ofReal_toReal (hDfin n)]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hbsum : ∑' n, ENNReal.ofReal (b n) ^ ℓ ≤ 1 := by
    have h1 : ∀ n, ENNReal.ofReal (b n) ^ ℓ ≤ D n ^ ℓ + ENNReal.ofReal ((2⁻¹ : ℝ) ^ (n + 2)) := by
      intro n
      rcases le_total (dn n) (η n) with h | h
      · have : b n = η n := max_eq_right h
        rw [this, ENNReal.ofReal_rpow_of_nonneg (hηpos n).le hℓ.le]
        refine le_add_left (ENNReal.ofReal_le_ofReal ?_)
        calc η n ^ ℓ ≤ (((2⁻¹ : ℝ) ^ (n + 2)) ^ (1 / ℓ)) ^ ℓ :=
              Real.rpow_le_rpow (hηpos n).le (min_le_right _ _) hℓ.le
          _ = (2⁻¹ : ℝ) ^ (n + 2) := by
              rw [← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ hℓ.ne', Real.rpow_one]
      · have : b n = dn n := max_eq_left h
        rw [this, hdn]
        simp only
        rw [ENNReal.ofReal_toReal (hDfin n)]
        exact le_self_add
    calc ∑' n, ENNReal.ofReal (b n) ^ ℓ ≤ ∑' n, (D n ^ ℓ + ENNReal.ofReal ((2⁻¹ : ℝ) ^ (n + 2))) :=
          ENNReal.tsum_le_tsum h1
      _ = ∑' n, D n ^ ℓ + ∑' n, ENNReal.ofReal ((2⁻¹ : ℝ) ^ (n + 2)) := ENNReal.tsum_add
      _ ≤ ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := by
          refine add_le_add ?_ tsum_half_pow_add_two
          have : ∑' n, D n ^ ℓ ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) := hsum
          refine this.trans ?_
          rw [show ((1 / 2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
            rw [← ENNReal.ofReal_coe_nnreal]; norm_num]
      _ = 1 := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have key : ∀ n, ∃ (mm : ℕ) (qq : DSq), (A n ∩ X).Nonempty →
      (m₀ ≤ mm ∧ (2⁻¹ : ℝ) ^ (mm + 1) < b n ∧ qq ∈ tilingOf d mm ∧
        A n ⊆ thickening (4 * qq.side) qq.set) := by
    intro n
    by_cases hne : (A n ∩ X).Nonempty
    · obtain ⟨p, hpA, hpX⟩ := hne
      obtain ⟨mm, hmm0, hmm1, hmm2⟩ := exists_scale (hbpos n)
        ((hbm n).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ m₀)))
      obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 (hcov mm hmm0 (hX hpX))
      refine ⟨mm, q, fun _ => ⟨hmm0, hmm1, hq, ?_⟩⟩
      refine lem_4_2 hd hq (fun u hu v hv => ?_) ⟨p, hpA, hpq⟩
      have h1 : edist (d.pt u) (d.pt v) ≤ Metric.ediam (t n) :=
        Metric.edist_le_ediam_of_mem (show d.pt u ∈ t n from hu) (show d.pt v ∈ t n from hv)
      rw [edist_dist] at h1
      have h2 : ENNReal.ofReal (d.1 (u, v)) ≤ ENNReal.ofReal (b n) := h1.trans (hDb n)
      exact ((ENNReal.ofReal_le_ofReal_iff (hbpos n).le).1 h2).trans hmm2
    · exact ⟨0, ⟨0, 0, 0⟩, fun h => absurd h hne⟩
  choose mm qq hkey using key
  have hcount : ∀ m : ℕ, ∀ F : Finset ℕ, (∀ n ∈ F, (A n ∩ X).Nonempty ∧ mm n = m) →
      (F.card : ℝ) ≤ (2 : ℝ) ^ (ℓ * (m + 1)) := by
    intro m F hF
    have hlow : ∀ n ∈ F, ENNReal.ofReal (((2⁻¹ : ℝ) ^ (m + 1)) ^ ℓ) ≤ ENNReal.ofReal (b n) ^ ℓ := by
      intro n hn
      obtain ⟨hne, hm⟩ := hF n hn
      have h := (hkey n hne).2.1
      rw [hm] at h
      rw [ENNReal.ofReal_rpow_of_nonneg (hbpos n).le hℓ.le]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) h.le hℓ.le)
    have h1 : (F.card : ℝ≥0∞) * ENNReal.ofReal (((2⁻¹ : ℝ) ^ (m + 1)) ^ ℓ) ≤ 1 := by
      calc (F.card : ℝ≥0∞) * ENNReal.ofReal (((2⁻¹ : ℝ) ^ (m + 1)) ^ ℓ)
          = ∑ n ∈ F, ENNReal.ofReal (((2⁻¹ : ℝ) ^ (m + 1)) ^ ℓ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ F, ENNReal.ofReal (b n) ^ ℓ := Finset.sum_le_sum hlow
        _ ≤ ∑' n, ENNReal.ofReal (b n) ^ ℓ := ENNReal.sum_le_tsum _
        _ ≤ 1 := hbsum
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_one] at h1
    have e : ((2⁻¹ : ℝ) ^ (m + 1)) ^ ℓ = ((2 : ℝ) ^ (ℓ * (m + 1)))⁻¹ := by
      rw [inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_natCast 2 (m + 1),
        ← Real.rpow_mul (by norm_num), mul_comm]
      push_cast; rfl
    rw [e, mul_inv_le_iff₀ (by positivity), one_mul] at h1
    exact h1
  have hfin : ∀ m : ℕ, {n | (A n ∩ X).Nonempty ∧ mm n = m}.Finite := by
    intro m
    by_contra hinf
    obtain ⟨F, hFs, hFc⟩ := Set.Infinite.exists_subset_card_eq hinf (⌈(2 : ℝ) ^ (ℓ * (m + 1))⌉₊ + 1)
    have := hcount m F (fun n hn => hFs hn)
    rw [hFc] at this
    push_cast at this
    linarith [Nat.le_ceil ((2 : ℝ) ^ (ℓ * (m + 1)))]
  refine ⟨fun m => ((hfin m).toFinset).image qq, ?_, ?_, ?_, ?_⟩
  · intro m q hq
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hq
    have hn' := (hfin m).mem_toFinset.1 hn
    have := (hkey n hn'.1).2.2.1
    rwa [hn'.2] at this
  · intro m hm
    refine Finset.eq_empty_of_forall_notMem fun q hq => ?_
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hq
    have hn' := (hfin m).mem_toFinset.1 hn
    have := (hkey n hn'.1).1
    rw [hn'.2] at this
    omega
  · intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hcovt (mem_image_of_mem d.pt hx))
    have hne : (A n ∩ X).Nonempty := ⟨x, hn, hx⟩
    have hmem : qq n ∈ ((hfin (mm n)).toFinset).image qq :=
      Finset.mem_image.2 ⟨n, (hfin (mm n)).mem_toFinset.2 ⟨hne, rfl⟩, rfl⟩
    exact mem_iUnion.2 ⟨mm n, mem_iUnion₂.2 ⟨qq n, hmem, (hkey n hne).2.2.2 hn⟩⟩
  · intro m
    refine (Nat.cast_le.2 Finset.card_image_le).trans ?_
    exact hcount m _ (fun n hn => (hfin m).mem_toFinset.1 hn)

end LQGMetricKPZ.Internal.WC
