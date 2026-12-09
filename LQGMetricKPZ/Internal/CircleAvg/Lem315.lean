import LQGMetricKPZ.Internal.CircleAvg.Lem315Disc

/-!
# Packet G2: GHM15 Lemma 3.15 (probability form)

The event `C_ε(R, r)` (`CEvent`), the interpolation from a dyadic-refined grid of scales
`ζ(j,i) = 2^(-j) + i 4^(-j)`, `i ≤ 2^j` (the modulus bound with exponent `1/3` makes the
interpolation error `O(1)`, absorbed by the slack `3 √(10 r) - 2 √(10 r)` of the log), and the union
bound over the grid (`scaleGridBad`, failure `≲ 2^(-J)`).  Main results: `cEvent_prob` and
`circleAvg_cEvent_tendsto`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory LQGMetric LQGMetric.DFGPS Filter Topology
open scoped NNReal ENNReal

namespace LQGMetricKPZ.Internal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {h : Ω → DistC}
  {H : ℝ → ℂ → Ω → ℝ}

/-- The event `C_ε(R, r)` of GHM15 Lemma 3.15. -/
def CEvent (H : ℝ → ℂ → Ω → ℝ) (R r ε : ℝ) (ω : Ω) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ ε → ∀ z w : ℂ, ‖z‖ ≤ R → ‖w‖ ≤ R → ‖z - w‖ ≤ 2 * δ →
    |H δ w ω - H (δ ^ (1 - r)) z ω| ≤ 3 * Real.sqrt (10 * r) * Real.log δ⁻¹

/-- Grid of scales: `ζ j i = u + i u²` with `u = 2^(-j)`, `i ∈ [0, 2^j]`. -/
def scaleGridPt (j i : ℕ) : ℝ := (1 / 2 : ℝ) ^ j + i * ((1 / 2 : ℝ) ^ j) ^ 2

lemma third_le {u d : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hd0 : 0 ≤ d) (hd : d ≤ u ^ 2) :
    d ^ (1 / 3 : ℝ) ≤ Real.sqrt u := by
  calc d ^ (1 / 3 : ℝ) ≤ (u ^ 2) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow hd0 hd (by norm_num)
    _ = u ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; norm_num
    _ ≤ u ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by norm_num)
    _ = Real.sqrt u := (Real.sqrt_eq_rpow u).symm

lemma exists_scaleGrid {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ j i : ℕ, i ≤ 2 ^ j ∧ (1 / 2 : ℝ) ^ j < δ ∧ δ ≤ 2 * (1 / 2 : ℝ) ^ j ∧
      δ ≤ scaleGridPt j i ∧ scaleGridPt j i < δ + ((1 / 2 : ℝ) ^ j) ^ 2 := by
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one hδ0 hδ1 (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  set u : ℝ := (1 / 2 : ℝ) ^ (n + 1) with hu
  have hu0 : 0 < u := by positivity
  have hu2 : (1 / 2 : ℝ) ^ n = 2 * u := by rw [hu, pow_succ]; ring
  have hδ2 : δ ≤ 2 * u := hu2 ▸ hn2
  have hu1 : u ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hx0 : 0 ≤ (δ - u) / u ^ 2 := div_nonneg (by linarith) (by positivity)
  refine ⟨n + 1, ⌈(δ - u) / u ^ 2⌉₊, ?_, hn1, hδ2, ?_, ?_⟩
  · have hx : (δ - u) / u ^ 2 ≤ ((2 ^ (n + 1) : ℕ) : ℝ) := by
      have : ((2 ^ (n + 1) : ℕ) : ℝ) = 1 / u := by
        rw [hu]; push_cast; rw [one_div_pow, one_div, one_div, inv_inv]
      rw [this, div_le_div_iff₀ (by positivity) hu0]
      nlinarith
    exact Nat.ceil_le.2 hx
  · unfold scaleGridPt
    rw [← hu]
    have := Nat.le_ceil ((δ - u) / u ^ 2)
    have h2 : δ - u ≤ ⌈(δ - u) / u ^ 2⌉₊ * u ^ 2 := by
      rwa [div_le_iff₀ (by positivity)] at this
    linarith
  · unfold scaleGridPt
    rw [← hu]
    have := Nat.ceil_lt_add_one hx0
    have h2 : (⌈(δ - u) / u ^ 2⌉₊ : ℝ) * u ^ 2 < (δ - u) + u ^ 2 := by
      have := mul_lt_mul_of_pos_right this (by positivity : 0 < u ^ 2)
      rwa [add_mul, div_mul_cancel₀ _ (by positivity), one_mul] at this
    linarith

/-- **Interpolation** (`ghm15:lem3.15#interpolate`), deterministic part: on the modulus event, if the
discrete-good event holds at all grid points of scales `≤ 2^(1-J)`, then `C_ε` holds. -/
lemma cEvent_of_grid {R r C : ℝ} {ω : Ω} (hr0 : 0 < r) (hr1 : r < 1) (hC : 0 ≤ C) {J : ℕ}
    (hJ : 1 ≤ J) (hM : ModBound H (R + 1) (1 / 3) C ω)
    (hD : ∀ j, J ≤ j → ∀ i, i ≤ 2 ^ j → DEvent H R r (scaleGridPt j i) ω) {δ : ℝ} (hδ0 : 0 < δ)
    (hδJ : δ ≤ (1 / 2 : ℝ) ^ J) (hLδ : 2 * C ≤ Real.sqrt (10 * r) * Real.log δ⁻¹)
    {z w : ℂ} (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) (hzw : ‖z - w‖ ≤ 2 * δ) :
    |H δ w ω - H (δ ^ (1 - r)) z ω| ≤ 3 * Real.sqrt (10 * r) * Real.log δ⁻¹ := by
  have hhalf : (1 / 2 : ℝ) ^ J ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ J ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hJ
      _ = 1 / 2 := pow_one _
  have hδ1 : δ ≤ 1 / 2 := hδJ.trans hhalf
  obtain ⟨j, i, hi, hu1, hu2, hζ1, hζ2⟩ := exists_scaleGrid hδ0 (by linarith)
  set u : ℝ := (1 / 2 : ℝ) ^ j with hu
  set ζ : ℝ := scaleGridPt j i with hζ
  have hu0 : 0 < u := by positivity
  have hJj : J ≤ j := by
    by_contra hcon
    push Not at hcon
    have : (1 / 2 : ℝ) ^ J ≤ (1 / 2 : ℝ) ^ j :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hcon.le
    linarith
  have hu1' : u ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hu_le_δ : u ≤ δ := hu1.le
  have hζδ : δ ≤ ζ := hζ1
  have hζ0 : 0 < ζ := hδ0.trans_le hζδ
  have hu2le : u ^ 2 ≤ u := by nlinarith
  have hζ2δ : ζ < 2 * δ := by linarith
  have hζ1' : ζ ≤ 1 := by linarith
  have hratio : δ / ζ ∈ Set.Icc (1 / 2 : ℝ) 2 := by
    constructor
    · rw [le_div_iff₀ hζ0]; linarith
    · rw [div_le_iff₀ hζ0]; linarith
  have hsqrt : Real.sqrt u ≤ Real.sqrt δ := Real.sqrt_le_sqrt hu_le_δ
  have hzR : ‖z‖ ≤ R + 1 := by linarith
  have hwR : ‖w‖ ≤ R + 1 := by linarith
  -- step 1: scale shift at the centre `w`
  have hs1 : |H δ w ω - H ζ w ω| ≤ C := by
    have := modBound_iff.1 hM w w hwR hwR δ ζ hδ0 (by linarith) hζ0 hζ1' hratio
    refine this.trans ?_
    have hd : |δ - ζ| ≤ u ^ 2 := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    have hsq : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ0
    rw [sub_self, norm_zero, zero_add, div_le_iff₀ hsq]
    have := third_le hu0 hu1' (abs_nonneg _) hd
    nlinarith [mul_le_mul_of_nonneg_left (this.trans hsqrt) hC]
  -- step 3: scale shift at the centre `z`, scale `^(1-r)`
  have hδr0 : 0 < δ ^ (1 - r) := Real.rpow_pos_of_pos hδ0 _
  have hζr0 : 0 < ζ ^ (1 - r) := Real.rpow_pos_of_pos hζ0 _
  have hδr1 : δ ^ (1 - r) ≤ ζ ^ (1 - r) := Real.rpow_le_rpow hδ0.le hζδ (by linarith)
  have hζr1 : ζ ^ (1 - r) ≤ 1 := Real.rpow_le_one hζ0.le hζ1' (by linarith)
  have hs3 : |H (δ ^ (1 - r)) z ω - H (ζ ^ (1 - r)) z ω| ≤ C := by
    have hratio' : δ ^ (1 - r) / ζ ^ (1 - r) ∈ Set.Icc (1 / 2 : ℝ) 2 := by
      constructor
      · rw [← Real.div_rpow hδ0.le hζ0.le]
        calc (1 / 2 : ℝ) ≤ (1 / 2) ^ (1 - r) := by
              calc (1 / 2 : ℝ) = (1 / 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
                _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
          _ ≤ _ := Real.rpow_le_rpow (by norm_num) hratio.1 (by linarith)
      · rw [div_le_iff₀ hζr0]; linarith
    have := modBound_iff.1 hM z z hzR hzR (δ ^ (1 - r)) (ζ ^ (1 - r)) hδr0 (by linarith) hζr0 hζr1
      hratio'
    refine this.trans ?_
    have hsub : ζ ^ (1 - r) - δ ^ (1 - r) ≤ (u ^ (1 - r)) ^ 2 := by
      have h1 := Real.rpow_add_le_add_rpow (a := δ) (b := ζ - δ) hδ0.le (by linarith)
        (by linarith : (0 : ℝ) ≤ 1 - r) (by linarith : 1 - r ≤ 1)
      rw [add_sub_cancel] at h1
      have h2 : (ζ - δ) ^ (1 - r) ≤ (u ^ 2) ^ (1 - r) :=
        Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le, mul_comm, Real.rpow_mul hu0.le,
        Real.rpow_natCast]
      linarith
    have hd : |δ ^ (1 - r) - ζ ^ (1 - r)| ≤ (u ^ (1 - r)) ^ 2 := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; exact hsub
    have hur0 : 0 < u ^ (1 - r) := Real.rpow_pos_of_pos hu0 _
    have hur1 : u ^ (1 - r) ≤ 1 := Real.rpow_le_one hu0.le hu1' (by linarith)
    have hsq : 0 < Real.sqrt (δ ^ (1 - r)) := Real.sqrt_pos.2 hδr0
    have hsq2 : Real.sqrt (u ^ (1 - r)) ≤ Real.sqrt (δ ^ (1 - r)) :=
      Real.sqrt_le_sqrt (Real.rpow_le_rpow hu0.le hu_le_δ (by linarith))
    rw [sub_self, norm_zero, zero_add, div_le_iff₀ hsq]
    have := third_le hur0 hur1 (abs_nonneg _) hd
    nlinarith [mul_le_mul_of_nonneg_left (this.trans hsq2) hC]
  -- step 2: the discrete-good event at the grid scale `ζ`
  have hs2 := hD j hJj i hi z w hz hw (by linarith)
  have hlog : Real.log ζ⁻¹ ≤ Real.log δ⁻¹ :=
    Real.log_le_log (inv_pos.2 hζ0) (inv_anti₀ hδ0 hζδ)
  have ha0 : 0 ≤ Real.sqrt (10 * r) := Real.sqrt_nonneg _
  have hs2' : |H ζ w ω - H (ζ ^ (1 - r)) z ω| ≤ 2 * Real.sqrt (10 * r) * Real.log δ⁻¹ :=
    hs2.trans (by nlinarith [mul_le_mul_of_nonneg_left hlog ha0])
  calc |H δ w ω - H (δ ^ (1 - r)) z ω| ≤
      |H δ w ω - H ζ w ω| + |H ζ w ω - H (ζ ^ (1 - r)) z ω| +
        |H (δ ^ (1 - r)) z ω - H (ζ ^ (1 - r)) z ω| := by
        have : H δ w ω - H (δ ^ (1 - r)) z ω = (H δ w ω - H ζ w ω) +
            (H ζ w ω - H (ζ ^ (1 - r)) z ω) - (H (δ ^ (1 - r)) z ω - H (ζ ^ (1 - r)) z ω) := by
          ring
        rw [this]
        refine (abs_sub _ _).trans ?_
        gcongr
        exact abs_add_le _ _
    _ ≤ 3 * Real.sqrt (10 * r) * Real.log δ⁻¹ := by nlinarith

lemma scaleGridPt_pos (j i : ℕ) : 0 < scaleGridPt j i := by unfold scaleGridPt; positivity

lemma scaleGridPt_le (j i : ℕ) (hi : i ≤ 2 ^ j) : scaleGridPt j i ≤ 2 * (1 / 2 : ℝ) ^ j := by
  unfold scaleGridPt
  have hu0 : 0 < (1 / 2 : ℝ) ^ j := by positivity
  have h2 : ((2 : ℝ) ^ j) * (1 / 2 : ℝ) ^ j = 1 := by
    rw [← mul_pow]; norm_num
  have : (i : ℝ) ≤ 2 ^ j := by exact_mod_cast hi
  nlinarith [mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ ((1 / 2 : ℝ) ^ j) ^ 2)]

/-- The union of the grid-point failure events at scales `2^(-j)`, `j ≥ J`. -/
def scaleGridBad (H : ℝ → ℂ → Ω → ℝ) (R r C : ℝ) (J : ℕ) : Set Ω :=
  ⋃ k : ℕ, ⋃ i ∈ Finset.range (2 ^ (J + k) + 1),
    ({ω | ModBound H (R + 1) (1 / 3) C ω} ∩ {ω | ¬ DEvent H R r (scaleGridPt (J + k) i) ω})

lemma measure_gridBad_le {R r C δ0 : ℝ} (hR : 0 < R) (hr0 : 0 < r) (hr1 : r < 1)
    (hδ0 : ∀ δ : ℝ, 0 < δ → δ ≤ δ0 →
      P ({ω | ModBound H (R + 1) (1 / 3) C ω} ∩ {ω | ¬ DEvent H R r δ ω}) ≤
        ENNReal.ofReal ((2 * (4 * (2 * R + 5) ^ 2) + 1) * δ ^ 2))
    {J : ℕ} (hJ : 2 * (1 / 2 : ℝ) ^ J ≤ δ0) :
    P (scaleGridBad H R r C J) ≤
      ENNReal.ofReal (16 * (2 * (4 * (2 * R + 5) ^ 2) + 1) * (1 / 2 : ℝ) ^ J) := by
  set K : ℝ := 2 * (4 * (2 * R + 5) ^ 2) + 1 with hK
  have hK0 : 0 < K := by positivity
  have hterm : ∀ k : ℕ, P (⋃ i ∈ Finset.range (2 ^ (J + k) + 1),
      ({ω | ModBound H (R + 1) (1 / 3) C ω} ∩ {ω | ¬ DEvent H R r (scaleGridPt (J + k) i) ω})) ≤
      ENNReal.ofReal (8 * K * (1 / 2 : ℝ) ^ J * (1 / 2 : ℝ) ^ k) := by
    intro k
    set j := J + k with hj
    set u : ℝ := (1 / 2 : ℝ) ^ j with hu
    have hu0 : 0 < u := by positivity
    have huJ : u ≤ (1 / 2 : ℝ) ^ J := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hu2j : ((2 : ℝ) ^ j) * u = 1 := by rw [hu, ← mul_pow]; norm_num
    refine (measure_biUnion_finset_le _ _).trans ?_
    have hb : ∀ i ∈ Finset.range (2 ^ j + 1),
        P ({ω | ModBound H (R + 1) (1 / 3) C ω} ∩ {ω | ¬ DEvent H R r (scaleGridPt j i) ω}) ≤
          ENNReal.ofReal (K * (4 * u ^ 2)) := by
      intro i hi
      have hi' : i ≤ 2 ^ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have hle := scaleGridPt_le j i hi'
      refine (hδ0 _ (scaleGridPt_pos j i) (hle.trans (by linarith))).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have : scaleGridPt j i ^ 2 ≤ 4 * u ^ 2 := by
        nlinarith [scaleGridPt_pos j i]
      exact mul_le_mul_of_nonneg_left this hK0.le
    refine (Finset.sum_le_card_nsmul _ _ _ hb).trans ?_
    rw [nsmul_eq_mul, Finset.card_range, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    have h1 : (2 : ℝ) ^ j + 1 ≤ 2 * 2 ^ j := by
      have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      linarith
    have hkk : (1 / 2 : ℝ) ^ j = (1 / 2 : ℝ) ^ J * (1 / 2 : ℝ) ^ k := by rw [hj, pow_add]
    calc ((2 : ℝ) ^ j + 1) * (K * (4 * u ^ 2)) ≤ (2 * 2 ^ j) * (K * (4 * u ^ 2)) := by gcongr
      _ = 8 * K * u * (2 ^ j * u) := by ring
      _ = 8 * K * (1 / 2 : ℝ) ^ J * (1 / 2 : ℝ) ^ k := by rw [hu2j, mul_one, hu, hkk]; ring
  calc P (scaleGridBad H R r C J) ≤ ∑' k : ℕ, P (⋃ i ∈ Finset.range (2 ^ (J + k) + 1),
        ({ω | ModBound H (R + 1) (1 / 3) C ω} ∩ {ω | ¬ DEvent H R r (scaleGridPt (J + k) i) ω})) :=
        measure_iUnion_le _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (8 * K * (1 / 2 : ℝ) ^ J * (1 / 2 : ℝ) ^ k) :=
        ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (∑' k : ℕ, 8 * K * (1 / 2 : ℝ) ^ J * (1 / 2 : ℝ) ^ k) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)]
        exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    _ = _ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        congr 1; ring

/-- **GHM15 Lemma 3.15 (probability form, quantitative).** For a whole-plane GFF, a version `H`,
`R > 0` and `r ∈ (0,1)`, the failure probability of `C_ε(R, r)` is arbitrarily small for small
`ε` (outer measure). -/
theorem cEvent_prob (hh : IsWholePlaneGFF h P) (hH : IsCircleAvgVersion h P H)
    {R r : ℝ} (hR : 0 < R) (hr0 : 0 < r) (hr1 : r < 1) {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ε' : ℝ, 0 < ε' → ε' ≤ ε →
      P {ω | ¬ CEvent H R r ε' ω} ≤ ENNReal.ofReal η := by
  have : IsProbabilityMeasure P := hh.gaussian.isProbabilityMeasure
  obtain ⟨C, hCP⟩ := circleAvg_modulus_prob hh hH (R := R + 1) (by linarith) (β := 1 / 3)
    (by norm_num) (by norm_num) (η := ENNReal.ofReal (η / 2)) (by simpa using hη)
  set C' : ℝ := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hCP' : P {ω | ¬ ModBound H (R + 1) (1 / 3) C' ω} ≤ ENNReal.ofReal (η / 2) :=
    (measure_mono (fun ω (hω : ω ∈ {ω | ¬ ModBound H (R + 1) (1 / 3) C' ω}) =>
      (fun hM => hω (hM.mono (le_max_left _ _)) :
        ω ∈ {ω | ¬ ModBound H (R + 1) (1 / 3) C ω}))).trans hCP
  obtain ⟨δ0, hδ0pos, hδ01, hδ0⟩ := discrete_fail_prob hh hH hR hr0 hr1 hC'0
  set K : ℝ := 2 * (4 * (2 * R + 5) ^ 2) + 1 with hK
  have hK0 : 0 < K := by positivity
  have hev : ∀ᶠ J : ℕ in atTop, (1 / 2 : ℝ) ^ J < min (δ0 / 2) (η / (32 * K)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually
      (gt_mem_nhds (lt_min (by linarith) (by positivity)))
  obtain ⟨J, hJ, hJ1⟩ := (hev.and (eventually_ge_atTop 1)).exists
  have hJ2 : (1 / 2 : ℝ) ^ J < δ0 / 2 := hJ.trans_le (min_le_left _ _)
  have hJ3 : (1 / 2 : ℝ) ^ J < η / (32 * K) := hJ.trans_le (min_le_right _ _)
  have hbad := measure_gridBad_le hR hr0 hr1 hδ0 (J := J) (by linarith)
  have hbad' : P (scaleGridBad H R r C' J) ≤ ENNReal.ofReal (η / 2) := by
    refine hbad.trans (ENNReal.ofReal_le_ofReal ?_)
    have : 16 * K * (1 / 2 : ℝ) ^ J ≤ 16 * K * (η / (32 * K)) :=
      mul_le_mul_of_nonneg_left hJ3.le (by positivity)
    refine this.trans (le_of_eq ?_)
    field_simp
    norm_num
  set a := Real.sqrt (10 * r) with ha
  have ha0 : 0 < a := Real.sqrt_pos.2 (by positivity)
  refine ⟨min (Real.exp (-(2 * C' / a))) ((1 / 2 : ℝ) ^ J), lt_min (Real.exp_pos _) (by positivity),
    fun ε' hε'0 hε' => ?_⟩
  have hsub : {ω | ¬ CEvent H R r ε' ω} ⊆
      {ω | ¬ ModBound H (R + 1) (1 / 3) C' ω} ∪ scaleGridBad H R r C' J := by
    intro ω hω
    by_contra hcon
    rw [Set.mem_union, not_or] at hcon
    obtain ⟨hc1, hc2⟩ := hcon
    have hM : ModBound H (R + 1) (1 / 3) C' ω := not_not.1 hc1
    apply hω
    intro δ hδ hδε' z w hz hw hzw
    have hδJ : δ ≤ (1 / 2 : ℝ) ^ J := hδε'.trans (hε'.trans (min_le_right _ _))
    have hδe : δ ≤ Real.exp (-(2 * C' / a)) := hδε'.trans (hε'.trans (min_le_left _ _))
    have hL : 2 * C' ≤ a * Real.log δ⁻¹ := by
      have h1 := Real.log_le_log hδ hδe
      rw [Real.log_exp] at h1
      have h2 : 2 * C' / a ≤ -Real.log δ := by linarith
      rw [div_le_iff₀ ha0] at h2
      rw [Real.log_inv]; linarith
    refine cEvent_of_grid hr0 hr1 hC'0 hJ1 hM ?_ hδ hδJ hL hz hw hzw
    intro j hj i hi
    by_contra hD
    apply hc2
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    exact Set.mem_iUnion.2 ⟨k, Set.mem_iUnion₂.2 ⟨i, Finset.mem_range.2 (by omega), hM, hD⟩⟩
  calc P {ω | ¬ CEvent H R r ε' ω} ≤ P ({ω | ¬ ModBound H (R + 1) (1 / 3) C' ω} ∪ scaleGridBad H R r C' J) :=
        measure_mono hsub
    _ ≤ P {ω | ¬ ModBound H (R + 1) (1 / 3) C' ω} + P (scaleGridBad H R r C' J) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add hCP' hbad'
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

lemma CEvent.mono {R r ε ε' : ℝ} {ω : Ω} (h : CEvent H R r ε ω) (hε : ε' ≤ ε) :
    CEvent H R r ε' ω := fun δ hδ hδε => h δ hδ (hδε.trans hε)

/-- **GHM15 Lemma 3.15** (probability form): `P(C_ε(R, r)ᶜ) → 0` as `ε → 0` (outer measure of the
complement), for `r ∈ (0, 1)` (in particular for `r ∈ (0, 1/2)`). -/
theorem circleAvg_cEvent_tendsto (hh : IsWholePlaneGFF h P) (hH : IsCircleAvgVersion h P H)
    {R r : ℝ} (hR : 0 < R) (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun ε : ℝ => P {ω | ¬ CEvent H R r ε ω}) (𝓝[>] 0) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro e he
  by_cases htop : e = ⊤
  · exact Filter.Eventually.of_forall fun _ => by rw [htop]; exact le_top
  obtain ⟨ε, hε, hP⟩ := cEvent_prob hh hH hR hr0 hr1 (η := e.toReal)
    (ENNReal.toReal_pos he.ne' htop)
  filter_upwards [Ioo_mem_nhdsGT hε] with x hx
  exact (hP x hx.1 hx.2.le).trans (by rw [ENNReal.ofReal_toReal htop])

end LQGMetricKPZ.Internal
