import LQGMetricKPZ.Internal.CircleAvg.Chain

/-!
# Packet G1, step 5: Borel--Cantelli over the bands

Blocks of radius `2` centred at `(9/8, a, b)`, `a, b ∈ ℤ`, `|a|, |b| ≤ N_k`, cover the band field on
`t ∈ [1/4, 2]`, `|x|, |y| ≤ 2^k R`; there are `≤ (2R+5)^2 4^k` of them.  By the Markov bound for the
Kolmogorov supremum (`blockK`) and for the centre values (`Chain`), and Borel--Cantelli
(`ae_eventually_notMem`), almost surely every block of every sufficiently large band is `β`-Hölder
with constant `ρ^k` (and the centre values are `≤ ρ^k`); the finitely many remaining bands are
absorbed in a random constant `C0` (`ae_band_bounds`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory LQGMetric LQGMetric.DFGPS
open scoped NNReal ENNReal

namespace LQGMetricKPZ.Internal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {h : Ω → DistC}
  {H : ℝ → ℂ → Ω → ℝ}

/-- Markov for the `2m`-th moment. -/
lemma measure_lt_abs_le {Y : Ω → ℝ} (hY : Measurable Y) (m : ℕ) {l : ℝ} (hl : 0 < l) :
    P {ω | l < |Y ω|} ≤
      (∫⁻ ω, ENNReal.ofReal (|Y ω| ^ (2 * m)) ∂P) / ENNReal.ofReal (l ^ (2 * m)) := by
  have hpos : ENNReal.ofReal (l ^ (2 * m)) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  refine le_trans (measure_mono fun ω hω => ?_)
    (meas_ge_le_lintegral_div (μ := P) (f := fun ω => ENNReal.ofReal (|Y ω| ^ (2 * m)))
      (Measurable.ennreal_ofReal (by fun_prop)).aemeasurable hpos ENNReal.ofReal_ne_top)
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hl.le (le_of_lt hω) _)

/-- The tail of an a.e. equal function. -/
lemma measure_lt_abs_le_of_ae {X Y : Ω → ℝ} (hXY : X =ᵐ[P] Y) {l : ℝ} :
    P {ω | l < |X ω|} ≤ P {ω | l < |Y ω|} :=
  measure_mono_ae (hXY.mono fun ω hω h => by simpa [hω] using h)

lemma measurable_blockSup (hh : IsWholePlaneGFF h P) (k m : ℕ) (hm : 0 < m) (β : ℝ≥0) (c : P3) :
    Measurable (blockSup h k m β c) := by
  have : Countable (ratPts ∩ Metric.closedBall c 2 : Set P3) :=
    (ratPts_countable.mono Set.inter_subset_left).to_subtype
  have hX := isKolmogorovProcess_bandProcY hh k m hm
  unfold blockSup
  refine Measurable.iSup fun s => Measurable.iSup fun t => ?_
  exact Measurable.div (hX.measurable_edist.pow_const _) (by fun_prop)

/-- Markov for the block supremum. -/
lemma measure_blockSup_gt_le (hh : IsWholePlaneGFF h P) (k m : ℕ) (hm : 3 < m) {β : ℝ≥0}
    (hβ : 0 < β) (c : P3) {L : ℝ≥0} (hL : L ≠ 0) :
    P {ω | (L : ℝ≥0∞) ^ (2 * m) < blockSup h k m β c ω} ≤
      blockK m β / (L : ℝ≥0∞) ^ (2 * m) := by
  have hm0 : 0 < m := by omega
  have hLpos : (L : ℝ≥0∞) ^ (2 * m) ≠ 0 := by
    simp [hL]
  have hLtop : (L : ℝ≥0∞) ^ (2 * m) ≠ ∞ := ENNReal.pow_ne_top ENNReal.coe_ne_top
  refine le_trans (measure_mono fun ω (hω : (L : ℝ≥0∞) ^ (2 * m) < blockSup h k m β c ω) => (le_of_lt hω : (L : ℝ≥0∞) ^ (2 * m) ≤ blockSup h k m β c ω)) ?_
  refine (meas_ge_le_lintegral_div (measurable_blockSup hh k m hm0 β c).aemeasurable hLpos hLtop).trans ?_
  gcongr
  exact lintegral_blockSup_le hh k m hm hβ c

/-- The centre of the `(a, b)` block of the band field. -/
def cen (a b : ℤ) : P3 := ((9 / 8 : ℝ), (a : ℝ), (b : ℝ))

/-- Half-width of the index window of blocks at band `k` (covering `‖z‖ ≤ 2^k R`). -/
def NIdx (R : ℝ) (k : ℕ) : ℕ := ⌈(2 : ℝ) ^ k * R⌉₊ + 1

/-- The block indices at band `k`. -/
def blockIdx (R : ℝ) (k : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(NIdx R k : ℤ)) (NIdx R k) ×ˢ Finset.Icc (-(NIdx R k : ℤ)) (NIdx R k)

lemma NIdx_lt {R : ℝ} (hR : 0 ≤ R) (k : ℕ) : (NIdx R k : ℝ) < (2 : ℝ) ^ k * R + 2 := by
  unfold NIdx
  have := Nat.ceil_lt_add_one (show 0 ≤ (2 : ℝ) ^ k * R by positivity)
  push_cast
  linarith

lemma card_blockIdx_le {R : ℝ} (hR : 0 ≤ R) (k : ℕ) :
    ((blockIdx R k).card : ℝ) ≤ (2 * R + 5) ^ 2 * 4 ^ k := by
  have hc : (blockIdx R k).card = (2 * NIdx R k + 1) ^ 2 := by
    unfold blockIdx
    rw [Finset.card_product]
    simp only [Int.card_Icc]
    have : ((NIdx R k : ℤ) + 1 - -(NIdx R k : ℤ)).toNat = 2 * NIdx R k + 1 := by omega
    rw [this]; ring
  rw [hc]
  push_cast
  have h1 := NIdx_lt hR k
  have h2 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have h3 : (2 * (NIdx R k : ℝ) + 1) ≤ 2 ^ k * (2 * R + 5) := by nlinarith
  calc ((2 * (NIdx R k : ℝ) + 1)) ^ 2 ≤ (2 ^ k * (2 * R + 5)) ^ 2 := by
        gcongr
    _ = (2 * R + 5) ^ 2 * 4 ^ k := by
        rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num; ring

lemma norm_bandZ_cen_le {R : ℝ} (hR : 0 ≤ R) (k : ℕ) {a b : ℤ} (ha : |a| ≤ NIdx R k)
    (hb : |b| ≤ NIdx R k) : ‖bandZ k (cen a b)‖ ≤ 2 * R + 4 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [bandZ, cen]
  have ha' : |(a : ℝ)| ≤ NIdx R k := by exact_mod_cast ha
  have hb' : |(b : ℝ)| ≤ NIdx R k := by exact_mod_cast hb
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) ^ k)]
  have h1 := NIdx_lt hR k
  have h2 : (1 / 2 : ℝ) ^ k * 2 ^ k = 1 := by rw [← mul_pow]; norm_num
  have h3 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hp : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
  nlinarith [mul_le_mul_of_nonneg_left ha' hp, mul_le_mul_of_nonneg_left hb' hp]

lemma bandProcY_cen (k : ℕ) (a b : ℤ) :
    bandProcY h k (cen a b) = CircleAvg.cInc h ((1 / 2 : ℝ) ^ k * (9 / 8)) (bandZ k (cen a b)) 1 0 := by
  have : bandR k (cen a b) = (1 / 2 : ℝ) ^ k * (9 / 8) := by
    simp only [bandR, cen]
    rw [max_eq_left (by norm_num)]
  funext ω
  simp only [bandProcY, this]

/-- Tail of the band field at a block centre. -/
lemma measure_center_gt_le (hh : IsWholePlaneGFF h P) (hH : IsCircleAvgVersion h P H) {R : ℝ}
    (hR : 0 ≤ R) (k m : ℕ) (hm : 0 < m) {a b : ℤ} (ha : |a| ≤ NIdx R k) (hb : |b| ≤ NIdx R k)
    {l : ℝ} (hl : 0 < l) :
    P {ω | l < |bandProc H k (cen a b) ω|} ≤
      ENNReal.ofReal (((k : ℝ) + 2) ^ (2 * m) * (gaussMom m * (4 * R + 10) ^ m) / l ^ (2 * m)) := by
  refine (measure_lt_abs_le_of_ae (bandProc_ae_eq hH k (cen a b))).trans ?_
  refine (measure_lt_abs_le (measurable_bandProcY hh k (cen a b)) m hl).trans ?_
  rw [bandProcY_cen]
  have := lintegral_cInc_center hh k m hm (bandZ k (cen a b)) (norm_bandZ_cen_le hR k ha hb)
  rw [ENNReal.ofReal_div_of_pos (by positivity)]
  gcongr
  convert this using 4
  ring

/-- The bad event at band `k`: some block has a large Kolmogorov supremum or a large centre value. -/
def badEvent (h : Ω → DistC) (H : ℝ → ℂ → Ω → ℝ) (R : ℝ) (m : ℕ) (β ρ : ℝ≥0) (k : ℕ) : Set Ω :=
  ⋃ j ∈ blockIdx R k,
    ({ω | (((ρ ^ k : ℝ≥0)) : ℝ≥0∞) ^ (2 * m) < blockSup h k m β (cen j.1 j.2) ω} ∪
      {ω | ((ρ ^ k : ℝ≥0) : ℝ) < |bandProc H k (cen j.1 j.2) ω|})

/-- The summable bound on `P (badEvent k)`. -/
def badBound (R : ℝ) (m : ℕ) (β : ℝ≥0) (k : ℕ) : ℝ :=
  (2 * R + 5) ^ 2 * ((blockK m β).toReal + gaussMom m * (4 * R + 10) ^ m) *
    (((k : ℝ) + 2) ^ (2 * m) * (1 / 4) ^ k)

lemma badBound_nonneg {R : ℝ} (hR : 0 ≤ R) (m : ℕ) (β : ℝ≥0) (k : ℕ) : 0 ≤ badBound R m β k := by
  unfold badBound
  have := gaussMom_nonneg m
  positivity

lemma summable_badBound (R : ℝ) (m : ℕ) (β : ℝ≥0) : Summable (badBound R m β) := by
  unfold badBound
  have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) (2 * m) (r := 1 / 4)
    (by norm_num)
  have h2 : Summable fun k : ℕ => ((k : ℝ) + 2) ^ (2 * m) * (1 / 4 : ℝ) ^ k := by
    have h3 := ((summable_nat_add_iff 2).2 h).mul_left 16
    refine h3.congr fun k => ?_
    push_cast
    rw [pow_add]
    ring
  exact h2.mul_left _

lemma real_tail_bound {R : ℝ} (hR : 0 ≤ R) (m : ℕ) (β ρ : ℝ≥0) (hρ : 16 ≤ (ρ : ℝ) ^ (2 * m))
    (k : ℕ) :
    ((blockIdx R k).card : ℝ) *
        (((blockK m β).toReal + ((k : ℝ) + 2) ^ (2 * m) * (gaussMom m * (4 * R + 10) ^ m)) /
          (((ρ : ℝ) ^ k) ^ (2 * m))) ≤ badBound R m β k := by
  have hg := gaussMom_nonneg m
  have hK1 : 0 ≤ (blockK m β).toReal := ENNReal.toReal_nonneg
  have hq : (1 : ℝ) ≤ ((k : ℝ) + 2) ^ (2 * m) := one_le_pow₀ (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
  have hK2 : 0 ≤ gaussMom m * (4 * R + 10) ^ m := by positivity
  have hden : (16 : ℝ) ^ k ≤ ((ρ : ℝ) ^ k) ^ (2 * m) := by
    rw [← pow_mul, mul_comm k, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) hρ k
  have hden0 : (0 : ℝ) < (16 : ℝ) ^ k := by positivity
  have hnum : (blockK m β).toReal + ((k : ℝ) + 2) ^ (2 * m) * (gaussMom m * (4 * R + 10) ^ m) ≤
      ((blockK m β).toReal + gaussMom m * (4 * R + 10) ^ m) * ((k : ℝ) + 2) ^ (2 * m) := by
    nlinarith
  have hnum0 : 0 ≤ (blockK m β).toReal + ((k : ℝ) + 2) ^ (2 * m) * (gaussMom m * (4 * R + 10) ^ m) := by
    positivity
  calc ((blockIdx R k).card : ℝ) *
        (((blockK m β).toReal + ((k : ℝ) + 2) ^ (2 * m) * (gaussMom m * (4 * R + 10) ^ m)) /
          (((ρ : ℝ) ^ k) ^ (2 * m)))
      ≤ ((2 * R + 5) ^ 2 * 4 ^ k) * ((((blockK m β).toReal + gaussMom m * (4 * R + 10) ^ m) *
          ((k : ℝ) + 2) ^ (2 * m)) / (16 : ℝ) ^ k) := by
        apply mul_le_mul (card_blockIdx_le hR k) _ (by positivity) (by positivity)
        calc _ ≤ ((blockK m β).toReal + ((k : ℝ) + 2) ^ (2 * m) * (gaussMom m * (4 * R + 10) ^ m)) /
              (16 : ℝ) ^ k := div_le_div_of_nonneg_left hnum0 hden0 hden
          _ ≤ _ := by gcongr
    _ = badBound R m β k := by
        unfold badBound
        have : (4 : ℝ) ^ k / 16 ^ k = (1 / 4) ^ k := by
          rw [← div_pow]; norm_num
        calc _ = (2 * R + 5) ^ 2 * (((blockK m β).toReal + gaussMom m * (4 * R + 10) ^ m) *
              ((k : ℝ) + 2) ^ (2 * m)) * (4 ^ k / 16 ^ k) := by ring
          _ = _ := by rw [this]; ring

lemma measure_badEvent_le (hh : IsWholePlaneGFF h P) (hH : IsCircleAvgVersion h P H) {R : ℝ}
    (hR : 0 ≤ R) {m : ℕ} (hm : 3 < m) {β : ℝ≥0} (hβ : 0 < β)
    (hβlt : (β : ℝ) < ((m : ℝ) - 3) / ((2 * m : ℕ) : ℝ)) {ρ : ℝ≥0}
    (hρ : 16 ≤ (ρ : ℝ) ^ (2 * m)) (k : ℕ) :
    P (badEvent h H R m β ρ k) ≤ ENNReal.ofReal (badBound R m β k) := by
  have hm0 : 0 < m := by omega
  have hρ0 : (ρ : ℝ) ≠ 0 := by
    rintro h0; rw [h0, zero_pow (by omega)] at hρ; norm_num at hρ
  have hρpos : (0 : ℝ) < (ρ : ℝ) := lt_of_le_of_ne ρ.coe_nonneg (Ne.symm hρ0)
  have hL : (ρ ^ k : ℝ≥0) ≠ 0 := pow_ne_zero k (by exact_mod_cast hρ0)
  have hLpos : (0 : ℝ) < ((ρ : ℝ) ^ k) ^ (2 * m) := by positivity
  have hK : blockK m β ≠ ∞ := (blockK_lt_top hm hβlt).ne
  have hper : ∀ j ∈ blockIdx R k, P (({ω | (((ρ ^ k : ℝ≥0)) : ℝ≥0∞) ^ (2 * m) <
        blockSup h k m β (cen j.1 j.2) ω} ∪
      {ω | ((ρ ^ k : ℝ≥0) : ℝ) < |bandProc H k (cen j.1 j.2) ω|})) ≤
      ENNReal.ofReal (((blockK m β).toReal + ((k : ℝ) + 2) ^ (2 * m) *
        (gaussMom m * (4 * R + 10) ^ m)) / (((ρ : ℝ) ^ k) ^ (2 * m))) := by
    intro j hj
    have hj' := Finset.mem_product.1 hj
    have ha : |j.1| ≤ NIdx R k := abs_le.2 ⟨by have := (Finset.mem_Icc.1 hj'.1).1; omega,
      (Finset.mem_Icc.1 hj'.1).2⟩
    have hb : |j.2| ≤ NIdx R k := abs_le.2 ⟨by have := (Finset.mem_Icc.1 hj'.2).1; omega,
      (Finset.mem_Icc.1 hj'.2).2⟩
    refine (measure_union_le _ _).trans ?_
    have h1 := measure_blockSup_gt_le hh k m hm hβ (cen j.1 j.2) hL
    have h2 := measure_center_gt_le hh hH hR k m hm0 ha hb
      (l := ((ρ ^ k : ℝ≥0) : ℝ)) (by simpa using pow_pos hρpos k)
    have e1 : blockK m β / ((ρ ^ k : ℝ≥0) : ℝ≥0∞) ^ (2 * m) =
        ENNReal.ofReal ((blockK m β).toReal / (((ρ : ℝ) ^ k) ^ (2 * m))) := by
      rw [ENNReal.ofReal_div_of_pos hLpos, ENNReal.ofReal_toReal hK, ENNReal.ofReal_pow
        (by positivity)]
      simp
    rw [e1] at h1
    have h2' : P {ω | ((ρ ^ k : ℝ≥0) : ℝ) < |bandProc H k (cen j.1 j.2) ω|} ≤ ENNReal.ofReal
        (((k : ℝ) + 2) ^ (2 * m) * (gaussMom m * (4 * R + 10) ^ m) / (((ρ : ℝ) ^ k) ^ (2 * m))) := by
      simpa using h2
    refine (add_le_add h1 h2').trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by have := gaussMom_nonneg m; positivity), add_div]
  calc P (badEvent h H R m β ρ k) ≤ ∑ j ∈ blockIdx R k, P (({ω | (((ρ ^ k : ℝ≥0)) : ℝ≥0∞) ^ (2 * m) <
        blockSup h k m β (cen j.1 j.2) ω} ∪
      {ω | ((ρ ^ k : ℝ≥0) : ℝ) < |bandProc H k (cen j.1 j.2) ω|})) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ blockIdx R k, ENNReal.ofReal (((blockK m β).toReal + ((k : ℝ) + 2) ^ (2 * m) *
        (gaussMom m * (4 * R + 10) ^ m)) / (((ρ : ℝ) ^ k) ^ (2 * m))) :=
        Finset.sum_le_sum hper
    _ = ENNReal.ofReal (((blockIdx R k).card : ℝ) * (((blockK m β).toReal + ((k : ℝ) + 2) ^ (2 * m) *
        (gaussMom m * (4 * R + 10) ^ m)) / (((ρ : ℝ) ^ k) ^ (2 * m)))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
        simp
    _ ≤ ENNReal.ofReal (badBound R m β k) :=
        ENNReal.ofReal_le_ofReal (real_tail_bound hR m β ρ hρ k)

/-- The good property of a block: Hölder bound with constant `L` on the ball of radius `2` around the
centre, and the value at the centre is at most `L`. -/
def BlockOK (H : ℝ → ℂ → Ω → ℝ) (k : ℕ) (β : ℝ) (c : P3) (L : ℝ) (ω : Ω) : Prop :=
  (∀ s ∈ Metric.closedBall c 2, ∀ t ∈ Metric.closedBall c 2,
    |bandProc H k s ω - bandProc H k t ω| ≤ L * dist s t ^ β) ∧ |bandProc H k c ω| ≤ L

lemma BlockOK.mono {H : ℝ → ℂ → Ω → ℝ} {k : ℕ} {β : ℝ} {c : P3} {L L' : ℝ} {ω : Ω}
    (h : BlockOK H k β c L ω) (hL : L ≤ L') : BlockOK H k β c L' ω :=
  ⟨fun s hs t ht => (h.1 s hs t ht).trans (by gcongr), h.2.trans hL⟩

lemma le_coe_pow_toNNReal_add_one {x : ℝ≥0∞} (hx : x < ∞) {n : ℕ} (hn : n ≠ 0) :
    x ≤ (((x.toNNReal + 1 : ℝ≥0)) : ℝ≥0∞) ^ n := by
  have h1 : (1 : ℝ≥0) ≤ x.toNNReal + 1 := le_add_self
  calc x = (x.toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal hx.ne).symm
    _ ≤ ((x.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast le_add_of_nonneg_right zero_le_one
    _ ≤ (((x.toNNReal + 1 : ℝ≥0)) : ℝ≥0∞) ^ n := by
        rw [← ENNReal.coe_pow]
        exact_mod_cast le_self_pow₀ h1 hn

/-- **The band bounds**: almost surely there is a random constant `C0` such that, in every band `k`
and for every block, the field is `β`-Hölder with constant `C0 ρ^k`, with centre values at most
`C0 ρ^k`. -/
theorem ae_band_bounds (hh : IsWholePlaneGFF h P) (hH : IsCircleAvgVersion h P H) {R : ℝ}
    (hR : 0 ≤ R) {m : ℕ} (hm : 3 < m) {β : ℝ≥0} (hβ : 0 < β)
    (hβlt : (β : ℝ) < ((m : ℝ) - 3) / ((2 * m : ℕ) : ℝ)) {ρ : ℝ≥0}
    (hρ : 16 ≤ (ρ : ℝ) ^ (2 * m)) :
    ∀ᵐ ω ∂P, ∃ C0 : ℝ, 1 ≤ C0 ∧ ∀ (k : ℕ) (a b : ℤ), |a| ≤ NIdx R k → |b| ≤ NIdx R k →
      BlockOK H k (β : ℝ) (cen a b) (C0 * (ρ : ℝ) ^ k) ω := by
  have hm0 : 0 < m := by omega
  have hρ1 : (1 : ℝ) ≤ ρ := by
    by_contra hlt
    push Not at hlt
    have := pow_lt_one₀ ρ.coe_nonneg hlt (show 2 * m ≠ 0 by omega)
    linarith
  -- Borel--Cantelli
  have hsum : ∑' k, P (badEvent h H R m β ρ k) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun k => measure_badEvent_le hh hH hR hm hβ hβlt hρ k)
    rw [← ENNReal.ofReal_tsum_of_nonneg (badBound_nonneg hR m β) (summable_badBound R m β)]
    exact ENNReal.ofReal_ne_top
  have hbc := ae_eventually_notMem hsum
  have hblk : ∀ᵐ ω ∂P, ∀ (k : ℕ) (a b : ℤ), blockSup h k m β (cen a b) ω < ∞ ∧ ∀ L : ℝ≥0,
      blockSup h k m β (cen a b) ω ≤ (L : ℝ≥0∞) ^ (2 * m) →
        ∀ s ∈ Metric.closedBall (cen a b) 2, ∀ t ∈ Metric.closedBall (cen a b) 2,
          |bandProc H k s ω - bandProc H k t ω| ≤ L * dist s t ^ (β : ℝ) := by
    simp only [ae_all_iff]
    exact fun k a b => ae_block_holder hh hH k m hm hβ hβlt (cen a b)
  filter_upwards [hbc, hblk] with ω hω1 hω2
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 hω1
  have hex : ∀ (k : ℕ) (a b : ℤ), ∃ L : ℝ, 0 ≤ L ∧ BlockOK H k (β : ℝ) (cen a b) L ω := by
    intro k a b
    obtain ⟨hfin, hhol⟩ := hω2 k a b
    refine ⟨((blockSup h k m β (cen a b) ω).toNNReal + 1 : ℝ≥0) + |bandProc H k (cen a b) ω|,
      by positivity, ⟨fun s hs t ht => ?_, ?_⟩⟩
    · refine (hhol _ (le_coe_pow_toNNReal_add_one hfin (by omega)) s hs t ht).trans ?_
      gcongr
      linarith [abs_nonneg (bandProc H k (cen a b) ω)]
    · push_cast; linarith [ENNReal.toReal_nonneg (a := blockSup h k m β (cen a b) ω)]
  choose Lf hLf0 hLf using hex
  refine ⟨1 + ∑ k ∈ Finset.range K, ∑ j ∈ blockIdx R k, Lf k j.1 j.2,
    by
      have : 0 ≤ ∑ k ∈ Finset.range K, ∑ j ∈ blockIdx R k, Lf k j.1 j.2 :=
        Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ => hLf0 _ _ _
      linarith, fun k a b ha hb => ?_⟩
  set C0 := 1 + ∑ k ∈ Finset.range K, ∑ j ∈ blockIdx R k, Lf k j.1 j.2 with hC0
  have hjmem : (a, b) ∈ blockIdx R k := by
    unfold blockIdx
    exact Finset.mem_product.2 ⟨Finset.mem_Icc.2 (abs_le.1 ha), Finset.mem_Icc.2 (abs_le.1 hb)⟩
  have hρk : (1 : ℝ) ≤ (ρ : ℝ) ^ k := one_le_pow₀ hρ1
  have hC01 : 1 ≤ C0 := by
    have : 0 ≤ ∑ k ∈ Finset.range K, ∑ j ∈ blockIdx R k, Lf k j.1 j.2 :=
      Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ => hLf0 _ _ _
    linarith
  by_cases hkK : k < K
  · refine (hLf k a b).mono ?_
    have h1 : Lf k a b ≤ ∑ j ∈ blockIdx R k, Lf k j.1 j.2 :=
      Finset.single_le_sum (f := fun j : ℤ × ℤ => Lf k j.1 j.2)
        (fun j _ => hLf0 _ _ _) hjmem
    have h2 : ∑ j ∈ blockIdx R k, Lf k j.1 j.2 ≤
        ∑ k ∈ Finset.range K, ∑ j ∈ blockIdx R k, Lf k j.1 j.2 :=
      Finset.single_le_sum (f := fun k => ∑ j ∈ blockIdx R k, Lf k j.1 j.2)
        (fun k _ => Finset.sum_nonneg fun j _ => hLf0 _ _ _) (Finset.mem_range.2 hkK)
    calc Lf k a b ≤ C0 := by linarith
      _ ≤ C0 * (ρ : ℝ) ^ k := le_mul_of_one_le_right (by linarith) hρk
  · push Not at hkK
    have hnb := hK k hkK
    simp only [badEvent, Set.mem_iUnion, not_exists, Set.mem_union, not_or, Set.mem_ofPred_eq,
      not_lt] at hnb
    obtain ⟨hn1, hn2⟩ := hnb (a, b) hjmem
    refine BlockOK.mono ⟨fun s hs t ht => ?_, hn2⟩ (le_mul_of_one_le_left (by positivity) hC01)
    exact (hω2 k a b).2 (ρ ^ k) hn1 s hs t ht

end LQGMetricKPZ.Internal
