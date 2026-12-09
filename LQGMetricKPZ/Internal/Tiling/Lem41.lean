import LQGMetricKPZ.Internal.Tiling.Lem41Geom
import LQGMetricKPZ.Internal.Tiling.Count

/-!
# Lemma 4.1 (paper tex:L1031–L1046): number of dyadic squares with large quantum diameter

Let `ξ = xiGamma γ`, `a(s) = (ξQ - s)²/(2ξ²)`.  For a strong `γ`-LQG metric `D` and a normalized
whole-plane GFF `h` on any probability space, with `bigDiamSquares d s n` the set of indices of
squares `S ∈ 𝒟_n` with `sup_{u,v∈S} d(u,v) > 2^{-sn}`:

* `lem_4_1`: for `s ∈ (0, ξQ)`, `ζ > 0` there are `C`, `α > 0` (depending on `γ, s, ζ` only, chosen
  before the probability space) such that for all `n`,
  `P[#bigDiamSquares > 2^{(2 - a(s) + ζ) n}] ≤ C 2^{-α n}`.
* `lem_4_1_empty`: for `s ∈ (0, ξ(Q-2))` there are `C, α' > 0` with
  `P[bigDiamSquares ≠ ∅] ≤ C 2^{-α' n}`.
* `lem_4_1_top`: the trivial case `s = ξQ` (S2 P9): `#𝒟_n = 4ⁿ ≤ 2^{(2+ζ)n}`.

Base chain: `GM.gm_eq1_15` (strong ⇒ weak, `c_r = r^{ξQ}`), `DFGPS.lem3_19SqU LM.lmLem3_1a
Base.dgThm1_5KU Base.dgProp3_21` (DFGPS Lemma 3.19, square part, all unconditional).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal

open LQGMetric LQGMetric.Blueprint Set Metric Complex MeasureTheory
open scoped ENNReal

open Classical in
/-- the indices of the squares `S ∈ 𝒟_n` with `sup_S d > 2^{-sn}` -/
noncomputable def bigDiamSquares (d : ContMetric) (s : ℝ) (n : ℕ) : Finset DSq :=
  (dyadicIdx n).filter fun q => ENNReal.ofReal ((2 : ℝ) ^ (-(s * n))) < qdiam d q.set

lemma side_rpow_eq (n : ℕ) (s : ℝ) : ((2⁻¹ : ℝ) ^ n) ^ s = (2 : ℝ) ^ (-(s * n)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.inv_rpow (by norm_num),
    ← Real.rpow_neg (by norm_num)]
  congr 1; ring

/-- per-square bound (4.2) -/
theorem lem_4_1_per_square {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {s : ℝ} (hs0 : 0 < s) (hsQ : s < xiGamma γ * Q γ)
    {ζ' : ℝ} (hζ' : 0 < ζ') :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistC), IsNormalizedWPGFF h P → ∀ (n : ℕ) (q : DSq), q ∈ dyadicIdx n →
        q.side < ε₀ → P {ω | ENNReal.ofReal ((2 : ℝ) ^ (-(s * n))) < qdiam (D (h ω)) q.set} ≤
          ENNReal.ofReal (q.side ^ ((xiGamma γ * Q γ - s) ^ 2 / (2 * xiGamma γ ^ 2) - ζ')) := by
  have hweak := GM.gm_eq1_15 hγ0 hD
  have H := DFGPS.lem3_19SqU LM.lmLem3_1a Base.dgThm1_5KU Base.dgProp3_21 γ hγ0 hγ2 D _ hweak
    unitSq (DSq.isCompact_set ⟨0, 0, 0⟩) s hs0 hsQ
  obtain ⟨ε₀, hε₀, H'⟩ := H ζ' hζ'
  refine ⟨ε₀, hε₀, fun {Ω} _ P _ h hh n q hq hlt => ?_⟩
  have hq' := mem_dyadicIdx.1 hq
  have hz : q.center ∈ scaleSet 1 0 unitSq := by
    rw [DFGPS.mem_scaleSet_iff one_pos]
    simpa using DSq.center_mem_unitSq hq'.2
  have hP := H' P h hh q.side ⟨q.side_pos, hlt⟩ 1 one_pos q.center hz
  have hN : P {ω | ¬ circleAvg (h ω) 1 0 = 0} = 0 := ae_iff.1 hh.2
  set G : Set Ω := h ⁻¹' {g | internalDiam (D g) (DFGPS.sqCentred (q.side * 1) q.center)
    (DFGPS.sqCentred (q.side * 1) q.center) ≤ ENNReal.ofReal (q.side ^ s *
      scaleFac (xiGamma γ) (fun r => r ^ (xiGamma γ * Q γ)) g 1 0)} with hG
  have hP' : P Gᶜ ≤ ENNReal.ofReal (q.side ^ ((xiGamma γ * Q γ - s) ^ 2 / (2 * xiGamma γ ^ 2) - ζ')) := hP
  refine le_trans (measure_mono (t := Gᶜ ∪ {ω | ¬ circleAvg (h ω) 1 0 = 0}) ?_)
    ((measure_union_le _ _).trans ?_)
  · intro ω hω
    by_contra hcon
    simp only [mem_union, mem_compl_iff, not_or, not_not, mem_ofPred_eq] at hcon
    obtain ⟨hE, h0⟩ := hcon
    simp only [hG, mem_preimage, mem_ofPred_eq] at hE
    simp only [mul_one] at hE
    have hsc : scaleFac (xiGamma γ) (fun r => r ^ (xiGamma γ * Q γ)) (h ω) 1 0 = 1 := by
      simp [scaleFac, h0]
    rw [hsc, mul_one] at hE
    have := qdiam_le_of_internalDiam (D (h ω)) q hE
    have hside : q.side ^ s = (2 : ℝ) ^ (-(s * n)) := by
      unfold DSq.side; rw [hq'.1, side_rpow_eq]
    rw [hside] at this
    simp only [mem_ofPred_eq] at hω
    exact absurd hω (not_lt.2 this)
  · rw [hN, add_zero]
    exact hP'

lemma alg_exponent (a ζ : ℝ) (n : ℕ) :
    (((2 : ℝ) ^ ((2 - a + ζ) * n))⁻¹ * ((4 : ℝ) ^ n * ((2⁻¹ : ℝ) ^ n) ^ (a - ζ / 2))) =
      (2 : ℝ) ^ (-(ζ / 2 * n)) := by
  rw [side_rpow_eq]
  have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ ((2 : ℝ) * n) := by
    rw [Real.rpow_mul (by norm_num)]; norm_num
  rw [h4, ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num),
    ← Real.rpow_add (by norm_num)]
  congr 1; ring

theorem lem_4_1_aux {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {s : ℝ} (hs0 : 0 < s) (hsQ : s < xiGamma γ * Q γ)
    {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ C α : ℝ, 0 < α ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistC), IsNormalizedWPGFF h P → ∀ n : ℕ,
        P {ω | (2 : ℝ) ^ ((2 - (xiGamma γ * Q γ - s) ^ 2 / (2 * xiGamma γ ^ 2) + ζ) * n) <
            ((bigDiamSquares (D (h ω)) s n).card : ℝ)} ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(α * n))) := by
  obtain ⟨ε₀, hε₀, H⟩ := lem_4_1_per_square hγ0 hγ2 hD hs0 hsQ (half_pos hζ)
  obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one hε₀ (by norm_num : (2⁻¹ : ℝ) < 1)
  set α := ζ / 2 with hα
  have hα0 : 0 < α := half_pos hζ
  refine ⟨(2 : ℝ) ^ (α * n₀), α, hα0, fun {Ω} _ P _ h hh n => ?_⟩
  have hCge : ∀ n, n₀ ≤ n → 1 ≤ (2 : ℝ) ^ (α * n₀) := fun n _ =>
    Real.one_le_rpow (by norm_num) (by positivity)
  by_cases hn : n₀ ≤ n
  · set a := (xiGamma γ * Q γ - s) ^ 2 / (2 * xiGamma γ ^ 2)
    set T : ℝ := (2 : ℝ) ^ ((2 - a + ζ) * n) with hT
    have hT0 : 0 < T := Real.rpow_pos_of_pos (by norm_num) _
    have h1 := measure_count_gt_le P (dyadicIdx n)
      (fun q => {ω | ENNReal.ofReal ((2 : ℝ) ^ (-(s * n))) < qdiam (D (h ω)) q.set}) hT0
    have h2 : ∑ q ∈ dyadicIdx n, P {ω | ENNReal.ofReal ((2 : ℝ) ^ (-(s * n))) <
        qdiam (D (h ω)) q.set} ≤ (4 : ℝ≥0∞) ^ n *
          ENNReal.ofReal (((2⁻¹ : ℝ) ^ n) ^ (a - ζ / 2)) := by
      have hb : ∀ q ∈ dyadicIdx n, P {ω | ENNReal.ofReal ((2 : ℝ) ^ (-(s * n))) <
          qdiam (D (h ω)) q.set} ≤ ENNReal.ofReal (((2⁻¹ : ℝ) ^ n) ^ (a - ζ / 2)) := by
        intro q hq
        have hq' := mem_dyadicIdx.1 hq
        have hlt : q.side < ε₀ := by
          have : q.side = (2⁻¹ : ℝ) ^ n := by unfold DSq.side; rw [hq'.1]
          rw [this]
          exact lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) hn₀
        have := H P h hh n q hq hlt
        have hsd : q.side = (2⁻¹ : ℝ) ^ n := by unfold DSq.side; rw [hq'.1]
        rw [hsd] at this
        convert this using 2
      calc _ ≤ ∑ q ∈ dyadicIdx n, ENNReal.ofReal (((2⁻¹ : ℝ) ^ n) ^ (a - ζ / 2)) :=
            Finset.sum_le_sum hb
        _ = _ := by
          rw [Finset.sum_const, card_dyadicIdx, nsmul_eq_mul]
          norm_num
    have h3 : P {ω | T < ((bigDiamSquares (D (h ω)) s n).card : ℝ)} ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-(α * n))) := by
      have e : ∀ ω, bigDiamSquares (D (h ω)) s n = {i ∈ dyadicIdx n | ω ∈ {ω | ENNReal.ofReal
          ((2 : ℝ) ^ (-(s * n))) < qdiam (D (h ω)) i.set}} := fun ω => by
        ext q; simp [bigDiamSquares]
      have h4 : (ENNReal.ofReal T)⁻¹ * ∑ q ∈ dyadicIdx n, P {ω | ENNReal.ofReal
          ((2 : ℝ) ^ (-(s * n))) < qdiam (D (h ω)) q.set} ≤ (ENNReal.ofReal T)⁻¹ *
            ((4 : ℝ≥0∞) ^ n * ENNReal.ofReal (((2⁻¹ : ℝ) ^ n) ^ (a - ζ / 2))) := by gcongr
      refine le_trans (measure_mono fun ω (hω : T < _) => ?_) (h1.trans (h4.trans_eq ?_))
      · show T < _
        rw [e] at hω
        convert hω using 3
        ext q; simp only [Finset.mem_filter]
      rw [← ENNReal.ofReal_inv_of_pos hT0, show (4 : ℝ≥0∞) ^ n = ENNReal.ofReal ((4 : ℝ) ^ n) by
        rw [ENNReal.ofReal_pow (by norm_num)]; norm_num,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hT,
        alg_exponent, hα]
    refine h3.trans (ENNReal.ofReal_le_ofReal ?_)
    exact le_mul_of_one_le_left (by positivity) (hCge n hn)
  · push Not at hn
    refine (prob_le_one).trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.rpow_add (by norm_num)]
    exact Real.one_le_rpow (by norm_num) (by
      have : (n : ℝ) ≤ n₀ := by exact_mod_cast hn.le
      nlinarith)

/-- **Lemma 4.1** (tex:L1031–L1046), first conclusion.  Quantifier order: `γ, D, s, ζ`, then
`C, α > 0` (before the probability space), then `Ω, P, h`, then `n`. -/
theorem lem_4_1 {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {s : ℝ} (hs0 : 0 < s) (hsQ : s < xiGamma γ * Q γ)
    {ζ : ℝ} (hζ : ζ ∈ Ioo (0 : ℝ) 1) :
    ∃ C α : ℝ, 0 < α ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistC), IsNormalizedWPGFF h P → ∀ n : ℕ,
        P {ω | (2 : ℝ) ^ ((2 - (xiGamma γ * Q γ - s) ^ 2 / (2 * xiGamma γ ^ 2) + ζ) * n) <
            ((bigDiamSquares (D (h ω)) s n).card : ℝ)} ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(α * n))) :=
  lem_4_1_aux hγ0 hγ2 hD hs0 hsQ hζ.1

/-- **Lemma 4.1**, last statement: for `s < ξ(Q-2)` the set of large squares is empty with
probability `≥ 1 - C 2^{-α' n}`. -/
theorem lem_4_1_empty {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {s : ℝ} (hs0 : 0 < s) (hs : s < xiGamma γ * (Q γ - 2)) :
    ∃ C α : ℝ, 0 < α ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistC), IsNormalizedWPGFF h P → ∀ n : ℕ,
        P {ω | (bigDiamSquares (D (h ω)) s n).Nonempty} ≤
          ENNReal.ofReal (C * (2 : ℝ) ^ (-(α * n))) := by
  have hξ := Base.xiGamma_pos hγ0
  have hQ := Base.Q_sub_two_pos hγ0 hγ2
  have hsQ : s < xiGamma γ * Q γ := by nlinarith
  set a := (xiGamma γ * Q γ - s) ^ 2 / (2 * xiGamma γ ^ 2) with ha
  have ha2 : 2 < a := by
    rw [ha, lt_div_iff₀ (by positivity)]
    nlinarith
  obtain ⟨C, α, hα, H⟩ := lem_4_1_aux hγ0 hγ2 hD hs0 hsQ (ζ := (a - 2) / 2) (by linarith)
  refine ⟨max C 1, α, hα, fun {Ω} _ P _ h hh n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine prob_le_one.trans ?_
    simp only [Nat.cast_zero, mul_zero, neg_zero, Real.rpow_zero, mul_one]
    exact ENNReal.one_le_ofReal.2 (le_max_right _ _)
  · refine le_trans (measure_mono ?_) ((H P h hh n).trans (ENNReal.ofReal_le_ofReal ?_))
    · intro ω hω
      have hc : 1 ≤ (bigDiamSquares (D (h ω)) s n).card := Finset.card_pos.2 hω
      have : (2 : ℝ) ^ ((2 - a + (a - 2) / 2) * n) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by
          have : (0 : ℝ) < n := by exact_mod_cast hn
          nlinarith)
      exact this.trans_le (by exact_mod_cast hc)
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- **Lemma 4.1** at the endpoint `s = ξQ` (S2 P9, used for the top class of the partition):
deterministic and trivial, `#𝒟_n = 4ⁿ ≤ 2^{(2+ζ)n}`. -/
theorem lem_4_1_top (d : ContMetric) (s : ℝ) {ζ : ℝ} (hζ : 0 ≤ ζ) (n : ℕ) :
    ((bigDiamSquares d s n).card : ℝ) ≤ (2 : ℝ) ^ ((2 + ζ) * n) := by
  have h1 : (bigDiamSquares d s n).card ≤ 4 ^ n := by
    rw [← card_dyadicIdx]; exact Finset.card_filter_le _ _
  have h2 : ((4 : ℕ) ^ n : ℝ) = (2 : ℝ) ^ ((2 : ℝ) * n) := by
    rw [Real.rpow_mul (by norm_num)]; norm_num
  calc ((bigDiamSquares d s n).card : ℝ) ≤ ((4 : ℕ) ^ n : ℝ) := by exact_mod_cast h1
    _ = (2 : ℝ) ^ ((2 : ℝ) * n) := h2
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])

end LQGMetricKPZ.Internal
