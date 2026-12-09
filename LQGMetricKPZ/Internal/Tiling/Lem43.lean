import LQGMetricKPZ.Internal.Tiling.Lem43Prob
import LQGMetricKPZ.Internal.Tiling.Lem43Count
import LQGMetricKPZ.Internal.Tiling.Real43

/-!
# Lemma 4.3 (paper tex:L1294–L1323): number of large squares of `ℛ_m`

With `ξ = xiGamma γ`, `Q = Q γ`, `φ(t) = 2t - (1 - tξQ)²/(2ξ²t)`, for `t ∈ (0, 1/(ξQ))`,
`ζ > 0`: there are `C`, `α > 0` (depending on `γ, t, ζ` only) with
`P[#{S ∈ ℛ_m : |S| > 2^{-tm}} > 2^{(φ(t)+ζ)m}] ≤ C 2^{-αm}` for all `m` and all normalized
whole-plane GFF `h` (`lem_4_3`); and the set is empty with probability `≥ 1 - C 2^{-α' m}` when
`t < ξ⁻¹(Q+2)⁻¹` (`lem_4_3_empty`).

Route: `lem:4.3#route-direct` (AUTO-12): Proposition 3.1 at every centre (`ann_bound_general`),
the geometry `D(S,∂B_{|S|}(S)) ≥ D(B̄_{3s/4}(z), ∂B_{3s/2}(z); B_{2s}(z))`, the Gaussian tail of
`h_{2^{-n}}(z) - h_1(0)`, summed over `n < tm`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal

open LQGMetric LQGMetric.Blueprint Set Metric MeasureTheory
open scoped ENNReal

lemma four_pow_eq (n : ℕ) : (4 : ℝ) ^ n = Real.exp (2 * Real.log 2 * n) := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ (2 * n)),
    Real.log_pow]
  congr 1; push_cast; ring

lemma rpow_two_eq_exp (x : ℝ) : (2 : ℝ) ^ x = Real.exp (Real.log 2 * x) :=
  Real.rpow_def_of_pos (by norm_num) x

lemma sum_dyadic_le {n : ℕ} {f : DSq → ℝ≥0∞} {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : ∀ q ∈ dyadicIdx n, f q ≤ ENNReal.ofReal u + ENNReal.ofReal v) :
    ∑ q ∈ dyadicIdx n, f q ≤ ENNReal.ofReal ((4 : ℝ) ^ n * u + (4 : ℝ) ^ n * v) := by
  calc ∑ q ∈ dyadicIdx n, f q ≤ ∑ q ∈ dyadicIdx n, (ENNReal.ofReal u + ENNReal.ofReal v) :=
        Finset.sum_le_sum h
    _ = ((4 ^ n : ℕ) : ℝ≥0∞) * (ENNReal.ofReal u + ENNReal.ofReal v) := by
        rw [Finset.sum_const, card_dyadicIdx, nsmul_eq_mul]
    _ = _ := by
        rw [← ENNReal.ofReal_add hu hv, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; push_cast; ring

theorem lem_4_3_aux {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {t ζ : ℝ} (ht0 : 0 < t) (ht : t < 1 / (xiGamma γ * Q γ))
    (hζ : 0 < ζ) :
    ∃ C α : ℝ, 0 < α ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistC), IsNormalizedWPGFF h P → ∀ m : ℕ,
        P {ω | (2 : ℝ) ^ ((2 * t - (1 - t * (xiGamma γ * Q γ)) ^ 2 / (2 * xiGamma γ ^ 2 * t) + ζ) *
            m) < ((largeTiles (D (h ω)) m t).card : ℝ)} ≤
          ENNReal.ofReal (C * (2 : ℝ) ^ (-(α * m))) := by
  have hξ := Base.xiGamma_pos hγ0
  have hQ := Base.Q_sub_two_pos hγ0 hγ2
  obtain ⟨ξ, hξdef⟩ : ∃ ξ, ξ = xiGamma γ := ⟨_, rfl⟩
  obtain ⟨β, hβdef⟩ : ∃ β, β = ξ * Q γ := ⟨_, rfl⟩
  rw [← hξdef] at hξ ⊢
  rw [← hξdef, ← hβdef] at ht
  rw [← hβdef]
  have hβ : 0 < β := by rw [hβdef]; nlinarith
  have htβ : t * β < 1 := by rwa [lt_div_iff₀ hβ] at ht
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ, Λ = Real.log 2 := ⟨_, rfl⟩
  have hΛ : 0 < Λ := by rw [hΛdef]; exact Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨K, hKdef⟩ : ∃ K, K = 2 * Real.log 3 / Λ := ⟨_, rfl⟩
  have hK : 0 < K := by rw [hKdef]; positivity
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = 2 * t - (1 - t * β) ^ 2 / (2 * ξ ^ 2 * t) := ⟨_, rfl⟩
  rw [← hφ]
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = ζ / 4 := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; positivity
  obtain ⟨η, hη0, hη1, M₁, hM₁⟩ := exponent_bound hξ hβ ht0 htβ hK hδ
  rw [← hφ] at hM₁
  obtain ⟨p, hpdef⟩ : ∃ p, p = (2 * t + |φ| + 2) / η := ⟨_, rfl⟩
  have hpη : p * η = 2 * t + |φ| + 2 := by rw [hpdef]; field_simp
  have hp : 0 < p := by rw [hpdef]; have := abs_nonneg φ; positivity
  obtain ⟨C₀, A₀, H⟩ := lem43_per_square (D := D) hγ0 hγ2 hD hp
  rw [hξdef.symm, ← hβdef] at H
  obtain ⟨M₃, hM₃⟩ := eventually_add_one_le_exp t (c := Real.log 2 * δ) (by positivity)
  obtain ⟨M₂, hM₂1, hM₂⟩ : ∃ M₂ : ℕ, 1 ≤ M₂ ∧ ∀ m : ℕ, M₂ ≤ m →
      max A₀ 1 < Real.exp (Real.log 2 * η * m) := by
    obtain ⟨M₂, hM⟩ := exists_nat_ge ((|A₀| + 2) / (Real.log 2 * η))
    refine ⟨max M₂ 1, le_max_right _ _, fun m hm => ?_⟩
    have hm' : (M₂ : ℝ) ≤ m := by exact_mod_cast (le_max_left _ _).trans hm
    have h1 : |A₀| + 2 ≤ Real.log 2 * η * m := by
      have := (div_le_iff₀ (by positivity : 0 < Real.log 2 * η)).1 (hM.trans hm'); linarith
    have h2 := Real.add_one_le_exp (Real.log 2 * η * m)
    refine lt_of_lt_of_le ?_ h2
    refine max_lt ?_ ?_ <;> linarith [le_abs_self A₀, abs_nonneg A₀]
  obtain ⟨M, hMdef⟩ : ∃ M, M = M₁ + M₂ + M₃ := ⟨_, rfl⟩
  obtain ⟨α, hαdef⟩ : ∃ α, α = ζ / 2 := ⟨_, rfl⟩
  have hα : 0 < α := by rw [hαdef]; positivity
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = max C₀ 0 := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; exact le_max_right _ _
  refine ⟨max (C₁ + 1) ((2 : ℝ) ^ (α * M)), α, hα, fun {Ω} _ P _ h hh m => ?_⟩
  by_cases hm : M ≤ m
  · have hm1 : M₁ ≤ m := by omega
    have hm2 : M₂ ≤ m := by omega
    have hm3 : M₃ ≤ m := by omega
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    rw [← hΛdef] at H hM₂ hM₃
    obtain ⟨A, hAdef⟩ : ∃ A, A = Real.exp (Λ * η * m) := ⟨_, rfl⟩
    have hA := hM₂ m hm2
    rw [← hAdef] at hA
    have hApos : 0 < A := by rw [hAdef]; exact Real.exp_pos _
    have hlogA : Real.log A = Λ * η * m := by rw [hAdef, Real.log_exp]
    have hApow : A ^ (-p) = Real.exp (-(p * η) * (Λ * m)) := by
      rw [hAdef, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 1; ring
    obtain ⟨b1, hb1⟩ : ∃ b1, b1 = C₁ * Real.exp (Λ * (m * (2 * t - p * η))) := ⟨_, rfl⟩
    obtain ⟨b2, hb2⟩ : ∃ b2, b2 = Real.exp (Λ * (m * (φ + δ))) := ⟨_, rfl⟩
    have hb1' : 0 ≤ b1 := by rw [hb1]; positivity
    have hb2' : 0 ≤ b2 := by rw [hb2]; positivity
    have hscale : ∀ n ∈ Finset.range ⌈t * m⌉₊,
        ∑ q ∈ dyadicIdx n, P {ω | q ∈ tilingOf (D (h ω)) m} ≤ ENNReal.ofReal (b1 + b2) := by
      intro n hn
      have hnt : (n : ℝ) < t * m := Nat.lt_ceil.1 (Finset.mem_range.1 hn)
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      obtain ⟨X, hXd⟩ : ∃ X, X = (m : ℝ) * (1 - η) - n * β := ⟨_, rfl⟩
      have hXnn : 0 ≤ X := by
        have h1 := mul_le_mul_of_nonneg_right hnt.le hβ.le
        have h2 : (t * m) * β = m * (t * β) := by ring
        have h3 := mul_le_mul_of_nonneg_left (by linarith : t * β ≤ 1 - η) hmpos.le
        rw [hXd]; linarith
      obtain ⟨x, hxd⟩ : ∃ x, x = Λ * X / ξ := ⟨_, rfl⟩
      have hx0 : 0 ≤ x := by rw [hxd]; positivity
      have hxdef : x = (((m : ℝ) - n * β) * Λ - Real.log A) / ξ := by
        rw [hxd, hlogA, hXd]; congr 1; ring
      have hnK : 0 < (n : ℝ) + K := by positivity
      have hV : (n : ℝ) * Λ + 2 * Real.log 3 = Λ * (n + K) := by
        rw [hKdef]; field_simp
      have hexp : -(x ^ 2) / (2 * ((n : ℝ) * Λ + 2 * Real.log 3)) =
          -(Λ * (X ^ 2 / (2 * ξ ^ 2 * (n + K)))) := by
        rw [hV, hxd]; field_simp
      have hC0A : 0 ≤ C₁ * A ^ (-p) := by positivity
      have hpq : ∀ q ∈ dyadicIdx n, P {ω | q ∈ tilingOf (D (h ω)) m} ≤
          ENNReal.ofReal (C₁ * A ^ (-p)) + ENNReal.ofReal (Real.exp (-(x ^ 2) /
            (2 * ((n : ℝ) * Λ + 2 * Real.log 3)))) := by
        intro q hq
        refine (H A (lt_of_le_of_lt (le_max_left _ _) hA) (lt_of_le_of_lt (le_max_right _ _) hA)
          P h hh n m q hq x hx0 hxdef).trans ?_
        gcongr
        rw [hC₁]; exact le_max_left _ _
      refine (sum_dyadic_le hC0A (Real.exp_pos _).le hpq).trans ?_
      refine ENNReal.ofReal_le_ofReal ?_
      have h4 := four_pow_eq n
      rw [← hΛdef] at h4
      have e1 : (4 : ℝ) ^ n * (C₁ * A ^ (-p)) ≤ b1 := by
        rw [h4, hApow, hb1]
        have : Real.exp (2 * Λ * n) * (C₁ * Real.exp (-(p * η) * (Λ * m))) =
            C₁ * Real.exp (Λ * (2 * n - p * η * m)) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
        rw [this]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₁0
        have h1 : (m : ℝ) * (2 * t - p * η) = 2 * (t * m) - p * η * m := by ring
        have h2 := mul_le_mul_of_nonneg_left (by linarith [hnt.le] :
          2 * (n : ℝ) - p * η * m ≤ (m : ℝ) * (2 * t - p * η)) hΛ.le
        exact h2
      have e2 : (4 : ℝ) ^ n * Real.exp (-(x ^ 2) / (2 * ((n : ℝ) * Λ + 2 * Real.log 3))) ≤ b2 := by
        rw [h4, hexp, hb2, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have := hM₁ m hm1 n hnt.le
        rw [← hXd] at this
        have h2 := mul_le_mul_of_nonneg_left this hΛ.le
        linarith [h2]
      linarith
    obtain ⟨T, hTd⟩ : ∃ T, T = Real.exp (Λ * ((φ + ζ) * m)) := ⟨_, rfl⟩
    have hT0 : 0 < T := by rw [hTd]; exact Real.exp_pos _
    have hset : (2 : ℝ) ^ ((φ + ζ) * m) = T := by rw [hTd, rpow_two_eq_exp, hΛdef]
    rw [hset]
    have hmain := largeTiles_prob_le P (fun ω => D (h ω)) m t hT0
    refine hmain.trans ?_
    have hsum : ∑ n ∈ Finset.range ⌈t * m⌉₊, ∑ q ∈ dyadicIdx n, P {ω | q ∈ tilingOf (D (h ω)) m} ≤
        ENNReal.ofReal ((⌈t * m⌉₊ : ℝ) * (b1 + b2)) := by
      refine (Finset.sum_le_sum hscale).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]
    refine (mul_le_mul_right hsum _).trans ?_
    rw [← ENNReal.ofReal_inv_of_pos hT0, ← ENNReal.ofReal_mul (inv_nonneg.2 hT0.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    -- real estimate
    have hc : (⌈t * m⌉₊ : ℝ) ≤ Real.exp (Λ * δ * m) := by
      have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ t * m)).le
      have h2 := hM₃ m hm3
      linarith
    have hα2 : Real.exp (Λ * (-(α * m))) = (2 : ℝ) ^ (-(α * m)) := by
      rw [rpow_two_eq_exp, hΛdef]
    have hTinv : T⁻¹ = Real.exp (-(Λ * ((φ + ζ) * m))) := by rw [hTd, Real.exp_neg]
    have hbb : 0 ≤ b1 + b2 := by linarith
    have step1 : T⁻¹ * ((⌈t * m⌉₊ : ℝ) * (b1 + b2)) ≤
        T⁻¹ * (Real.exp (Λ * δ * m) * (b1 + b2)) := by
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hT0.le)
      exact mul_le_mul_of_nonneg_right hc hbb
    refine step1.trans ?_
    have t2 : T⁻¹ * (Real.exp (Λ * δ * m) * b2) = Real.exp (Λ * (-(α * m))) := by
      rw [hTinv, hb2, ← Real.exp_add, ← Real.exp_add]; congr 1
      rw [hαdef, hδdef]; ring
    have t1 : T⁻¹ * (Real.exp (Λ * δ * m) * b1) ≤ C₁ * Real.exp (Λ * (-(α * m))) := by
      rw [hTinv, hb1]
      have : Real.exp (-(Λ * ((φ + ζ) * m))) * (Real.exp (Λ * δ * m) *
          (C₁ * Real.exp (Λ * (m * (2 * t - p * η))))) =
          C₁ * Real.exp (Λ * (m * (-(φ + ζ) + δ + (2 * t - p * η)))) := by
        rw [mul_left_comm (Real.exp (Λ * δ * m)), mul_left_comm (Real.exp _) C₁, ← Real.exp_add,
          ← Real.exp_add]
        congr 2; ring
      rw [this]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₁0
      have hab := abs_nonneg φ
      have hφa := neg_abs_le φ
      have : -(φ + ζ) + δ + (2 * t - p * η) ≤ -α := by
        rw [hpη, hδdef, hαdef]; linarith
      have := mul_le_mul_of_nonneg_left this hmpos.le
      have := mul_le_mul_of_nonneg_left this hΛ.le
      linarith
    have hEpos : 0 < Real.exp (Λ * (-(α * m))) := Real.exp_pos _
    have hmax : C₁ + 1 ≤ max (C₁ + 1) ((2 : ℝ) ^ (α * M)) := le_max_left _ _
    rw [← hα2]
    calc T⁻¹ * (Real.exp (Λ * δ * m) * (b1 + b2))
        = T⁻¹ * (Real.exp (Λ * δ * m) * b1) + T⁻¹ * (Real.exp (Λ * δ * m) * b2) := by ring
      _ ≤ C₁ * Real.exp (Λ * (-(α * m))) + Real.exp (Λ * (-(α * m))) := by rw [t2]; linarith
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hmax hEpos.le]
  · push Not at hm
    refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (1 : ℝ) ≤ (2 : ℝ) ^ (α * M) * (2 : ℝ) ^ (-(α * m)) := by
          rw [← Real.rpow_add (by norm_num)]
          refine Real.one_le_rpow (by norm_num) ?_
          have : (m : ℝ) ≤ M := by exact_mod_cast hm.le
          nlinarith
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- **Lemma 4.3**, first statement: with `ξ = xiGamma γ`, `Q = Q γ`, for `t ∈ (0, 1/(ξQ))` and
`ζ ∈ (0,1)` the number of tiles `S ∈ ℛ_m` with `|S| > 2^{-tm}` exceeds `2^{(φ(t)+ζ)m}` with
probability at most `C 2^{-αm}`, `φ(t) = 2t - (1 - tξQ)²/(2ξ²t)`. -/
theorem lem_4_3 {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {t : ℝ} (ht0 : 0 < t) (ht : t < 1 / (xiGamma γ * Q γ))
    {ζ : ℝ} (hζ : ζ ∈ Ioo (0 : ℝ) 1) :
    ∃ C α : ℝ, 0 < α ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistC), IsNormalizedWPGFF h P → ∀ m : ℕ,
        P {ω | (2 : ℝ) ^ ((2 * t - (1 - t * (xiGamma γ * Q γ)) ^ 2 / (2 * xiGamma γ ^ 2 * t) + ζ) *
            m) < ((largeTiles (D (h ω)) m t).card : ℝ)} ≤
          ENNReal.ofReal (C * (2 : ℝ) ^ (-(α * m))) :=
  lem_4_3_aux hγ0 hγ2 hD ht0 ht hζ.1

/-- **Lemma 4.3**, last statement: for `t < 1/(ξ(Q+2))` there is no tile of `ℛ_m` with
`|S| > 2^{-tm}` except with probability at most `C 2^{-αm}`. -/
theorem lem_4_3_empty {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {t : ℝ} (ht0 : 0 < t)
    (ht : t < 1 / (xiGamma γ * (Q γ + 2))) :
    ∃ C α : ℝ, 0 < α ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistC), IsNormalizedWPGFF h P → ∀ m : ℕ,
        P {ω | (largeTiles (D (h ω)) m t).Nonempty} ≤
          ENNReal.ofReal (C * (2 : ℝ) ^ (-(α * m))) := by
  have hξ := Base.xiGamma_pos hγ0
  have hQ := Base.Q_sub_two_pos hγ0 hγ2
  have hQp : 0 < Q γ := by linarith
  have hQ' : 0 < xiGamma γ * (Q γ + 2) := by positivity
  have h1 : t * (xiGamma γ * (Q γ + 2)) < 1 := by rwa [lt_div_iff₀ hQ'] at ht
  have h2 : t < 1 / (xiGamma γ * Q γ) := by
    rw [lt_div_iff₀ (by positivity)]; nlinarith
  obtain ⟨a, had⟩ : ∃ a, a = (1 - t * (xiGamma γ * Q γ)) ^ 2 / (2 * xiGamma γ ^ 2 * t) :=
    ⟨_, rfl⟩
  have hpos : 0 < 1 - t * (xiGamma γ * Q γ) := by
    rw [lt_div_iff₀ (by positivity)] at h2; linarith
  have ha2 : 2 * t < a := by
    rw [had, lt_div_iff₀ (by positivity)]
    have h3 : 2 * xiGamma γ * t < 1 - t * (xiGamma γ * Q γ) := by nlinarith
    have h4 := pow_lt_pow_left₀ h3 (by positivity) (two_ne_zero)
    nlinarith
  obtain ⟨C, α, hα, H⟩ := lem_4_3_aux hγ0 hγ2 hD ht0 h2 (ζ := (a - 2 * t) / 2) (by linarith)
  rw [← had] at H
  refine ⟨max C 1, α, hα, fun {Ω} _ P _ h hh m => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine prob_le_one.trans ?_
    simp only [Nat.cast_zero, mul_zero, neg_zero, Real.rpow_zero, mul_one]
    exact ENNReal.one_le_ofReal.2 (le_max_right _ _)
  · refine le_trans (measure_mono ?_) ((H P h hh m).trans (ENNReal.ofReal_le_ofReal ?_))
    · intro ω hω
      have hc : 1 ≤ (largeTiles (D (h ω)) m t).card := Finset.card_pos.2 hω
      have : (2 : ℝ) ^ ((2 * t - a + (a - 2 * t) / 2) * m) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by
          have : (0 : ℝ) < m := by exact_mod_cast hm
          nlinarith)
      exact this.trans_le (by exact_mod_cast hc)
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

end LQGMetricKPZ.Internal
