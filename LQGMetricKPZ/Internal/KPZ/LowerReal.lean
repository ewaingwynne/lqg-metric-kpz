import LQGMetricKPZ.Internal.KPZ.Lem31
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Complex.Basic

/-!
# Real analysis for the lower bound of Theorem 1.4

* `kpzF γ s = ξQ s - ξ² s²/2` and the factorisation `kpzF γ s - 2 = (ξ²/2)(s - d_γ)(4d_γ/γ² - s)`,
  so `kpzF γ d_γ = 2` and `kpzF γ s > 2` on `(d_γ, 4d_γ/γ²)` (S2 §2.3, repair P2).
* `derive_of_rational`: if `s ≤ ℓ` holds for all rational `ℓ ∈ (0, 4d_γ/γ²)` and rational `x` with
  `dim_H X < x < kpzF γ ℓ`, then `s ≤ d_γ` and `kpzF γ s ≤ dim_H X`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal

open LQGMetric
open scoped ENNReal

/-- the KPZ function `ξQ s - ξ² s²/2` -/
noncomputable def kpzF (γ s : ℝ) : ℝ := xiGamma γ * Q γ * s - xiGamma γ ^ 2 * s ^ 2 / 2

theorem kpzF_continuous (γ : ℝ) : Continuous (kpzF γ) := by
  unfold kpzF; fun_prop

theorem kpzF_zero (γ : ℝ) : kpzF γ 0 = 0 := by simp [kpzF]

/-- the factorisation of `kpzF γ s - 2` -/
theorem kpzF_sub_two {γ : ℝ} (hγ0 : 0 < γ) (s : ℝ) :
    kpzF γ s - 2 = xiGamma γ ^ 2 / 2 * (s - dGamma γ) * (4 * dGamma γ / γ ^ 2 - s) := by
  have hd : 0 < dGamma γ := DG.dGamma_pos γ
  have hξ : xiGamma γ = γ / dGamma γ := rfl
  unfold kpzF Q
  rw [hξ]
  field_simp
  ring

theorem dGamma_lt_four_div {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) :
    dGamma γ < 4 * dGamma γ / γ ^ 2 := by
  have hd : 0 < dGamma γ := DG.dGamma_pos γ
  rw [lt_div_iff₀ (by positivity)]
  have h4 : γ ^ 2 < 4 := by nlinarith
  nlinarith [mul_lt_mul_of_pos_left h4 hd]

theorem two_lt_kpzF {γ : ℝ} (hγ0 : 0 < γ) {s : ℝ} (h1 : dGamma γ < s)
    (h2 : s < 4 * dGamma γ / γ ^ 2) : 2 < kpzF γ s := by
  have hξ : 0 < xiGamma γ := Base.xiGamma_pos hγ0
  have := kpzF_sub_two hγ0 s
  have hpos : 0 < xiGamma γ ^ 2 / 2 * (s - dGamma γ) * (4 * dGamma γ / γ ^ 2 - s) := by
    have : 0 < s - dGamma γ := by linarith
    have : 0 < 4 * dGamma γ / γ ^ 2 - s := by linarith
    positivity
  linarith

/-- `dim_H X ≤ 2` for `X ⊆ ℂ` -/
theorem dimH_le_two (X : Set ℂ) : dimH X ≤ 2 := by
  calc dimH X ≤ dimH (Set.univ : Set ℂ) := dimH_mono (Set.subset_univ _)
    _ = 2 := by
      rw [Real.dimH_univ_eq_finrank, Complex.finrank_real_complex]; norm_num

/-- From the rational family of a.s. statements to the two conclusions. -/
theorem derive_of_rational {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {X : Set ℂ} {s : ℝ≥0∞}
    (H : ∀ ℓ x : ℚ, 0 < (ℓ : ℝ) → (ℓ : ℝ) < 4 * dGamma γ / γ ^ 2 → dimH X < ENNReal.ofReal x →
      (x : ℝ) < kpzF γ ℓ → s ≤ ENNReal.ofReal ℓ) :
    s ≤ ENNReal.ofReal (dGamma γ) ∧ kpzF γ s.toReal ≤ (dimH X).toReal := by
  have hd : 0 < dGamma γ := DG.dGamma_pos γ
  have hB := dGamma_lt_four_div hγ0 hγ2
  have hX2 := dimH_le_two X
  have hXtop : dimH X ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hX2
  have hX0 : 0 ≤ (dimH X).toReal := ENNReal.toReal_nonneg
  have hXr : dimH X = ENNReal.ofReal (dimH X).toReal := (ENNReal.ofReal_toReal hXtop).symm
  have h1 : s ≤ ENNReal.ofReal (dGamma γ) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨r, hr0, hdr, hrs⟩ := ENNReal.lt_iff_exists_real_btwn.1 hcon
    have hdr' : dGamma γ < r := (ENNReal.ofReal_lt_ofReal_iff'.1 hdr).1
    obtain ⟨ℓ, hℓ1, hℓ2⟩ := exists_rat_btwn (lt_min hdr' hB)
    have hℓd : dGamma γ < ℓ := hℓ1
    have hℓr : (ℓ : ℝ) < r := lt_of_lt_of_le hℓ2 (min_le_left _ _)
    have hℓB : (ℓ : ℝ) < 4 * dGamma γ / γ ^ 2 := lt_of_lt_of_le hℓ2 (min_le_right _ _)
    have hF := two_lt_kpzF hγ0 hℓd hℓB
    obtain ⟨x, hx1, hx2⟩ := exists_rat_btwn hF
    have hxpos : (0 : ℝ) < x := by linarith
    have hdx : dimH X < ENNReal.ofReal x := by
      refine lt_of_le_of_lt hX2 ?_
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
      exact (ENNReal.ofReal_lt_ofReal_iff hxpos).2 hx1
    have := H ℓ x (by linarith) hℓB hdx hx2
    have h3 : ENNReal.ofReal (ℓ : ℝ) ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal hℓr.le
    exact absurd (lt_of_le_of_lt (this.trans h3) hrs) (lt_irrefl _)
  refine ⟨h1, ?_⟩
  have hstop : s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
  by_contra hcon
  push Not at hcon
  set t := s.toReal with ht
  have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
  have htpos : 0 < t := by
    rcases ht0.eq_or_lt with h0 | h0
    · rw [← h0, kpzF_zero] at hcon
      linarith
    · exact h0
  have hopen : IsOpen {u : ℝ | (dimH X).toReal < kpzF γ u} :=
    isOpen_lt continuous_const (kpzF_continuous γ)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen t hcon
  obtain ⟨ℓ, hℓ1, hℓ2⟩ := exists_rat_btwn (max_lt (sub_lt_self t hδ) htpos)
  have hℓt : (ℓ : ℝ) < t := hℓ2
  have hℓ0 : 0 < (ℓ : ℝ) := lt_of_le_of_lt (le_max_right _ _) hℓ1
  have hℓδ : (ℓ : ℝ) ∈ Metric.ball t δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor
    · linarith [le_max_left (t - δ) 0]
    · linarith
  have hFℓ : (dimH X).toReal < kpzF γ ℓ := hball hℓδ
  have hℓB : (ℓ : ℝ) < 4 * dGamma γ / γ ^ 2 := by
    have : t ≤ dGamma γ := (ENNReal.toReal_le_of_le_ofReal hd.le h1)
    linarith
  obtain ⟨x, hx1, hx2⟩ := exists_rat_btwn hFℓ
  have hxpos : (0 : ℝ) < x := by linarith
  have hdx : dimH X < ENNReal.ofReal x := by
    rw [hXr]
    exact (ENNReal.ofReal_lt_ofReal_iff hxpos).2 hx1
  have := H ℓ x hℓ0 hℓB hdx hx2
  have h5 : t ≤ ℓ := ENNReal.toReal_le_of_le_ofReal hℓ0.le this
  linarith

end LQGMetricKPZ.Internal
