import LQGMetricKPZ.Internal.Sec2.UpperCover
import LQGMetricKPZ.Internal.Sec2.UpperReal
import LQGMetricKPZ.Internal.Reduction.Thick
import LQGMetricKPZ.Internal.KPZ.LowerReal

/-!
# Theorem 1.5, upper bound (internal)

`thm_1_5_upper`: for a deterministic measurable set `X` and `α ∈ [-2, 2]`, almost surely
`dim^γ(X ∩ T^α) ≤ (ξ(Q-α))⁻¹ max(dim⁰ X - α²/2, 0)`.

Proof: reduce to the normalized field (`exists_normalized_version`), then combine the countable family
of statements `ae_dimQ_thick_le` over `ζ = 1/(k+1)`, rational `ℓ` and `x` (`exists_upper_params`
supplies, for every `λ` above the target value, admissible parameters with `ℓ < λ`).  The value of the
target is below `4 d_γ/γ²` (`thickUpperBound_lt`), so the extremal case `X = ℂ`, `α = γ` is covered
(S1 P1).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal

open LQGMetric LQGMetric.Blueprint MeasureTheory Filter Topology Set
open scoped ENNReal

/-- **Theorem 1.5, upper bound** (tex:L676–L787, S1 §5.5), deterministic measurable `X`. -/
theorem thm_1_5_upper {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsGFFPlusCont h P)
    {H : ℝ → ℂ → Ω → ℝ} (hH : DFGPS.IsCircleAvgVersion h P H) {X : Set ℂ}
    (hX : MeasurableSet X) {α : ℝ} (hα : α ∈ Icc (-2 : ℝ) 2) :
    ∀ᵐ ω ∂P, dimQ (D (h ω)) (X ∩ thickPts (fun ε z => H ε z ω) α) ≤
      ENNReal.ofReal ((xiGamma γ * (Q γ - α))⁻¹ * max ((dimH X).toReal - α ^ 2 / 2) 0) := by
  obtain ⟨g, Hg, hg, hHg, hdim, hthick⟩ := exists_normalized_version hD hh hH
  set d : ℝ := (dimH X).toReal with hd
  have hdH : dimH X = ENNReal.ofReal d := by
    rw [hd, ENNReal.ofReal_toReal]
    exact ne_top_of_le_ne_top ENNReal.ofNat_ne_top (dimH_le_two X)
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  have hd2 : d ≤ 2 := by
    have := dimH_le_two X
    rw [hdH] at this
    have h2 : ENNReal.ofReal d ≤ ENNReal.ofReal 2 := by simpa using this
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 h2
  set V : ℝ := (xiGamma γ * (Q γ - α))⁻¹ * max (d - α ^ 2 / 2) 0 with hV
  set B : ℝ := 4 * dGamma γ / γ ^ 2 with hB
  have hVB : V < B := thickUpperBound_lt hγ0 hγ2 hα.2 hd2
  have hξ : 0 < xiGamma γ := DG.xiGamma_pos hγ0
  have hQ : 2 < Q γ := Q_gt_two_upper hγ0 hγ2
  have hV0 : 0 ≤ V := by
    have : 0 < xiGamma γ * (Q γ - α) := mul_pos hξ (by linarith [hα.2])
    positivity
  -- the countable family of almost sure statements
  have hfam : ∀ᵐ ω ∂P, ∀ (k : ℕ) (ℓ x : ℚ), 0 < (ℓ : ℝ) → (ℓ : ℝ) < B →
      (1 / ((k : ℝ) + 1)) ^ 2 < 1 / 2 → d < x →
      (∃ ν : ℝ, (ν = 0 ∨ (0 < mLo α (1 / ((k : ℝ) + 1)) ∧
          ν ≤ mLo α (1 / ((k : ℝ) + 1)) ^ 2 / 2) ∨
        (mHi α (1 / ((k : ℝ) + 1)) < 0 ∧ ν ≤ mHi α (1 / ((k : ℝ) + 1)) ^ 2 / 2)) ∧
        (x : ℝ) < xiGamma γ * (Q γ - mHi α (1 / ((k : ℝ) + 1))) * ℓ + ν) →
      dimQ (D (g ω)) (X ∩ thickPts (fun ε z => Hg ε z ω) α) ≤ ENNReal.ofReal ℓ := by
    rw [ae_all_iff]; intro k
    rw [ae_all_iff]; intro ℓ
    rw [ae_all_iff]; intro x
    by_cases hc : 0 < (ℓ : ℝ) ∧ (ℓ : ℝ) < B ∧ (1 / ((k : ℝ) + 1)) ^ 2 < 1 / 2 ∧ d < x ∧
      (∃ ν : ℝ, (ν = 0 ∨ (0 < mLo α (1 / ((k : ℝ) + 1)) ∧
          ν ≤ mLo α (1 / ((k : ℝ) + 1)) ^ 2 / 2) ∨
        (mHi α (1 / ((k : ℝ) + 1)) < 0 ∧ ν ≤ mHi α (1 / ((k : ℝ) + 1)) ^ 2 / 2)) ∧
        (x : ℝ) < xiGamma γ * (Q γ - mHi α (1 / ((k : ℝ) + 1))) * ℓ + ν)
    · obtain ⟨h1, h2, h3, h4, ν, h5, h6⟩ := hc
      have hxX : dimH X < ENNReal.ofReal x := by
        rw [hdH]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 h4
      have hζ0 : 0 < 1 / ((k : ℝ) + 1) := by positivity
      filter_upwards [ae_dimQ_thick_le hγ0 hγ2 hD hg hHg (X := X) (α := α) hζ0 h3 h1 h2 hxX h5 h6]
        with ω hω
      intro _ _ _ _ _
      exact hω
    · exact Eventually.of_forall fun ω h1 h2 h3 h4 h5 => absurd ⟨h1, h2, h3, h4, h5⟩ hc
  filter_upwards [hfam, hdim] with ω hω hq
  rw [hq, hthick ω α]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  set δ : ℝ := min (ε : ℝ) ((B - V) / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by exact_mod_cast hε) (by linarith)
  obtain ⟨k, ℓ, x, ν, hℓ0, hℓlam, hdx, hk, hν, hxe⟩ :=
    exists_upper_params hγ0 hγ2 (d := d) (lam := V + δ) hα.2 (by linarith)
  have hℓB : (ℓ : ℝ) < B := by
    have : δ ≤ (B - V) / 2 := min_le_right _ _
    linarith
  have := hω k ℓ x hℓ0 hℓB hk hdx ⟨ν, hν, hxe⟩
  refine this.trans ?_
  have h1 : ENNReal.ofReal (ℓ : ℝ) ≤ ENNReal.ofReal (V + δ) :=
    ENNReal.ofReal_le_ofReal hℓlam.le
  refine h1.trans ?_
  rw [ENNReal.ofReal_add hV0 hδ0.le]
  gcongr
  calc ENNReal.ofReal δ ≤ ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_le_ofReal (min_le_left _ _)
    _ = ε := ENNReal.ofReal_coe_nnreal

end LQGMetricKPZ.Internal
