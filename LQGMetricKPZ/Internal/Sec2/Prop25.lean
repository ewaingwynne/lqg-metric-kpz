import LQGMetricKPZ.Internal.Sec2.Prop25Core
import LQGMetricKPZ.Internal.CircleAvg.Lem23
import LQGMetricKPZ.Internal.BaseInputs
import LQGMetricKPZ.Internal.Reduction.Normalize

/-!
# Proposition 2.5 for the normalized field

Almost surely, simultaneously for all sets `X ⊆ ℂ`,
`dim⁰(X ∩ T^α) ≤ ξ(Q - α) · dim^γ(X ∩ T^α)` where `T^α` is the set of `α`-thick points of the
version `H` (S1 P3, P11).  The almost sure event is the intersection over `ζ = 1/(k+2)` of the
Lemma 2.3 event (`ρ = ζ²`), the lattice event of Lemma 2.6 (`τ = ζ`) and the length-space event;
it does not depend on `α` or `X`.  The deterministic argument is `prop25_block` (2.23) applied to the
blocks of Lemma 2.1 for `X' = X ∩ T^α`, then `ζ → 0`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal

open LQGMetric LQGMetric.Blueprint Set Metric Filter Topology MeasureTheory
open scoped ENNReal

/-- The parameters `ζ_k = 1/(k+2)`. -/
noncomputable def zetaSeq (k : ℕ) : ℝ := 1 / ((k : ℝ) + 2)

theorem zetaSeq_pos (k : ℕ) : 0 < zetaSeq k := by unfold zetaSeq; positivity

theorem zetaSeq_le_half (k : ℕ) : zetaSeq k ≤ 1 / 2 := by
  unfold zetaSeq
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

theorem tendsto_zetaSeq : Tendsto zetaSeq atTop (𝓝 0) := by
  refine (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1) |>.congr
    fun k => ?_
  simp [zetaSeq]; ring_nf

/-- **Proposition 2.5, normalized field.** -/
theorem prop25_normalized {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P)
    {H : ℝ → ℂ → Ω → ℝ} (hH : DFGPS.IsCircleAvgVersion h P H) {α : ℝ} (hα : α ≤ 2) :
    ∀ᵐ ω ∂P, ∀ X : Set ℂ,
      dimH (X ∩ thickPts (fun ε z => H ε z ω) α) ≤
        ENNReal.ofReal (xiGamma γ * (Q γ - α)) *
          LQGMetricKPZ.dimQ (D (h ω)) (X ∩ thickPts (fun ε z => H ε z ω) α) := by
  have hξ : 0 < xiGamma γ := LQGMetricKPZ.Base.xiGamma_pos hγ0
  have hQ : 0 < Q γ - 2 := LQGMetricKPZ.Base.Q_sub_two_pos hγ0 hγ2
  have hc : 0 < xiGamma γ * (Q γ - α) := mul_pos hξ (by linarith)
  have hlen : ∀ᵐ ω ∂P, (D (h ω)).IsLength :=
    hD.length P h (isGFFPlusCont_of_isWholePlaneGFF' hh.1)
  have h23 : ∀ᵐ ω ∂P, ∀ k : ℕ, Lem23Event (fun ε z => H ε z ω) (zetaSeq k) := by
    rw [ae_all_iff]
    intro k
    have hz0 := zetaSeq_pos k
    have hz2 : zetaSeq k ^ 2 < 1 / 2 := by
      have := zetaSeq_le_half k
      nlinarith
    filter_upwards [lem23_circleAvg_continuity hh.1 hH (ρ := zetaSeq k ^ 2) (by positivity) hz2]
      with ω hω
    exact hω
  have h26 : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ R : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ a b : ℤ,
      ‖latticePt n a b‖ ≤ R →
      LatBound (xiGamma γ) (Q γ) (zetaSeq k) (D (h ω)) (fun ε z => H ε z ω) n (latticePt n a b) := by
    rw [ae_all_iff]
    intro k
    exact lem26_ae hγ0 hγ2 hD (zetaSeq_pos k) P hh hH
  filter_upwards [hlen, h23, h26] with ω hl hω23 hω26 X
  set Y : Set ℂ := X ∩ thickPts (fun ε z => H ε z ω) α with hY
  set q := LQGMetricKPZ.dimQ (D (h ω)) Y with hq
  have hk : ∀ k : ℕ, 0 < xiGamma γ * (Q γ - mLo α (zetaSeq k)) + zetaSeq k →
      dimH Y ≤ ENNReal.ofReal (xiGamma γ * (Q γ - mLo α (zetaSeq k)) + zetaSeq k) * q := by
    intro k he
    have hz0 := zetaSeq_pos k
    have hz1 : zetaSeq k < 1 := by linarith [zetaSeq_le_half k]
    refine dimH_le_mul_dimQ_of_levels (D (h ω)) (Z := fun n => thickBlock (fun ε z => H ε z ω) α (zetaSeq k) n Y)
      (inter_thickPts_subset_iUnion _ α hz0 X) (fun n => thickBlock_subset _ _ _ _ _) _ fun n => ?_
    exact prop25_block hξ hz0 hz0 hz1 he hl (hω23 k) (hω26 k) Y n
  have hlim : Tendsto (fun k : ℕ => xiGamma γ * (Q γ - mLo α (zetaSeq k)) + zetaSeq k) atTop
      (𝓝 (xiGamma γ * (Q γ - α))) := by
    have h1 := (tendsto_mLo α).comp tendsto_zetaSeq
    have := ((h1.const_sub (Q γ)).const_mul (xiGamma γ)).add tendsto_zetaSeq
    simpa using this
  have hpos : ∀ᶠ k : ℕ in atTop, 0 < xiGamma γ * (Q γ - mLo α (zetaSeq k)) + zetaSeq k :=
    hlim.eventually (lt_mem_nhds hc)
  by_cases hqtop : q = ⊤
  · rw [hqtop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne']; exact le_top
  have hlim' : Tendsto (fun k : ℕ =>
      ENNReal.ofReal (xiGamma γ * (Q γ - mLo α (zetaSeq k)) + zetaSeq k) * q) atTop
      (𝓝 (ENNReal.ofReal (xiGamma γ * (Q γ - α)) * q)) :=
    ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hlim) (Or.inr hqtop)
  exact ge_of_tendsto hlim' (hpos.mono fun k hk' => hk k hk')

end LQGMetricKPZ.Internal
