import LQGMetricKPZ.Internal.BaseInputs
import LQGMetricKPZ.Internal.Holder.Deterministic

/-!
# Almost sure local bi-Hölder bounds for the strong LQG metric (DFGPS Theorem 1.7, positive halves)

From the polynomially-high-probability estimate of DFGPS Proposition 3.18 (`Base.dfgpsProp3_18`)
with `𝕣 = 1`, a Borel–Cantelli-type argument gives, almost surely and for every closed ball
`B̄_R(0)`, a scale `ε > 0` on which `|u-v|^χ' ≤ D_h(u,v) ≤ |u-v|^χ`; `Deterministic.lean` turns this
into global constants on the ball.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ

open LQGMetric LQGMetric.Blueprint MeasureTheory Filter Topology Metric Set

/-- one ball: a.s. there is a scale `ε` with the two-sided local bounds on `B̄_R(0)` -/
theorem holder_local_ae_ball {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P)
    {χ χ' : ℝ} (hχ0 : 0 < χ) (hχ : χ < xiGamma γ * (Q γ - 2))
    (hχ' : xiGamma γ * (Q γ + 2) < χ') (R : ℝ) :
    ∀ᵐ ω ∂P, ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ closedBall (0 : ℂ) R, ∀ v ∈ closedBall (0 : ℂ) R,
      ‖u - v‖ ≤ ε → ‖u - v‖ ^ χ' ≤ (D (h ω)).1 (u, v) ∧ (D (h ω)).1 (u, v) ≤ ‖u - v‖ ^ χ := by
  obtain ⟨p, hp, C, ε₀, hε₀, H⟩ := Base.dfgpsProp3_18 γ hγ0 hγ2 D _ (GM.gm_eq1_15 hγ0 hD)
    (closedBall (0 : ℂ) R) (isCompact_closedBall _ _) χ χ' hχ0 hχ hχ'
  set E : ℝ → Set DistC := fun ε => {g : DistC |
        ∀ u ∈ scaleSet 1 0 (closedBall (0 : ℂ) R), ∀ v ∈ scaleSet 1 0 (closedBall (0 : ℂ) R),
          ‖u - v‖ ≤ ε * 1 →
          ‖(u - v) / (1 : ℝ)‖ ^ χ' ≤
            ((fun r : ℝ => r ^ (xiGamma γ * Q γ)) 1)⁻¹ * Real.exp (-xiGamma γ * circleAvg g 1 0) *
              (D g).1 (u, v) ∧
          ((fun r : ℝ => r ^ (xiGamma γ * Q γ)) 1)⁻¹ * Real.exp (-xiGamma γ * circleAvg g 1 0) *
              (D g).1 (u, v) ≤ ‖(u - v) / (1 : ℝ)‖ ^ χ} with hE
  set ε : ℕ → ℝ := fun n => ε₀ / 2 * (1 / 2) ^ n with hεdef
  have hεpos : ∀ n, 0 < ε n := fun n => by positivity
  have hεlt : ∀ n, ε n < ε₀ := fun n => by
    have : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have : ε n ≤ ε₀ / 2 := by
      calc ε n = ε₀ / 2 * (1 / 2) ^ n := rfl
        _ ≤ ε₀ / 2 * 1 := by gcongr
        _ = ε₀ / 2 := mul_one _
    linarith
  have hB : ∀ n, P (h ⁻¹' E (ε n))ᶜ ≤ ENNReal.ofReal (C * ε n ^ p) := fun n =>
    H P h hh (ε n) ⟨hεpos n, hεlt n⟩ 1 one_pos
  have hlim : Tendsto (fun n => ENNReal.ofReal (C * ε n ^ p)) atTop (𝓝 0) := by
    have h0 : Tendsto ε atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (ε₀ / 2)
      simpa [hεdef] using this
    have h1 : Tendsto (fun x : ℝ => C * x ^ p) (𝓝 0) (𝓝 0) := by
      have := ((Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.const_mul C)
      simpa [Real.zero_rpow hp.ne'] using this
    have h2 := ENNReal.tendsto_ofReal (h1.comp h0)
    simpa using h2
  have hzero : P (⋂ n, (h ⁻¹' E (ε n))ᶜ) = 0 := by
    refine le_antisymm ?_ bot_le
    refine ge_of_tendsto' hlim fun n => ?_
    exact (measure_mono (iInter_subset _ n)).trans (hB n)
  have hae : ∀ᵐ ω ∂P, ω ∉ ⋂ n, (h ⁻¹' E (ε n))ᶜ :=
    measure_eq_zero_iff_ae_notMem.mp hzero
  filter_upwards [hae, hh.2] with ω hω hca
  simp only [mem_iInter, mem_compl_iff, not_forall, not_not, mem_preimage] at hω
  obtain ⟨n, hn⟩ := hω
  refine ⟨ε n, hεpos n, fun u hu v hv huv => ?_⟩
  have hsc : scaleSet 1 0 (closedBall (0 : ℂ) R) = closedBall (0 : ℂ) R := by
    simp [scaleSet]
  have := hn u (by rw [hsc]; exact hu) v (by rw [hsc]; exact hv) (by simpa using huv)
  simpa [hca] using this

/-- a.s., simultaneously for all integer radii, there is a scale with the local bounds -/
theorem holder_local_ae {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P)
    {χ χ' : ℝ} (hχ0 : 0 < χ) (hχ : χ < xiGamma γ * (Q γ - 2))
    (hχ' : xiGamma γ * (Q γ + 2) < χ') :
    ∀ᵐ ω ∂P, ∀ n : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ closedBall (0 : ℂ) n, ∀ v ∈ closedBall (0 : ℂ) n,
      ‖u - v‖ ≤ ε → ‖u - v‖ ^ χ' ≤ (D (h ω)).1 (u, v) ∧ (D (h ω)).1 (u, v) ≤ ‖u - v‖ ^ χ :=
  ae_all_iff.mpr fun n => holder_local_ae_ball hγ0 hγ2 hD P hh hχ0 hχ hχ' n

/-- every `R > 0` is dominated by an integer; closed balls are monotone -/
theorem exists_nat_ball {R : ℝ} : ∃ n : ℕ, closedBall (0 : ℂ) R ⊆ closedBall (0 : ℂ) n := by
  obtain ⟨n, hn⟩ := exists_nat_ge R
  exact ⟨n, closedBall_subset_closedBall (x := (0 : ℂ)) hn⟩

/-- **(1)** a.s. upper Hölder bound with exponent `χ < ξ(Q-2)` on every compact ball -/
theorem holder_upper_ae {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P)
    {χ : ℝ} (hχ0 : 0 < χ) (hχ : χ < xiGamma γ * (Q γ - 2)) :
    ∀ᵐ ω ∂P, ∀ R : ℝ, 0 < R → ∃ C : ℝ, ∀ u ∈ closedBall (0 : ℂ) R,
      ∀ v ∈ closedBall (0 : ℂ) R, (D (h ω)).1 (u, v) ≤ C * ‖u - v‖ ^ χ := by
  have hξ := Base.xiGamma_pos hγ0
  have hQ := Base.Q_sub_two_pos hγ0 hγ2
  have hQ2 : 0 < Q γ + 2 := by linarith
  filter_upwards [holder_local_ae hγ0 hγ2 hD P hh hχ0 hχ
    (by nlinarith : xiGamma γ * (Q γ + 2) < xiGamma γ * (Q γ + 2) + 1)] with ω hω R _
  obtain ⟨n, hn⟩ := exists_nat_ball (R := R)
  obtain ⟨ε, hε, H⟩ := hω n
  obtain ⟨C, hC⟩ := holder_upper_const (D (h ω)) hχ0 hε (fun u hu v hv huv => (H u hu v hv huv).2)
  exact ⟨C, fun u hu v hv => hC u (hn hu) v (hn hv)⟩

/-- **(2)** a.s. lower (inverse-Hölder) bound with exponent `χ' > ξ(Q+2)` on every compact ball -/
theorem holder_lower_ae {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P)
    {χ' : ℝ} (hχ' : xiGamma γ * (Q γ + 2) < χ') :
    ∀ᵐ ω ∂P, ∀ R : ℝ, 0 < R → ∃ C : ℝ, ∀ u ∈ closedBall (0 : ℂ) R,
      ∀ v ∈ closedBall (0 : ℂ) R, ‖u - v‖ ≤ C * (D (h ω)).1 (u, v) ^ (1 / χ') := by
  have hξ := Base.xiGamma_pos hγ0
  have hQ := Base.Q_sub_two_pos hγ0 hγ2
  have hχ0 : 0 < xiGamma γ * (Q γ - 2) / 2 := by positivity
  have hQ2 : 0 < Q γ + 2 := by linarith
  have hχ'0 : 0 < χ' := lt_trans (by positivity) hχ'
  filter_upwards [holder_local_ae hγ0 hγ2 hD P hh hχ0 (by linarith) hχ'] with ω hω R _
  obtain ⟨n, hn⟩ := exists_nat_ball (R := R)
  obtain ⟨ε, hε, H⟩ := hω n
  obtain ⟨C, hC⟩ := holder_lower_const (D (h ω)) hχ'0 hε (fun u hu v hv huv => (H u hu v hv huv).1)
  exact ⟨C, fun u hu v hv => hC u (hn hu) v (hn hv)⟩

end LQGMetricKPZ
