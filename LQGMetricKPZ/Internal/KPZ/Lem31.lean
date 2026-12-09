import LQGMetricKPZ.Internal.KPZ.Lem31Gauss

/-!
# Lemma 3.1: moments of the local `D_h`-diameter

Gwynne–Pfeffer, Lemma 3.1 (tex:L955–989), in the Lean form of S2 §2.2 step 7: for
`p ∈ (0, 4 d_γ/γ²)` and a compact `K`, for every `η > 0` there is `r₀ > 0` such that for all
`r < r₀`, `z ∈ K`:
`E[(sup_{u,v ∈ B_r(z)} D_h(u,v))^p] ≤ r^{ξQp - ξ²p²/2 - η}`,
uniformly over probability spaces carrying a normalized whole-plane GFF.

Repair P4: Hölder with a *fixed* conjugate exponent `q = q(η) > 1` (no slowly decaying `q`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal

open LQGMetric LQGMetric.Blueprint MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- the diameter of the `D`-image of a Euclidean ball is bounded by the internal diameter -/
theorem ediam_ball_le_internalDiam (D : ContMetric) (z : ℂ) (r : ℝ) :
    Metric.ediam (D.pt '' Metric.ball z r) ≤ internalDiam D (Metric.ball z r)
      (Metric.ball z (2 * r)) := by
  refine Metric.ediam_le fun x hx y hy => ?_
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  calc edist (D.pt u) (D.pt v)
      ≤ D.internal (Metric.ball z (2 * r)) u v :=
        MetricGeometry.edist_le_internalEDist _ _ _
    _ ≤ internalDiam D (Metric.ball z r) (Metric.ball z (2 * r)) := by
        unfold internalDiam
        refine le_trans ?_ (le_iSup₂ (f := fun u (_ : u ∈ Metric.ball z r) =>
          ⨆ v ∈ Metric.ball z r, D.internal (Metric.ball z (2 * r)) u v) u hu)
        exact le_iSup₂ (f := fun v (_ : v ∈ Metric.ball z r) =>
          D.internal (Metric.ball z (2 * r)) u v) v hv


/-- The Hölder step of Lemma 3.1, for a fixed conjugate pair `q' , q`: for `z`, `r ≤ 1/2`,
`E[(ediam D(B_r(z)))^p] ≤ (E e^{ξ p q' h_1(z)})^{1/q'} (E Y^{pq})^{1/q}`. -/
theorem lintegral_ediam_le_holder {γ : ℝ} {D : DistC → ContMetric} {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistC}
    (hh : IsNormalizedWPGFF h P) {p q q' : ℝ} (hp : 0 < p) (hqq : q'.HolderConjugate q)
    (z : ℂ) (r : ℝ)
    (hY : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (-(xiGamma γ * circleAvg (h ω) 1 z))) *
          internalDiam (D (h ω)) (Metric.ball z r) (Metric.ball z (2 * r))) P) :
    ∫⁻ ω, internalDiam (D (h ω)) (Metric.ball z r) (Metric.ball z (2 * r)) ^ p ∂P ≤
      (∫⁻ ω, ENNReal.ofReal (Real.exp ((xiGamma γ * p * q') * circleAvg (h ω) 1 z)) ∂P) ^ (1 / q') *
      (∫⁻ ω, (ENNReal.ofReal (Real.exp (-(xiGamma γ * circleAvg (h ω) 1 z))) *
          internalDiam (D (h ω)) (Metric.ball z r) (Metric.ball z (2 * r))) ^ (p * q) ∂P) ^ (1 / q) := by
  set ξ := xiGamma γ
  set Y : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (-(ξ * circleAvg (h ω) 1 z))) *
          internalDiam (D (h ω)) (Metric.ball z r) (Metric.ball z (2 * r)) with hYdef
  set E : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (ξ * circleAvg (h ω) 1 z)) with hEdef
  have hAm : Measurable fun ω => circleAvg (h ω) 1 z :=
    (measurable_circleAvg_left 1 z).comp hh.1.measurable
  have hEm : Measurable E := ENNReal.measurable_ofReal.comp
    (Real.measurable_exp.comp (measurable_const.mul hAm))
  have hq0 : 0 < q := hqq.symm.pos
  have hq'0 : 0 < q' := hqq.pos
  have hpt : ∀ ω, internalDiam (D (h ω)) (Metric.ball z r) (Metric.ball z (2 * r)) =
      E ω * Y ω := by
    intro ω
    simp only [hEdef, hYdef]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    simp
  calc ∫⁻ ω, internalDiam (D (h ω)) (Metric.ball z r) (Metric.ball z (2 * r)) ^ p ∂P
      ≤ ∫⁻ ω, (E ω ^ p * Y ω ^ p) ∂P := by
        refine lintegral_mono fun ω => ?_
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le, hpt ω]
    _ ≤ (∫⁻ ω, (E ω ^ p) ^ q' ∂P) ^ (1 / q') * (∫⁻ ω, (Y ω ^ p) ^ q ∂P) ^ (1 / q) := by
        have := ENNReal.lintegral_mul_le_Lp_mul_Lq P hqq (f := fun ω => E ω ^ p)
          (g := fun ω => Y ω ^ p) (hEm.pow_const p).aemeasurable (hY.pow_const p)
        simpa using this
    _ = _ := by
        congr 2
        · refine lintegral_congr fun ω => ?_
          simp only [hEdef]
          rw [← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le
            (by positivity), ← Real.exp_mul]
          rw [show ξ * circleAvg (h ω) 1 z * (p * q') = ξ * p * q' * circleAvg (h ω) 1 z by ring]
        · refine lintegral_congr fun ω => ?_
          rw [← ENNReal.rpow_mul]


/-- **Lemma 3.1**, internal-diameter form (with an a.e. measurable majorant of the sup of `D_h`).
For `p ∈ (0, 4 d_γ/γ²)`, a compact `K` and `η > 0` there is `r₀ > 0`, depending only on
`γ, D, p, K, η`, such that for every probability space carrying a normalized whole-plane GFF `h`,
every `r ∈ (0, r₀)` and `z ∈ K`, the internal diameter `D_h(B_r(z); B_{2r}(z))` is a.e. measurable
and `E[(·)^p] ≤ r^{ξQp - ξ²p²/2 - η}`. -/
theorem lem_3_1_internal {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {p : ℝ} (hp0 : 0 < p) (hp : p < 4 * dGamma γ / γ ^ 2)
    {K : Set ℂ} (hK : IsCompact K) {η : ℝ} (hη : 0 < η) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (h : Ω → DistC), IsNormalizedWPGFF h P →
      ∀ r : ℝ, 0 < r → r < r₀ → ∀ z ∈ K,
        AEMeasurable (fun ω => internalDiam (D (h ω)) (Metric.ball z r) (Metric.ball z (2 * r))) P ∧
        ∫⁻ ω, internalDiam (D (h ω)) (Metric.ball z r) (Metric.ball z (2 * r)) ^ p ∂P ≤
          ENNReal.ofReal (r ^ (xiGamma γ * Q γ * p - xiGamma γ ^ 2 * p ^ 2 / 2 - η)) := by
  set ξ := xiGamma γ with hξdef
  have hξ : 0 < ξ := Base.xiGamma_pos hγ0
  set B := 4 * dGamma γ / γ ^ 2 with hB
  -- choice of the Hölder exponent `q = 1 + ε`
  set ε : ℝ := min ((B / p - 1) / 2) (η / (ξ ^ 2 * p ^ 2)) with hε
  have hBp : 1 < B / p := by rw [lt_div_iff₀ hp0]; linarith
  have hε0 : 0 < ε := lt_min (by linarith) (by positivity)
  have hε1 : ε ≤ (B / p - 1) / 2 := min_le_left _ _
  have hε2 : ε ≤ η / (ξ ^ 2 * p ^ 2) := min_le_right _ _
  set q : ℝ := 1 + ε with hq
  have hq1 : 1 < q := by linarith
  have hpq : p * q < B := by
    have : q < B / p := by rw [hq]; linarith
    rwa [lt_div_iff₀ hp0, mul_comm] at this
  have hδ : ξ ^ 2 * p ^ 2 * (q - 1) / 2 < η := by
    have : ξ ^ 2 * p ^ 2 * ε ≤ η := by
      have := mul_le_mul_of_nonneg_left hε2 (by positivity : 0 ≤ ξ ^ 2 * p ^ 2)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    have hq' : q - 1 = ε := by rw [hq]; ring
    rw [hq']; linarith
  obtain ⟨C, hC0, hC⟩ := moment_unit hγ0 hγ2 hD (p := p * q) (by positivity) hpq
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  set R' : ℝ := max R 0 with hR'
  have hR'0 : 0 ≤ R' := le_max_right _ _
  have hqq : (q.conjExponent).HolderConjugate q := (Real.HolderConjugate.conjExponent hq1).symm
  set q' : ℝ := q.conjExponent with hq'
  have hq'0 : 0 < q' := hqq.pos
  have hq0 : 0 < q := by linarith
  set t : ℝ := ξ * p * q' with ht
  set a : ℝ := ξ * Q γ * p - ξ ^ 2 * p ^ 2 * q / 2 with ha
  set M : ℝ := Real.exp (R' * t ^ 2 / q') * (2 : ℝ) ^ a * C ^ (1 / q) with hM
  have hM0 : 0 ≤ M := by positivity
  obtain ⟨r₁, hr₁, habs⟩ := exists_pow_absorb hM0 (sub_pos.2 hδ)
  refine ⟨min (1 / 2) r₁, lt_min (by norm_num) hr₁, ?_⟩
  intro Ω _ P _ h hh r hr hrlt z hz
  have hr12 : r < 1 / 2 := lt_of_lt_of_le hrlt (min_le_left _ _)
  have hrr₁ : r < r₁ := lt_of_lt_of_le hrlt (min_le_right _ _)
  have hρ0 : 0 < 2 * r := by positivity
  have hρ1 : 2 * r ≤ 1 := by linarith
  obtain ⟨hYm, hYint⟩ := hC P h hh (2 * r) hρ0 hρ1 z
  have e2 : 2 * r / 2 = r := by ring
  rw [e2] at hYm hYint
  have hAm : Measurable fun ω => circleAvg (h ω) 1 z :=
    (measurable_circleAvg_left 1 z).comp hh.1.measurable
  have hmeas : AEMeasurable (fun ω => internalDiam (D (h ω)) (Metric.ball z r)
      (Metric.ball z (2 * r))) P := by
    have hEm : Measurable fun ω => ENNReal.ofReal (Real.exp (ξ * circleAvg (h ω) 1 z)) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul hAm))
    refine (hEm.aemeasurable.mul hYm).congr (Filter.Eventually.of_forall fun ω => ?_)
    show ENNReal.ofReal (Real.exp (ξ * circleAvg (h ω) 1 z)) *
      (ENNReal.ofReal (Real.exp (-(ξ * circleAvg (h ω) 1 z))) *
        internalDiam (D (h ω)) (Metric.ball z r) (Metric.ball z (2 * r))) = _
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    simp
  refine ⟨hmeas, ?_⟩
  refine (lintegral_ediam_le_holder hh hp0 hqq z r hYm).trans ?_
  have hG := lintegral_exp_circleAvg_one_le hh z t
  have hzR : ‖z‖ ≤ R' := (hR z hz).trans (le_max_left _ _)
  have hG' : ∫⁻ ω, ENNReal.ofReal (Real.exp (t * circleAvg (h ω) 1 z)) ∂P ≤
      ENNReal.ofReal (Real.exp (R' * t ^ 2)) :=
    hG.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith [sq_nonneg t])))
  have hstep : (∫⁻ ω, ENNReal.ofReal (Real.exp (t * circleAvg (h ω) 1 z)) ∂P) ^ (1 / q') *
      (∫⁻ ω, (ENNReal.ofReal (Real.exp (-(ξ * circleAvg (h ω) 1 z))) *
          internalDiam (D (h ω)) (Metric.ball z r) (Metric.ball z (2 * r))) ^ (p * q) ∂P) ^ (1 / q)
      ≤ ENNReal.ofReal (Real.exp (R' * t ^ 2)) ^ (1 / q') *
        ENNReal.ofReal ((2 * r) ^ (ξ * Q γ * (p * q) - ξ ^ 2 * (p * q) ^ 2 / 2) * C) ^ (1 / q) := by
    gcongr
  refine hstep.trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hcalc : Real.exp (R' * t ^ 2) ^ (1 / q') *
      ((2 * r) ^ (ξ * Q γ * (p * q) - ξ ^ 2 * (p * q) ^ 2 / 2) * C) ^ (1 / q) = M * r ^ a := by
    rw [← Real.exp_mul, Real.mul_rpow (by positivity) hC0, ← Real.rpow_mul (by positivity),
      Real.mul_rpow (by norm_num) hr.le]
    have e3 : (ξ * Q γ * (p * q) - ξ ^ 2 * (p * q) ^ 2 / 2) * (1 / q) = a := by
      rw [ha]; field_simp
    rw [e3, hM]
    rw [show R' * t ^ 2 * (1 / q') = R' * t ^ 2 / q' by ring]
    ring
  rw [hcalc]
  refine (habs a r hr hrr₁).trans (le_of_eq ?_)
  congr 1
  rw [ha]; ring


/-- **Lemma 3.1** (tex:L955–989). For `p ∈ (0, 4 d_γ/γ²)`, a compact `K` and `η > 0` there is
`r₀ > 0`, depending only on `γ, D, p, K, η`, such that for every probability space carrying a
normalized whole-plane GFF `h`, every `r ∈ (0, r₀)` and `z ∈ K`,
`E[(sup_{u,v ∈ B_r(z)} D_h(u,v))^p] ≤ r^{ξQp - ξ²p²/2 - η}`. -/
theorem lem_3_1 {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {p : ℝ} (hp0 : 0 < p) (hp : p < 4 * dGamma γ / γ ^ 2)
    {K : Set ℂ} (hK : IsCompact K) {η : ℝ} (hη : 0 < η) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (h : Ω → DistC), IsNormalizedWPGFF h P →
      ∀ r : ℝ, 0 < r → r < r₀ → ∀ z ∈ K,
        ∫⁻ ω, Metric.ediam ((D (h ω)).pt '' Metric.ball z r) ^ p ∂P ≤
          ENNReal.ofReal (r ^ (xiGamma γ * Q γ * p - xiGamma γ ^ 2 * p ^ 2 / 2 - η)) := by
  obtain ⟨r₀, hr₀, H⟩ := lem_3_1_internal hγ0 hγ2 hD hp0 hp hK hη
  refine ⟨r₀, hr₀, fun {Ω} _ P _ h hh r hr hrr z hz => ?_⟩
  refine le_trans (lintegral_mono fun ω => ?_) (H P h hh r hr hrr z hz).2
  exact ENNReal.rpow_le_rpow (ediam_ball_le_internalDiam _ z r) hp0.le

end LQGMetricKPZ.Internal
