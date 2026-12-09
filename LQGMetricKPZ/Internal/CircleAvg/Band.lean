import LQGMetricKPZ.Internal.CircleAvg.Moment

/-!
# Packet G1, step 2: the rescaled band field and its Kolmogorov condition

For `k : ℕ` the band field is `s = (t, x, y) ↦ H(2^(-k) max(t,1/4), 2^(-k)(x+iy)) - H(1,0)`
on `ℝ × ℝ × ℝ` (sup metric).  Its increments satisfy `E|ΔX|^(2m) ≤ M_m |Δs|^m` with `M_m`
independent of `k` (scale invariance of the variance bound `2(|r-s|+‖z-w‖)/min r s`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace LQGMetricKPZ.Internal

open LQGMetric LQGMetric.DFGPS

/-- The parameter space `(t, x, y)` of the rescaled band field, with the sup metric. -/
abbrev P3 : Type := ℝ × ℝ × ℝ

/-- Radius of the rescaled band field: `2^(-k) max(t, 1/4)`. -/
def bandR (k : ℕ) (s : P3) : ℝ := (1 / 2 : ℝ) ^ k * max s.1 (1 / 4)

/-- Centre of the rescaled band field: `2^(-k) (x + i y)`. -/
def bandZ (k : ℕ) (s : P3) : ℂ := ⟨(1 / 2 : ℝ) ^ k * s.2.1, (1 / 2 : ℝ) ^ k * s.2.2⟩

lemma bandR_pos (k : ℕ) (s : P3) : 0 < bandR k s := by
  unfold bandR
  have : (0 : ℝ) < max s.1 (1 / 4) := lt_max_of_lt_right (by norm_num)
  positivity

lemma bandR_ge (k : ℕ) (s : P3) : (1 / 2 : ℝ) ^ k / 4 ≤ bandR k s := by
  unfold bandR
  rw [div_eq_mul_inv, mul_comm ((1 / 2 : ℝ) ^ k)]
  have : (1 / 4 : ℝ) ≤ max s.1 (1 / 4) := le_max_right _ _
  have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
  nlinarith

lemma abs_fst_le_dist (s t : P3) : |s.1 - t.1| ≤ dist s t := by
  have := Prod.dist_eq (x := s) (y := t)
  rw [Real.dist_eq] at *
  have h1 : dist s.1 t.1 ≤ dist s t := by rw [Prod.dist_eq]; exact le_max_left _ _
  simpa [Real.dist_eq] using h1

lemma abs_snd_le_dist (s t : P3) : |s.2.1 - t.2.1| ≤ dist s t := by
  have h1 : dist s.2 t.2 ≤ dist s t := by rw [Prod.dist_eq]; exact le_max_right _ _
  have h2 : dist s.2.1 t.2.1 ≤ dist s.2 t.2 := by rw [Prod.dist_eq]; exact le_max_left _ _
  simpa [Real.dist_eq] using h2.trans h1

lemma abs_thd_le_dist (s t : P3) : |s.2.2 - t.2.2| ≤ dist s t := by
  have h1 : dist s.2 t.2 ≤ dist s t := by rw [Prod.dist_eq]; exact le_max_right _ _
  have h2 : dist s.2.2 t.2.2 ≤ dist s.2 t.2 := by rw [Prod.dist_eq]; exact le_max_right _ _
  simpa [Real.dist_eq] using h2.trans h1

lemma abs_bandR_sub (k : ℕ) (s t : P3) :
    |bandR k s - bandR k t| ≤ (1 / 2 : ℝ) ^ k * dist s t := by
  unfold bandR
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  gcongr
  exact (abs_max_sub_max_le_abs _ _ _).trans (abs_fst_le_dist s t)

lemma norm_bandZ_sub (k : ℕ) (s t : P3) :
    ‖bandZ k s - bandZ k t‖ ≤ (1 / 2 : ℝ) ^ k * (2 * dist s t) := by
  refine (Complex.norm_le_abs_re_add_abs_im (bandZ k s - bandZ k t)).trans ?_
  simp only [bandZ, Complex.sub_re, Complex.sub_im]
  rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (1/2)^k)]
  have := abs_snd_le_dist s t
  have := abs_thd_le_dist s t
  have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
  nlinarith

lemma variance_band_le (k : ℕ) (s t : P3) :
    2 * ((|bandR k s - bandR k t| + ‖bandZ k s - bandZ k t‖) / min (bandR k s) (bandR k t))
      ≤ 24 * dist s t := by
  have hmin : (1 / 2 : ℝ) ^ k / 4 ≤ min (bandR k s) (bandR k t) :=
    le_min (bandR_ge k s) (bandR_ge k t)
  have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
  have hnum : |bandR k s - bandR k t| + ‖bandZ k s - bandZ k t‖ ≤ (1 / 2 : ℝ) ^ k * (3 * dist s t) := by
    have := abs_bandR_sub k s t
    have := norm_bandZ_sub k s t
    nlinarith
  have hpos : 0 < min (bandR k s) (bandR k t) := lt_min (bandR_pos k s) (bandR_pos k t)
  have : (|bandR k s - bandR k t| + ‖bandZ k s - bandZ k t‖) / min (bandR k s) (bandR k t)
      ≤ (1 / 2 : ℝ) ^ k * (3 * dist s t) / ((1 / 2 : ℝ) ^ k / 4) :=
    div_le_div₀ (by positivity) hnum (by positivity) hmin
  have e : (1 / 2 : ℝ) ^ k * (3 * dist s t) / ((1 / 2 : ℝ) ^ k / 4) = 12 * dist s t := by
    field_simp
    ring
  linarith

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {h : Ω → DistC}
  {H : ℝ → ℂ → Ω → ℝ}

/-- The rescaled band field `s ↦ H(2^(-k) max(t,1/4), 2^(-k)(x+iy)) - H(1,0)` built from a version `H`. -/
def bandProc (H : ℝ → ℂ → Ω → ℝ) (k : ℕ) (s : P3) (ω : Ω) : ℝ :=
  H (bandR k s) (bandZ k s) ω - H 1 0 ω

/-- Its measurable (everywhere defined) twin, built from the field itself. -/
def bandProcY (h : Ω → DistC) (k : ℕ) (s : P3) (ω : Ω) : ℝ :=
  CircleAvg.cInc h (bandR k s) (bandZ k s) 1 0 ω

lemma bandProc_ae_eq (hH : IsCircleAvgVersion h P H) (k : ℕ) (s : P3) :
    bandProc H k s =ᵐ[P] bandProcY h k s :=
  hH.sub_ae_eq (bandR_pos k s) one_pos _ _

lemma bandProcY_sub (k : ℕ) (s t : P3) (ω : Ω) :
    bandProcY h k s ω - bandProcY h k t ω =
      CircleAvg.cInc h (bandR k s) (bandZ k s) (bandR k t) (bandZ k t) ω := by
  simp only [bandProcY, CircleAvg.cInc]
  ring

lemma measurable_bandProcY (hh : IsWholePlaneGFF h P) (k : ℕ) (s : P3) :
    Measurable (bandProcY h k s) :=
  CircleAvg.measurable_cInc hh _ _ _ _

/-- The Kolmogorov constant of the band field. -/
def bandM (m : ℕ) : ℝ≥0 := (gaussMom m * 24 ^ m).toNNReal

/-- **Kolmogorov condition for the rescaled band field**, uniformly in the band `k`. -/
theorem isKolmogorovProcess_bandProcY (hh : IsWholePlaneGFF h P) (k m : ℕ) (hm : 0 < m) :
    IsKolmogorovProcess (bandProcY h k) P ((2 * m : ℕ) : ℝ) (m : ℝ) (bandM m) where
  measurablePair s t := measurable_pair_of_measurable (measurable_bandProcY hh k) s t
  kolmogorovCondition s t := by
    have hmoment := lintegral_cInc_moment hh (bandR_pos k s) (bandR_pos k t)
      (bandZ k s) (bandZ k t) m
    have e1 : ∀ ω, edist (bandProcY h k s ω) (bandProcY h k t ω) ^ ((2 * m : ℕ) : ℝ) =
        ENNReal.ofReal (|CircleAvg.cInc h (bandR k s) (bandZ k s) (bandR k t) (bandZ k t) ω|
          ^ (2 * m)) := fun ω => by
      rw [edist_dist, Real.dist_eq, bandProcY_sub, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _)
        (Nat.cast_nonneg _), Real.rpow_natCast]
    simp_rw [e1]
    refine hmoment.trans ?_
    have e2 : edist s t ^ (m : ℝ) = ENNReal.ofReal (dist s t ^ m) := by
      rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (Nat.cast_nonneg _),
        Real.rpow_natCast]
    rw [e2, bandM, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by
      have := gaussMom_nonneg m; positivity), ← ENNReal.ofReal_mul (by
      have := gaussMom_nonneg m; positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hv := variance_band_le k s t
    have h0 : 0 ≤ 2 * ((|bandR k s - bandR k t| + ‖bandZ k s - bandZ k t‖) /
        min (bandR k s) (bandR k t)) := by
      have : 0 < min (bandR k s) (bandR k t) := lt_min (bandR_pos k s) (bandR_pos k t)
      positivity
    calc gaussMom m * (2 * ((|bandR k s - bandR k t| + ‖bandZ k s - bandZ k t‖) /
          min (bandR k s) (bandR k t))) ^ m
        ≤ gaussMom m * (24 * dist s t) ^ m :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hv m) (gaussMom_nonneg m)
      _ = gaussMom m * 24 ^ m * dist s t ^ m := by rw [mul_pow]; ring
  p_pos := by exact_mod_cast Nat.mul_pos two_pos hm
  q_pos := by exact_mod_cast hm

end LQGMetricKPZ.Internal
