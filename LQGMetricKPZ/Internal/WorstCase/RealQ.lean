import LQGMetric.Statement.LQGMetric

/-!
# Real-analysis lemmas for the worst-case bounds of Theorem 1.8 (quantum side)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal.WC

open LQGMetric

/-- `Q > 2` for `γ ∈ (0,2)`. -/
lemma Q_gt_two {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) : 2 < Q γ := by
  unfold Q
  have : 2 / γ + γ / 2 - 2 = (2 - γ) ^ 2 / (2 * γ) := by field_simp; ring
  have h2 : 0 < (2 - γ) ^ 2 / (2 * γ) := by
    apply div_pos _ (by positivity); nlinarith
  linarith

/-- the factorisation `a² − 2Qa + 4 = (a − γ)(a − 4/γ)` -/
lemma sq_sub_two_Q_add {γ : ℝ} (hγ : 0 < γ) (a : ℝ) :
    a ^ 2 - 2 * Q γ * a + 4 = (a - γ) * (a - 4 / γ) := by
  unfold Q; field_simp; ring

/-- the threshold `2 − γ²/2` -/
noncomputable def thr (γ : ℝ) : ℝ := 2 - γ ^ 2 / 2

/-- the quantum bound `x ↦ x / (ξ (Q − √(4 − 2x)))` -/
noncomputable def qb (γ x : ℝ) : ℝ := x / (xiGamma γ * (Q γ - Real.sqrt (4 - 2 * x)))

lemma sqrt_gt {γ x : ℝ} (hγ0 : 0 < γ) (hx : x < thr γ) : γ < Real.sqrt (4 - 2 * x) := by
  rw [Real.lt_sqrt hγ0.le]; unfold thr at hx; nlinarith

lemma sqrt_le_two {x : ℝ} (hx : 0 ≤ x) : Real.sqrt (4 - 2 * x) ≤ 2 := by
  rw [Real.sqrt_le_left (by norm_num)]; nlinarith

lemma sqrt_sq_eq {x : ℝ} (hx : x ≤ 2) : Real.sqrt (4 - 2 * x) ^ 2 = 4 - 2 * x :=
  Real.sq_sqrt (by linarith)

lemma Q_sub_sqrt_pos {γ x : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) (hx0 : 0 ≤ x) :
    0 < Q γ - Real.sqrt (4 - 2 * x) := by
  have := sqrt_le_two hx0
  have := Q_gt_two hγ0 hγ2
  linarith

/-- `x < a (Q − a)` for `a = √(4 − 2x)` below the threshold -/
lemma lt_sqrt_mul {γ x : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) (hx0 : 0 ≤ x) (hx : x < thr γ) :
    x < Real.sqrt (4 - 2 * x) * (Q γ - Real.sqrt (4 - 2 * x)) := by
  set a := Real.sqrt (4 - 2 * x) with ha
  have h1 : γ < a := sqrt_gt hγ0 hx
  have h2 : a ≤ 2 := sqrt_le_two hx0
  have h3 := sq_sub_two_Q_add hγ0 a
  have h4 : a - 4 / γ < 0 := by
    have : 2 < 4 / γ := by rw [lt_div_iff₀ hγ0]; linarith
    linarith
  have h5 : (a - γ) * (a - 4 / γ) < 0 := mul_neg_of_pos_of_neg (by linarith) h4
  have h6 : a ^ 2 = 4 - 2 * x := sqrt_sq_eq (by unfold thr at hx; nlinarith)
  nlinarith

/-- the quantum bound is below `a/ξ` -/
lemma qb_lt {γ x : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) (hξ : 0 < xiGamma γ) (hx0 : 0 ≤ x)
    (hx : x < thr γ) : qb γ x < Real.sqrt (4 - 2 * x) / xiGamma γ := by
  unfold qb
  have hp := Q_sub_sqrt_pos hγ0 hγ2 hx0
  rw [div_lt_div_iff₀ (by positivity) hξ]
  have := lt_sqrt_mul hγ0 hγ2 hx0 hx
  nlinarith

lemma qb_nonneg {γ x : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) (hξ : 0 < xiGamma γ) (hx0 : 0 ≤ x) :
    0 ≤ qb γ x := by
  unfold qb
  have hp := Q_sub_sqrt_pos hγ0 hγ2 hx0
  positivity


/-- the quantum bound is monotone on `[0, thr)` -/
lemma qb_mono {γ x y : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) (hξ : 0 < xiGamma γ) (hx0 : 0 ≤ x)
    (hxy : x ≤ y) (hy : y < thr γ) : qb γ x ≤ qb γ y := by
  unfold qb
  set a := Real.sqrt (4 - 2 * x) with ha
  set b := Real.sqrt (4 - 2 * y) with hb
  have hy0 : 0 ≤ y := hx0.trans hxy
  have ha1 : γ < a := sqrt_gt hγ0 (lt_of_le_of_lt hxy hy)
  have hb1 : γ < b := sqrt_gt hγ0 hy
  have hba : b ≤ a := Real.sqrt_le_sqrt (by linarith)
  have ha2 : a ≤ 2 := sqrt_le_two hx0
  have hpa := Q_sub_sqrt_pos hγ0 hγ2 hx0
  have hpb := Q_sub_sqrt_pos hγ0 hγ2 hy0
  have hxa : x = (4 - a ^ 2) / 2 := by
    have := sqrt_sq_eq (x := x) (by unfold thr at hy; nlinarith [sq_nonneg γ])
    linarith
  have hyb : y = (4 - b ^ 2) / 2 := by
    have := sqrt_sq_eq (x := y) (by unfold thr at hy; nlinarith [sq_nonneg γ])
    linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rw [hxa, hyb]
  -- (4-a²)(Q-b) ≤ (4-b²)(Q-a)  times ξ/2 ... reduce to a polynomial inequality
  have key : (4 - a ^ 2) * (Q γ - b) ≤ (4 - b ^ 2) * (Q γ - a) := by
    have e : (4 - b ^ 2) * (Q γ - a) - (4 - a ^ 2) * (Q γ - b) =
        (a - b) * (-(4 - Q γ * (a + b) + a * b)) := by ring
    have hQ : 4 - Q γ * (a + b) + a * b ≤ 0 := by
      -- linear in b; check at b = γ and b = a
      have h1 : 4 - Q γ * (a + a) + a * a < 0 := by
        have := sq_sub_two_Q_add hγ0 a
        have h4 : a - 4 / γ < 0 := by
          have : 2 < 4 / γ := by rw [lt_div_iff₀ hγ0]; linarith
          linarith
        nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 ha1) h4]
      have h2 : 4 - Q γ * (a + γ) + a * γ < 0 := by
        unfold Q
        have : 4 - (2 / γ + γ / 2) * (a + γ) + a * γ = (4 - γ ^ 2) / (2 * γ) * (γ - a) := by
          field_simp; ring
        rw [this]
        exact mul_neg_of_pos_of_neg (by apply div_pos _ (by positivity); nlinarith) (by linarith)
      -- b between γ and a
      have hlin : 4 - Q γ * (a + b) + a * b =
          (b - γ) / (a - γ) * (4 - Q γ * (a + a) + a * a) +
          (a - b) / (a - γ) * (4 - Q γ * (a + γ) + a * γ) := by
        have : a - γ ≠ 0 := by linarith
        field_simp; ring
      rw [hlin]
      have c1 : 0 ≤ (b - γ) / (a - γ) := div_nonneg (by linarith) (by linarith)
      have c2 : 0 ≤ (a - b) / (a - γ) := div_nonneg (by linarith) (by linarith)
      nlinarith [mul_nonneg c1 (neg_nonneg.2 h1.le), mul_nonneg c2 (neg_nonneg.2 h2.le)]
    rw [← sub_nonneg, e]
    exact mul_nonneg (by linarith) (by linarith)
  have := mul_le_mul_of_nonneg_left key hξ.le
  nlinarith

lemma qb_continuousAt {γ x : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) (hξ : 0 < xiGamma γ)
    (hx0 : 0 ≤ x) :
    ContinuousAt (qb γ) x := by
  unfold qb
  have hp := Q_sub_sqrt_pos hγ0 hγ2 hx0
  refine ContinuousAt.div continuousAt_id ?_ ?_
  · fun_prop
  · exact (mul_pos hξ hp).ne'


/-- `a(s) = (ξQ − s)² / (2ξ²)` -/
noncomputable def aq (ξ Q s : ℝ) : ℝ := (ξ * Q - s) ^ 2 / (2 * ξ ^ 2)

lemma aq_sub {ξ Q s s' : ℝ} (hξ : 0 < ξ) :
    aq ξ Q s - aq ξ Q s' = (s' - s) * (2 * ξ * Q - s - s') / (2 * ξ ^ 2) := by
  unfold aq; field_simp; ring

/-- `f(s) = 2 − a(s) − ℓ s` is increasing below its maximiser `ξ(Q − ℓξ)` -/
lemma fq_mono {ξ Q ℓ s s' : ℝ} (hξ : 0 < ξ) (hss' : s ≤ s') (hs' : s' ≤ ξ * (Q - ℓ * ξ)) :
    2 - aq ξ Q s - ℓ * s ≤ 2 - aq ξ Q s' - ℓ * s' := by
  have h := aq_sub (ξ := ξ) (Q := Q) (s := s) (s' := s') hξ
  have h2 : ℓ * (s' - s) ≤ aq ξ Q s - aq ξ Q s' := by
    rw [h, le_div_iff₀ (by positivity)]
    have : 2 * ξ ^ 2 * ℓ ≤ 2 * ξ * Q - s - s' := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (sub_nonneg.2 hss')]
  linarith

lemma fq_lip {ξ Q ℓ σ ζ : ℝ} (hξ : 0 < ξ) (hσ : 0 ≤ σ) (hζ : 0 ≤ ζ) (hℓ : 0 ≤ ℓ) :
    2 - aq ξ Q (σ + ζ) - ℓ * (σ + ζ) ≤ 2 - aq ξ Q σ - ℓ * σ + ζ * (Q / ξ) := by
  have h := aq_sub (ξ := ξ) (Q := Q) (s := σ) (s' := σ + ζ) hξ
  have h2 : aq ξ Q σ - aq ξ Q (σ + ζ) ≤ ζ * (Q / ξ) := by
    rw [h, div_le_iff₀ (by positivity)]
    have : ζ * (Q / ξ) * (2 * ξ ^ 2) = 2 * ζ * ξ * Q := by field_simp
    rw [this]
    nlinarith [mul_nonneg hζ hσ, mul_nonneg hζ hζ]
  nlinarith [mul_nonneg hℓ hζ]

lemma f_sigma {γ ξ x ℓ : ℝ} (hξ : 0 < ξ) (hx : x ≤ 2) :
    2 - aq ξ (Q γ) (ξ * (Q γ - Real.sqrt (4 - 2 * x))) - ℓ * (ξ * (Q γ - Real.sqrt (4 - 2 * x))) =
      x - ℓ * (ξ * (Q γ - Real.sqrt (4 - 2 * x))) := by
  unfold aq
  have h := sqrt_sq_eq hx
  have : (ξ * Q γ - ξ * (Q γ - Real.sqrt (4 - 2 * x))) ^ 2 / (2 * ξ ^ 2) = 2 - x := by
    rw [div_eq_iff (by positivity)]
    have : (ξ * Q γ - ξ * (Q γ - Real.sqrt (4 - 2 * x))) ^ 2 = ξ ^ 2 * Real.sqrt (4 - 2 * x) ^ 2 := by
      ring
    rw [this, h]; ring
  rw [this]; ring

end LQGMetricKPZ.Internal.WC
