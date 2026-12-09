import LQGMetricKPZ.Internal.WorstCase.RealQ

/-!
# Real-analysis lemmas for the worst-case bounds of Theorem 1.8 (Euclidean side)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal.WC

open LQGMetric

/-- `φ(t) = 2t − (1 − tξQ)² / (2ξ²t)` -/
noncomputable def phi (ξ Q t : ℝ) : ℝ := 2 * t - (1 - t * (ξ * Q)) ^ 2 / (2 * ξ ^ 2 * t)

lemma phi_eq {ξ Q t : ℝ} (hξ : 0 < ξ) (ht : 0 < t) :
    phi ξ Q t = (2 - Q ^ 2 / 2) * t - 1 / (2 * ξ ^ 2 * t) + Q / ξ := by
  unfold phi; field_simp; ring

lemma phi_sub {ξ Q t t' : ℝ} (hξ : 0 < ξ) (ht : 0 < t) (ht' : 0 < t') :
    phi ξ Q t' - phi ξ Q t =
      (t' - t) * ((2 - Q ^ 2 / 2) + 1 / (2 * ξ ^ 2 * (t * t'))) := by
  rw [phi_eq hξ ht, phi_eq hξ ht']
  field_simp; ring

/-- `φ(t) − x t` is increasing on `(0, 1/(ξQ))` for `x ≤ 2` -/
lemma phi_mono {ξ Q x t t' : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (hx : x ≤ 2) (ht : 0 < t)
    (htt' : t ≤ t') (ht'Q : t' < 1 / (ξ * Q)) :
    phi ξ Q t - x * t ≤ phi ξ Q t' - x * t' := by
  have ht' : 0 < t' := lt_of_lt_of_le ht htt'
  have h := phi_sub (Q := Q) hξ ht ht'
  have hprod : t * t' < 1 / (ξ * Q) ^ 2 := by
    have h1 : t' * (ξ * Q) < 1 := by rwa [lt_div_iff₀ (by positivity)] at ht'Q
    have h2 : t * (ξ * Q) ≤ t' * (ξ * Q) := by gcongr
    rw [lt_div_iff₀ (by positivity)]
    have : 0 < ξ * Q := by positivity
    nlinarith [mul_pos ht this, mul_pos ht' this]
  have hbr : Q ^ 2 / 2 < 1 / (2 * ξ ^ 2 * (t * t')) := by
    rw [lt_div_iff₀ (by positivity)]
    have : t * t' * (2 * ξ ^ 2) * (Q ^ 2 / 2) = (t * t') * (ξ * Q) ^ 2 := by ring
    rw [show Q ^ 2 / 2 * (2 * ξ ^ 2 * (t * t')) = (t * t') * (ξ * Q) ^ 2 by ring]
    rw [lt_div_iff₀ (by positivity)] at hprod
    linarith
  nlinarith [mul_nonneg (sub_nonneg.2 htt') (by linarith : (0 : ℝ) ≤ (2 - Q ^ 2 / 2) + 1 / (2 * ξ ^ 2 * (t * t')) - x)]

/-- Lipschitz-type bound for `φ(t) − x t` from above near `σ > 0` -/
lemma phi_lip {ξ Q x σ ζ : ℝ} (hξ : 0 < ξ) (hx : 0 ≤ x) (hσ : 0 < σ) (hζ : 0 ≤ ζ) :
    phi ξ Q (σ + ζ) - x * (σ + ζ) ≤
      phi ξ Q σ - x * σ + ζ * (2 + 1 / (2 * ξ ^ 2 * σ ^ 2)) := by
  have h := phi_sub (Q := Q) hξ hσ (by linarith : 0 < σ + ζ)
  have hb : 1 / (2 * ξ ^ 2 * (σ * (σ + ζ))) ≤ 1 / (2 * ξ ^ 2 * σ ^ 2) := by
    apply one_div_le_one_div_of_le (by positivity)
    have : σ ^ 2 ≤ σ * (σ + ζ) := by nlinarith
    nlinarith [sq_nonneg ξ]
  have : (σ + ζ - σ) * ((2 - Q ^ 2 / 2) + 1 / (2 * ξ ^ 2 * (σ * (σ + ζ)))) ≤
      ζ * (2 + 1 / (2 * ξ ^ 2 * σ ^ 2)) := by
    have : σ + ζ - σ = ζ := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg Q]) hζ
  nlinarith [mul_nonneg hx hζ]


/-- the radicand `4 − 2Qξu + ξ²u²` -/
noncomputable def radic (ξ Q u : ℝ) : ℝ := 4 - 2 * Q * ξ * u + ξ ^ 2 * u ^ 2

/-- the Euclidean bound `u ↦ ξu(Q − ξu + √(4 − 2Qξu + ξ²u²))` -/
noncomputable def hb (ξ Q u : ℝ) : ℝ := ξ * u * (Q - ξ * u + Real.sqrt (radic ξ Q u))

/-- `τ(u) = 1/(ξ(Q − ξu + √radic))` -/
noncomputable def tau (ξ Q u : ℝ) : ℝ := 1 / (ξ * (Q - ξ * u + Real.sqrt (radic ξ Q u)))

section tau
variable {ξ Q u : ℝ}

lemma radic_pos (hξ : 0 < ξ) (hQ : 0 < Q) (hu0 : 0 ≤ u) (hu : u < 2 / (ξ * Q)) :
    (ξ * u) ^ 2 < radic ξ Q u := by
  have : ξ * Q * u < 2 := by rwa [lt_div_iff₀ (by positivity), mul_comm u] at hu
  unfold radic; nlinarith

lemma sqrt_radic_gt (hξ : 0 < ξ) (hQ : 0 < Q) (hu0 : 0 ≤ u) (hu : u < 2 / (ξ * Q)) :
    ξ * u < Real.sqrt (radic ξ Q u) := by
  rw [Real.lt_sqrt (by positivity)]; exact radic_pos hξ hQ hu0 hu

lemma W_gt (hξ : 0 < ξ) (hQ : 0 < Q) (hu0 : 0 ≤ u) (hu : u < 2 / (ξ * Q)) :
    Q < Q - ξ * u + Real.sqrt (radic ξ Q u) := by
  linarith [sqrt_radic_gt hξ hQ hu0 hu]

lemma tau_pos (hξ : 0 < ξ) (hQ : 0 < Q) (hu0 : 0 ≤ u) (hu : u < 2 / (ξ * Q)) : 0 < tau ξ Q u := by
  unfold tau
  have := W_gt hξ hQ hu0 hu
  exact one_div_pos.2 (mul_pos hξ (lt_trans hQ this))

lemma tau_lt (hξ : 0 < ξ) (hQ : 0 < Q) (hu0 : 0 ≤ u) (hu : u < 2 / (ξ * Q)) :
    tau ξ Q u < 1 / (ξ * Q) := by
  unfold tau
  have := W_gt hξ hQ hu0 hu
  apply one_div_lt_one_div_of_lt (by positivity)
  nlinarith

lemma phi_tau (hξ : 0 < ξ) (hQ : 0 < Q) (hu0 : 0 ≤ u) (hu : u < 2 / (ξ * Q)) :
    phi ξ Q (tau ξ Q u) = u := by
  have hτ := tau_pos hξ hQ hu0 hu
  rw [phi_eq hξ hτ]
  set R := Real.sqrt (radic ξ Q u) with hR
  have hR2 : R ^ 2 = 4 - 2 * Q * ξ * u + ξ ^ 2 * u ^ 2 :=
    Real.sq_sqrt (by have := radic_pos hξ hQ hu0 hu; unfold radic at this ⊢; nlinarith [sq_nonneg (ξ * u)])
  have hW : 0 < Q - ξ * u + R := lt_trans hQ (W_gt hξ hQ hu0 hu)
  unfold tau
  rw [← hR]
  field_simp
  nlinarith [hR2]

lemma hb_eq (hξ : 0 < ξ) (hQ : 0 < Q) (hu0 : 0 ≤ u) (hu : u < 2 / (ξ * Q)) :
    hb ξ Q u = 2 - (Real.sqrt (radic ξ Q u) - ξ * u) ^ 2 / 2 := by
  have hR2 : Real.sqrt (radic ξ Q u) ^ 2 = 4 - 2 * Q * ξ * u + ξ ^ 2 * u ^ 2 :=
    Real.sq_sqrt (by have := radic_pos hξ hQ hu0 hu; unfold radic at this ⊢; nlinarith [sq_nonneg (ξ * u)])
  unfold hb
  nlinarith [hR2]

lemma hb_lt_two (hξ : 0 < ξ) (hQ : 0 < Q) (hu0 : 0 ≤ u) (hu : u < 2 / (ξ * Q)) : hb ξ Q u < 2 := by
  rw [hb_eq hξ hQ hu0 hu]
  have := sqrt_radic_gt hξ hQ hu0 hu
  nlinarith [sq_pos_of_pos (sub_pos.2 this)]

lemma hb_eq_div (hξ : 0 < ξ) (hQ : 0 < Q) (hu0 : 0 ≤ u) (hu : u < 2 / (ξ * Q)) :
    hb ξ Q u = u / tau ξ Q u := by
  have hτ := tau_pos hξ hQ hu0 hu
  unfold hb tau
  have := W_gt hξ hQ hu0 hu
  field_simp

lemma tau_mono {u u' : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (hu0 : 0 ≤ u) (huu : u ≤ u')
    (hu' : u' < 2 / (ξ * Q)) : tau ξ Q u ≤ tau ξ Q u' := by
  have hu : u < 2 / (ξ * Q) := lt_of_le_of_lt huu hu'
  have hu0' : 0 ≤ u' := hu0.trans huu
  rcases eq_or_lt_of_le huu with h | h
  · rw [h]
  have hτ := tau_pos hξ hQ hu0 hu
  have hτ' := tau_pos hξ hQ hu0' hu'
  by_contra hcon
  rw [not_le] at hcon
  have := phi_mono (x := 0) hξ hQ (by norm_num) hτ' hcon.le (tau_lt hξ hQ hu0 hu)
  rw [phi_tau hξ hQ hu0 hu, phi_tau hξ hQ hu0' hu'] at this
  simp at this
  linarith

lemma hb_mono {u u' : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (hu0 : 0 ≤ u) (huu : u ≤ u')
    (hu' : u' < 2 / (ξ * Q)) : hb ξ Q u ≤ hb ξ Q u' := by
  have hu : u < 2 / (ξ * Q) := lt_of_le_of_lt huu hu'
  have hu0' : 0 ≤ u' := hu0.trans huu
  have hττ := tau_mono hξ hQ hu0 huu hu'
  have hτ := tau_pos hξ hQ hu0 hu
  have hτ' := tau_pos hξ hQ hu0' hu'
  rw [hb_eq hξ hQ hu0 hu, hb_eq hξ hQ hu0' hu']
  have hW : ξ * (Q - ξ * u' + Real.sqrt (radic ξ Q u')) ≤ ξ * (Q - ξ * u + Real.sqrt (radic ξ Q u)) := by
    unfold tau at hττ
    have h1 := (one_div_le_one_div (mul_pos hξ (lt_trans hQ (W_gt hξ hQ hu0 hu)))
      (mul_pos hξ (lt_trans hQ (W_gt hξ hQ hu0' hu')))).1 hττ
    exact h1
  have h2 : Real.sqrt (radic ξ Q u') - ξ * u' ≤ Real.sqrt (radic ξ Q u) - ξ * u := by
    have := le_of_mul_le_mul_left hW hξ
    linarith
  have h3 := sqrt_radic_gt hξ hQ hu0' hu'
  nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ Real.sqrt (radic ξ Q u') - ξ * u') h2]

end tau

end LQGMetricKPZ.Internal.WC
