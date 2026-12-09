import LQGMetricKPZ.Internal.Sec2.Prop25Geom

/-!
# Proposition 2.5, the key estimate: quantum balls are Euclidean-small

For `zc` in the block `X^{α,ζ}` (`thickBlock`) and a point `w` with `D(zc, w) < r̃` (small), the
Euclidean distance satisfies `‖w - zc‖ ≤ 3 r̃^{1/e}` with `e = ξ(Q - m_{α,ζ}) + τ`.  This is the
inequality `r_i^{e} ≲ r̃_i` of tex:L915-L925, obtained from the lattice bound at the scale
`1/n ≈ ‖w - zc‖/2`, Lemma 2.2 at the lattice point, and the annulus crossing.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal

open LQGMetric LQGMetric.Blueprint Set Metric Filter Topology
open scoped ENNReal

theorem lat_annulus_lower {d : ContMetric} (hd : d.IsLength) {ξ Q τ : ℝ} {Hω : ℝ → ℂ → ℝ} {n : ℕ}
    {z' : ℂ} (hb : LatBound ξ Q τ d Hω n z') (hn : 0 < n) {u w : ℂ}
    (hu : ‖u - z'‖ ≤ 3 / 4 * (1 / (n : ℝ))) (hw : 3 / 2 * (1 / (n : ℝ)) ≤ ‖w - z'‖) :
    (((n : ℝ) ^ τ)⁻¹) * ((1 / (n : ℝ)) ^ (ξ * Q) * Real.exp (ξ * Hω (1 / (n : ℝ)) z')) ≤
      d.1 (u, w) := by
  have hs : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  have h1 := setDistIn_le_edist hd (A := closedBall z' (3 / 4 * (1 / (n : ℝ)))) (z := z')
    (b := 3 / 2 * (1 / (n : ℝ))) (c := 2 * (1 / (n : ℝ))) (by linarith) (u := u) (w := w)
    (by simpa [mem_closedBall, dist_eq_norm] using hu) (by linarith) hw
  have h2 := hb.trans h1
  rw [ContMetric.edist_pt] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (d.nonneg _ _)).1 h2

theorem lat_chain {ξ Q τ m Hv : ℝ} (hξ : 0 < ξ) {n : ℕ} (hn : 1 < n)
    (hH : m * Real.log (1 / (n : ℝ))⁻¹ ≤ Hv) :
    (1 / (n : ℝ)) ^ (ξ * (Q - m) + τ) ≤
      (((n : ℝ) ^ τ)⁻¹) * ((1 / (n : ℝ)) ^ (ξ * Q) * Real.exp (ξ * Hv)) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hs : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  set s : ℝ := 1 / (n : ℝ) with hsdef
  have e1 : ((n : ℝ) ^ τ)⁻¹ = s ^ τ := by
    rw [hsdef, one_div, Real.inv_rpow hn0.le]
  have e2 : Real.exp (ξ * (m * Real.log s⁻¹)) = s ^ (-(ξ * m)) := by
    rw [Real.rpow_def_of_pos hs, Real.log_inv]; congr 1; ring
  have e3 : Real.exp (ξ * (m * Real.log s⁻¹)) ≤ Real.exp (ξ * Hv) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hH hξ.le)
  rw [e1]
  calc s ^ (ξ * (Q - m) + τ) = s ^ τ * (s ^ (ξ * Q) * s ^ (-(ξ * m))) := by
        rw [← Real.rpow_add hs, ← Real.rpow_add hs]; congr 1; ring
    _ ≤ _ := by
        rw [← e2]
        gcongr


/-- **Key estimate.** -/
theorem key_ball {ξ Q τ ζ α : ℝ} (hξ : 0 < ξ) (hτ : 0 < τ) (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (he : 0 < ξ * (Q - mLo α ζ) + τ) {d : ContMetric} (hd : d.IsLength)
    {Hω : ℝ → ℂ → ℝ} (hL : Lem23Event Hω ζ)
    (hLat : ∀ R : ℕ, ∃ N : ℕ, ∀ n' : ℕ, N ≤ n' → ∀ a b : ℤ, ‖latticePt n' a b‖ ≤ R →
      LatBound ξ Q τ d Hω n' (latticePt n' a b))
    (Y : Set ℂ) (n : ℕ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ zc ∈ thickBlock Hω α ζ n Y, ∀ w : ℂ, ∀ r : ℝ, 0 < r → r < r₀ →
      d.1 (zc, w) < r → ‖w - zc‖ ≤ 3 * r ^ (1 / (ξ * (Q - mLo α ζ) + τ)) := by
  set e : ℝ := ξ * (Q - mLo α ζ) + τ with hedef
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := lem22 (H := Hω) (α := α) hζ0 hζ1 hL Y n
  obtain ⟨N, hN⟩ := hLat (n + 2)
  set ρ₀ : ℝ := min 1 (min δ (2 / ((N : ℝ) + 1))) with hρ₀
  have hρ₀0 : 0 < ρ₀ := lt_min one_pos (lt_min hδ0 (by positivity))
  obtain ⟨m, hm0, hm⟩ := exists_lower_of_norm_ge hd (R := n) (Nat.cast_nonneg n) hρ₀0
  refine ⟨m, hm0, fun zc hzc w r hr hrm hdw => ?_⟩
  have hzcn : ‖zc‖ ≤ n := hzc.2.1
  set ρ : ℝ := ‖w - zc‖ with hρ
  have hρlt : ρ < ρ₀ := by
    by_contra hcon
    push Not at hcon
    have := hm zc w hzcn hcon
    linarith
  rcases (norm_nonneg (w - zc)).eq_or_lt with h0 | hpos
  · have h0' : ρ = 0 := h0.symm
    rw [h0']; positivity
  have hρ1 : ρ < 1 := lt_of_lt_of_le hρlt (min_le_left _ _)
  have hρδ : ρ < δ := lt_of_lt_of_le hρlt ((min_le_right _ _).trans (min_le_left _ _))
  have hρN : ρ < 2 / ((N : ℝ) + 1) :=
    lt_of_lt_of_le hρlt ((min_le_right _ _).trans (min_le_right _ _))
  -- the scale
  set n' : ℕ := ⌈2 / ρ⌉₊ with hn'
  have hn'ge : 2 / ρ ≤ n' := Nat.le_ceil _
  have hn'le : (n' : ℝ) < 2 / ρ + 1 := Nat.ceil_lt_add_one (by positivity)
  have h2ρ : 2 ≤ 2 / ρ := by rw [le_div_iff₀ hpos]; linarith
  have hn'2 : (2 : ℝ) ≤ n' := h2ρ.trans hn'ge
  have hn'pos : 0 < n' := by
    have : (0 : ℝ) < n' := by linarith
    exact_mod_cast this
  have hn'0 : (0 : ℝ) < n' := by linarith
  have hNn' : N ≤ n' := by
    have : (N : ℝ) + 1 < 2 / ρ := by
      rw [lt_div_iff₀ hpos]; rw [lt_div_iff₀ (by positivity)] at hρN; linarith
    have : (N : ℝ) ≤ n' := by linarith
    exact_mod_cast this
  set s : ℝ := 1 / (n' : ℝ) with hs
  have hs0 : 0 < s := by positivity
  have hsρ : s ≤ ρ / 2 := by
    rw [hs, div_le_div_iff₀ hn'0 (by norm_num)]
    have : 2 ≤ ρ * n' := by rwa [div_le_iff₀ hpos, mul_comm] at hn'ge
    linarith
  have hsρ' : ρ / 3 ≤ s := by
    rw [hs, div_le_div_iff₀ (by norm_num) hn'0]
    have h3 : (n' : ℝ) * ρ < 2 + ρ := by
      have := mul_lt_mul_of_pos_right hn'le hpos
      rwa [add_mul, div_mul_cancel₀ _ hpos.ne', one_mul] at this
    linarith
  have hsδ : s < δ := by linarith
  -- lattice point
  set a : ℤ := round (8 * (n' : ℝ) * zc.re) with ha
  set b : ℤ := round (8 * (n' : ℝ) * zc.im) with hb
  set z' : ℂ := latticePt n' a b with hz'
  have hzz' : ‖zc - z'‖ ≤ s / 8 := by
    have hre : |zc.re - z'.re| ≤ s / 16 := by
      have h8 : (0 : ℝ) < 8 * n' := by positivity
      have := abs_sub_round (8 * (n' : ℝ) * zc.re)
      have e : zc.re - z'.re = (8 * (n' : ℝ) * zc.re - a) / (8 * n') := by
        simp only [hz', latticePt]; field_simp
      rw [e, abs_div, abs_of_pos h8, div_le_iff₀ h8]
      calc |8 * (n' : ℝ) * zc.re - a| ≤ 1 / 2 := this
        _ ≤ s / 16 * (8 * n') := by rw [hs]; field_simp; norm_num
    have him : |zc.im - z'.im| ≤ s / 16 := by
      have h8 : (0 : ℝ) < 8 * n' := by positivity
      have := abs_sub_round (8 * (n' : ℝ) * zc.im)
      have e : zc.im - z'.im = (8 * (n' : ℝ) * zc.im - b) / (8 * n') := by
        simp only [hz', latticePt]; field_simp
      rw [e, abs_div, abs_of_pos h8, div_le_iff₀ h8]
      calc |8 * (n' : ℝ) * zc.im - b| ≤ 1 / 2 := this
        _ ≤ s / 16 * (8 * n') := by rw [hs]; field_simp; norm_num
    have := Complex.norm_le_abs_re_add_abs_im (zc - z')
    simp only [Complex.sub_re, Complex.sub_im] at this
    linarith
  have hz'R : ‖z'‖ ≤ ((n + 2 : ℕ) : ℝ) := by
    have : ‖z'‖ ≤ ‖zc‖ + ‖zc - z'‖ := by
      calc ‖z'‖ = ‖zc - (zc - z')‖ := by ring_nf
        _ ≤ ‖zc‖ + ‖zc - z'‖ := norm_sub_le _ _
    have : s ≤ 1 := by linarith
    push_cast; linarith
  have hlat := hN n' hNn' a b hz'R
  have hlow := lat_annulus_lower hd hlat hn'pos (u := zc) (w := w)
    (by show ‖zc - z'‖ ≤ 3 / 4 * s; linarith) (by
      show 3 / 2 * s ≤ ‖w - z'‖
      have h3 : ‖w - zc‖ ≤ ‖w - z'‖ + ‖z' - zc‖ := by
        calc ‖w - zc‖ = ‖(w - z') + (z' - zc)‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      rw [norm_sub_rev z' zc] at h3
      have : ρ ≤ ‖w - zc‖ := le_rfl
      linarith)
  -- Lemma 2.2 at the lattice point
  have hr2 := hδ s hs0 hsδ zc hzc z' (by rw [norm_sub_rev]; linarith)
  have hn'1 : 1 < n' := by
    have : (1 : ℝ) < n' := by linarith
    exact_mod_cast this
  have hchain := lat_chain (Q := Q) (τ := τ) (m := mLo α ζ) (Hv := Hω s z') hξ hn'1 hr2.1
  have hlt : s ^ e < r := lt_of_le_of_lt (hchain.trans hlow) hdw
  have hlt2 : (ρ / 3) ^ e < r :=
    lt_of_le_of_lt (Real.rpow_le_rpow (by positivity) hsρ' he.le) hlt
  by_contra hcon
  push Not at hcon
  have h1 : r ^ (1 / e) < ρ / 3 := by linarith
  have h2 : (r ^ (1 / e)) ^ e < (ρ / 3) ^ e :=
    Real.rpow_lt_rpow (by positivity) h1 he
  rw [← Real.rpow_mul hr.le, one_div_mul_cancel he.ne', Real.rpow_one] at h2
  linarith

end LQGMetricKPZ.Internal
