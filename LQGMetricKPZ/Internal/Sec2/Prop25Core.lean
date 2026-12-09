import LQGMetricKPZ.Internal.Sec2.Prop25Key
import LQGMetricKPZ.Internal.KPZ.LowerCover

/-!
# Proposition 2.5, the covering argument (2.23)

For a block `S = X^{α,ζ}` and a length metric `d` on which the lattice bounds and the Lemma 2.3
event hold: `dim⁰ S ≤ (ξ(Q - m_{α,ζ}) + τ) · dim^γ S`.  Covers of `S` by `d`-balls with centres in
`S` and `∑ r̃_i^ℓ` small are turned into Euclidean covers by balls of radius `3 r̃_i^{1/e}`
(`key_ball`), and `dimH_le_of_covers` finishes (tex:L895-L930; S1 P2, T4).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal

open LQGMetric Set Metric Filter Topology
open scoped ENNReal

theorem ediam_closedBall_le (x : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    Metric.ediam (closedBall x r) ≤ ENNReal.ofReal (2 * r) := by
  refine Metric.ediam_le fun a ha b hb => ?_
  rw [edist_le_ofReal (by positivity)]
  rw [mem_closedBall] at ha hb
  calc dist a b ≤ dist a x + dist x b := dist_triangle _ _ _
    _ ≤ r + r := by rw [dist_comm x b]; exact add_le_add ha hb
    _ = 2 * r := by ring

/-- **Proposition 2.5, step (2.23)** for the blocks `X^{α,ζ}`. -/
theorem prop25_block {ξ Q τ ζ α : ℝ} (hξ : 0 < ξ) (hτ : 0 < τ) (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (he : 0 < ξ * (Q - mLo α ζ) + τ) {d : ContMetric} (hd : d.IsLength)
    {Hω : ℝ → ℂ → ℝ} (hL : Lem23Event Hω ζ)
    (hLat : ∀ R : ℕ, ∃ N : ℕ, ∀ n' : ℕ, N ≤ n' → ∀ a b : ℤ, ‖latticePt n' a b‖ ≤ R →
      LatBound ξ Q τ d Hω n' (latticePt n' a b))
    (Y : Set ℂ) (n : ℕ) :
    dimH (thickBlock Hω α ζ n Y) ≤
      ENNReal.ofReal (ξ * (Q - mLo α ζ) + τ) * LQGMetricKPZ.dimQ d (thickBlock Hω α ζ n Y) := by
  set e : ℝ := ξ * (Q - mLo α ζ) + τ with hedef
  set S : Set ℂ := thickBlock Hω α ζ n Y with hSdef
  by_cases hS : S.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.1 hS]; simp
  by_cases hq : LQGMetricKPZ.dimQ d S = ⊤
  · rw [hq, ENNReal.mul_top (ENNReal.ofReal_pos.2 he).ne']; exact le_top
  obtain ⟨r₀, hr₀, hkey⟩ := key_ball hξ hτ hζ0 hζ1 he hd hL hLat Y n
  have hne : (d.pt '' S).Nonempty := hS.image _
  -- the claim for each real ℓ above the quantum dimension
  have claim : ∀ ℓ : ℝ, 0 < ℓ → LQGMetricKPZ.dimQ d S < ENNReal.ofReal ℓ →
      dimH S ≤ ENNReal.ofReal (e * ℓ) := by
    intro ℓ hℓ hlt
    have hlt' : dimH (d.pt '' S) < ENNReal.ofReal ℓ := hlt
    have heℓ : 0 < e * ℓ := mul_pos he hℓ
    set K6 : ℝ≥0∞ := (6 : ℝ≥0∞) ^ (e * ℓ) with hK6
    have hK60 : K6 ≠ 0 := (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne'
    have hK6T : K6 ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg heℓ.le (by norm_num)
    set ε : ℕ → ℝ≥0∞ := fun k => min (ENNReal.ofReal r₀ ^ ℓ) ((2⁻¹ : ℝ≥0∞) ^ k / K6) with hε
    have hε0 : ∀ k, 0 < ε k := by
      intro k
      refine lt_min (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hr₀) ENNReal.ofReal_ne_top) ?_
      exact ENNReal.div_pos (pow_ne_zero _ (by simp)) hK6T
    choose z s hzY hs0 hcov hsum using fun k =>
      exists_ball_cover_centres_metric hne hlt' (ε := ε k) (hε0 k)
    have hsr : ∀ k j, s k j < r₀ := by
      intro k j
      have h1 : ENNReal.ofReal (s k j) ^ ℓ < ε k :=
        lt_of_le_of_lt (ENNReal.le_tsum (f := fun j => ENNReal.ofReal (s k j) ^ ℓ) j) (hsum k)
      have h2 : ENNReal.ofReal (s k j) ^ ℓ < ENNReal.ofReal r₀ ^ ℓ :=
        lt_of_lt_of_le h1 (min_le_left _ _)
      have h3 : ENNReal.ofReal (s k j) < ENNReal.ofReal r₀ := (ENNReal.rpow_lt_rpow_iff hℓ).1 h2
      exact (ENNReal.ofReal_lt_ofReal_iff hr₀).1 h3
    set t : ℕ → ℕ → Set ℂ := fun k j => closedBall (d.unpt (z k j)) (3 * (s k j) ^ (1 / e)) with ht
    have hcov' : ∀ k, S ⊆ ⋃ j, t k j := by
      intro k y hy
      have hy' : d.pt y ∈ d.pt '' S := ⟨y, hy, rfl⟩
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcov k hy')
      refine Set.mem_iUnion.2 ⟨j, ?_⟩
      obtain ⟨zc, hzc, hzceq⟩ := hzY k j
      have hzc' : d.unpt (z k j) = zc := by rw [← hzceq]; rfl
      rw [mem_closedBall, dist_eq_norm, hzc']
      have hd1 : d.1 (zc, y) < s k j := by
        have : dist (d.pt y) (z k j) = d.1 (y, zc) := by
          rw [← hzceq]; rfl
        rw [Metric.mem_ball, this] at hj
        rw [d.2.symm]; exact hj
      have := hkey zc hzc y (s k j) (hs0 k j) (hsr k j) hd1
      exact this
    have hsmall : ∀ k, ∑' j, Metric.ediam (t k j) ^ (e * ℓ) ≤ (2⁻¹ : ℝ≥0∞) ^ k := by
      intro k
      have hterm : ∀ j, Metric.ediam (t k j) ^ (e * ℓ) ≤ K6 * ENNReal.ofReal (s k j) ^ ℓ := by
        intro j
        have hs1 : 0 ≤ s k j := (hs0 k j).le
        have hc : 0 ≤ 3 * (s k j) ^ (1 / e) := by positivity
        calc Metric.ediam (t k j) ^ (e * ℓ)
            ≤ ENNReal.ofReal (2 * (3 * (s k j) ^ (1 / e))) ^ (e * ℓ) :=
              ENNReal.rpow_le_rpow (ediam_closedBall_le _ hc) heℓ.le
          _ = ENNReal.ofReal ((2 * (3 * (s k j) ^ (1 / e))) ^ (e * ℓ)) :=
              ENNReal.ofReal_rpow_of_nonneg (by positivity) heℓ.le
          _ = ENNReal.ofReal (6 ^ (e * ℓ) * (s k j) ^ ℓ) := by
              congr 1
              rw [show 2 * (3 * (s k j) ^ (1 / e)) = 6 * (s k j) ^ (1 / e) by ring,
                Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hs1]
              congr 2
              field_simp
          _ = K6 * ENNReal.ofReal (s k j) ^ ℓ := by
              rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg (by norm_num)
                heℓ.le, ← ENNReal.ofReal_rpow_of_nonneg hs1 hℓ.le]
              simp [hK6]
      calc ∑' j, Metric.ediam (t k j) ^ (e * ℓ) ≤ ∑' j, K6 * ENNReal.ofReal (s k j) ^ ℓ :=
            ENNReal.tsum_le_tsum hterm
        _ = K6 * ∑' j, ENNReal.ofReal (s k j) ^ ℓ := ENNReal.tsum_mul_left
        _ ≤ K6 * ε k := by gcongr; exact (hsum k).le
        _ ≤ K6 * ((2⁻¹ : ℝ≥0∞) ^ k / K6) := by gcongr; exact min_le_right _ _
        _ = (2⁻¹ : ℝ≥0∞) ^ k := by rw [mul_comm, ENNReal.div_mul_cancel hK60 hK6T]
    exact dimH_le_of_covers heℓ t hcov' (Eventually.of_forall hsmall)
  -- passage to the limit
  set q : ℝ≥0∞ := LQGMetricKPZ.dimQ d S with hqdef
  have hqr : q = ENNReal.ofReal q.toReal := (ENNReal.ofReal_toReal hq).symm
  have hlim : Tendsto (fun k : ℕ => ENNReal.ofReal (e * (q.toReal + 1 / ((k : ℝ) + 1))))
      atTop (𝓝 (ENNReal.ofReal (e * q.toReal))) := by
    refine ENNReal.tendsto_ofReal ?_
    have : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using ((this.const_add q.toReal).const_mul e)
  have hfin : dimH S ≤ ENNReal.ofReal (e * q.toReal) := by
    refine ge_of_tendsto' hlim fun k => claim _ (by positivity) ?_
    rw [hqr]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by simp; positivity)
  calc dimH S ≤ ENNReal.ofReal (e * q.toReal) := hfin
    _ = ENNReal.ofReal e * q := by
        rw [ENNReal.ofReal_mul he.le]; congr 1; exact hqr.symm

end LQGMetricKPZ.Internal
