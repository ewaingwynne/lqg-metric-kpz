import LQGMetricKPZ.Internal.Thick.PerfKeys
import LQGMetricKPZ.Internal.Thick.FieldBM
import LQGMetricKPZ.Internal.Thick.TwoPoint
import LQGMetricKPZ.Internal.Thick.Perfect

/-!
# Packet T3a: the two-point estimate for far pairs (GHM15 Lemma 4.6, `‖z - w‖ ≥ δ`)

`perfEn_pair_far_le`: for every `δ > 0` there are `C` and `N` such that for all levels `n ≥ N`,
all `α ∈ [0, 2]` and all centres `z, w` with `‖z - w‖ ≥ δ`,
`P(E^n(z) ∩ E^n(w)) ≤ C P(E^n(z)) P(E^n(w))`.

Proof as for `perfEn_pair_le` (T1b): keep the scales `j ≥ L` (with `2 ε_L < δ`) at both centres; the
retained annuli are separated (disjoint outer discs), hence independent
(`perfEvs_pair_prob_eq`); the at most `L` dropped events per centre are bounded below by the tube
lemma, with a constant depending only on `δ`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
open LQGMetric

namespace LQGMetricKPZ.Internal

/-- the product of the lower bounds of at most `L` dropped events -/
lemma prod_drop_lb {Q : ℕ → ℝ≥0∞} {C₀ a : ℝ} (hC₀ : 0 < C₀) (hC1 : C₀ ≤ 1) (ha0 : 0 ≤ a)
    (ha2 : a ≤ 2) (L : ℕ)
    (hQ : ∀ j : ℕ, 1 ≤ j → ENNReal.ofReal (C₀ * ((j : ℝ) + 1) ^ (-a)) ≤ Q j)
    (D : Finset ℕ) (hD : D ⊆ Finset.Icc 1 L) :
    ENNReal.ofReal ((C₀ * ((L : ℝ) + 1) ^ (-2 : ℝ)) ^ L) ≤ ∏ j ∈ D, Q j := by
  set y : ℝ := C₀ * ((L : ℝ) + 1) ^ (-2 : ℝ) with hy
  have hL1 : (1 : ℝ) ≤ (L : ℝ) + 1 := by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
  have hy0 : 0 < y := by positivity
  have hy1 : y ≤ 1 := by
    have h1 : ((L : ℝ) + 1) ^ (-2 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
    calc y ≤ 1 * 1 := mul_le_mul hC1 h1 (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have h1 : ∀ j ∈ D, ENNReal.ofReal y ≤ Q j := by
    intro j hj
    have hj' := Finset.mem_Icc.1 (hD hj)
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hQ j hj'.1)
    have hjL : (j : ℝ) + 1 ≤ (L : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hj'.2
    have e1 : ((L : ℝ) + 1) ^ (-a) ≤ ((j : ℝ) + 1) ^ (-a) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hjL (by linarith)
    have e2 : ((L : ℝ) + 1) ^ (-2 : ℝ) ≤ ((L : ℝ) + 1) ^ (-a) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    exact mul_le_mul_of_nonneg_left (e2.trans e1) hC₀.le
  have hcard : D.card ≤ L := by
    refine (Finset.card_le_card hD).trans ?_
    rw [Nat.card_Icc]; omega
  calc ENNReal.ofReal (y ^ L) = (ENNReal.ofReal y) ^ L := ENNReal.ofReal_pow hy0.le L
    _ ≤ (ENNReal.ofReal y) ^ D.card :=
        pow_le_pow_of_le_one zero_le (by simpa using hy1) hcard
    _ = ∏ j ∈ D, ENNReal.ofReal y := (Finset.prod_const _).symm
    _ ≤ _ := Finset.prod_le_prod h1

/-- **Two-point estimate for far pairs**: `P(E^n(z) ∩ E^n(w)) ≤ C P(E^n(z)) P(E^n(w))` for
`‖z - w‖ ≥ δ`, `n ≥ N(δ)`, uniformly in `α ∈ [0, 2]`. -/
theorem perfEn_pair_far_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}
    {H : ℝ → ℂ → Ω → ℝ} (hh : IsWholePlaneGFF h P) (hH : DFGPS.IsCircleAvgVersion h P H)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ α ∈ Icc (0 : ℝ) 2, ∀ z w : ℂ, δ ≤ ‖z - w‖ →
      P (perfEn H α n z ∩ perfEn H α n w) ≤
        ENNReal.ofReal C * (P (perfEn H α n z) * P (perfEn H α n w)) := by
  classical
  obtain ⟨C, hC, hE⟩ := perfE_prob_ge hh hH
  have hC₀ : 0 < min C 1 := lt_min hC one_pos
  obtain ⟨L, hL1, hLδ⟩ := exists_perfEps_lt (half_pos hδ)
  set C₀ : ℝ := min C 1 with hC₀_def
  set y : ℝ := C₀ * ((L : ℝ) + 1) ^ (-2 : ℝ) with hy
  have hy0 : 0 < y := by positivity
  set Λ : ℝ := y ^ L with hΛ
  have hΛpos : 0 < Λ := by positivity
  refine ⟨(Λ⁻¹) * Λ⁻¹, by positivity, L, fun n hn α hα z w hzw => ?_⟩
  set a : ℝ := α ^ 2 / 2 with ha_def
  have ha0 : 0 ≤ a := by positivity
  have ha2 : a ≤ 2 := by nlinarith [hα.1, hα.2]
  set kz : Finset ℕ := (Finset.Icc 1 n).filter (fun j => L ≤ j) with hkz
  set dz : Finset ℕ := (Finset.Icc 1 n).filter (fun j => ¬ L ≤ j) with hdz_def
  have hvz : ∀ j ∈ kz, 1 ≤ j ∧ j ≤ n := fun j hj => Finset.mem_Icc.1 (Finset.mem_filter.1 hj).1
  have hb : ∀ k ∈ keysOf kz, kB n k ≤ perfEps L := by
    intro k hk
    rcases mem_keysOf.1 hk with rfl | ⟨j, hj, rfl⟩
    · exact perfEps_antitone (by omega)
    · exact perfEps_antitone (Finset.mem_filter.1 hj).2
  have hcross : ∀ k ∈ keysOf kz, ∀ k' ∈ keysOf kz,
      AnnSep z (kA k) (kB n k) w (kA k') (kB n k') := by
    intro k hk k' hk'
    right; right
    linarith [hb k hk, hb k' hk']
  have hmono : perfEn H α n z ∩ perfEn H α n w ⊆ perfEvs H α n z kz ∩ perfEvs H α n w kz :=
    inter_subset_inter (perfEvs_anti α n H z (Finset.filter_subset _ _))
      (perfEvs_anti α n H w (Finset.filter_subset _ _))
  have hpair := perfEvs_pair_prob_eq hh hH α n z w kz kz hvz hvz hcross
  have hterm : ∀ (c : ℂ) (j : ℕ), 1 ≤ j →
      ENNReal.ofReal (C₀ * ((j : ℝ) + 1) ^ (-a)) ≤ P (perfE H α c j) := by
    intro c j hj
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hE α hα.1 c j hj)
    have : 0 ≤ ((j : ℝ) + 1) ^ (-a) := by positivity
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) this
  have hdsub : dz ⊆ Finset.Icc 1 L := by
    intro j hj
    simp only [hdz_def, Finset.mem_filter, Finset.mem_Icc] at hj ⊢
    omega
  have hD : ∀ c : ℂ, ENNReal.ofReal Λ ≤ ∏ j ∈ dz, P (perfE H α c j) := fun c =>
    prod_drop_lb hC₀ (min_le_right _ _) ha0 ha2 L (hterm c) dz hdsub
  have hP : ∀ c : ℂ, P (perfEn H α n c) =
      (P (perfF H c (n + 1)) * ∏ j ∈ kz, P (perfE H α c j)) * ∏ j ∈ dz, P (perfE H α c j) := by
    intro c
    rw [perfEn_eq_perfEvs, perfEvs_prob_eq hh hH α n c _ (fun j hj => Finset.mem_Icc.1 hj),
      mul_assoc, Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 n) (fun j => L ≤ j)]
  have hQ : ∀ c : ℂ, P (perfF H c (n + 1)) * ∏ j ∈ kz, P (perfE H α c j) ≤
      ENNReal.ofReal Λ⁻¹ * P (perfEn H α n c) := by
    intro c
    set Q := P (perfF H c (n + 1)) * ∏ j ∈ kz, P (perfE H α c j)
    calc Q = ENNReal.ofReal Λ⁻¹ * ENNReal.ofReal Λ * Q := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.2 hΛpos.le), inv_mul_cancel₀ hΛpos.ne',
            ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal Λ⁻¹ * (∏ j ∈ dz, P (perfE H α c j)) * Q := by gcongr; exact hD c
      _ = ENNReal.ofReal Λ⁻¹ * (Q * ∏ j ∈ dz, P (perfE H α c j)) := by ring
      _ = _ := by rw [hP c]
  calc P (perfEn H α n z ∩ perfEn H α n w)
      ≤ P (perfEvs H α n z kz ∩ perfEvs H α n w kz) := measure_mono hmono
    _ = _ := hpair
    _ ≤ (ENNReal.ofReal Λ⁻¹ * P (perfEn H α n z)) * (ENNReal.ofReal Λ⁻¹ * P (perfEn H α n w)) :=
        mul_le_mul' (hQ z) (hQ w)
    _ = ENNReal.ofReal (Λ⁻¹ * Λ⁻¹) * (P (perfEn H α n z) * P (perfEn H α n w)) := by
        rw [ENNReal.ofReal_mul (inv_nonneg.2 hΛpos.le)]; ring

end LQGMetricKPZ.Internal
