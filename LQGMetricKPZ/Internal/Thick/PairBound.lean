import LQGMetricKPZ.Internal.Thick.FarPair
import LQGMetricKPZ.Infrastructure.Energy.Basic

/-!
# Packet T3a: the pair bound in kernel form

`perfEn_pair_kernel_le`: for `n ≥ N`, grid centres `z, w` of level `n` and *every* `x ∈ S_n(z)`,
`y ∈ S_n(w)`:
`P(E^n(z) ∩ E^n(w)) ≤ C (‖x - y‖^{-c} + 1) P(E^n(z)) P(E^n(w))` with `c = α²/2 + η`.
It combines the one-point estimate (diagonal), the near-pair estimate and the far-pair estimate;
`‖x - y‖ ≤ 3 ‖z - w‖` for distinct centres (the squares have side `ε_n ≤ ‖z - w‖`) and
`‖x - y‖ ≤ 2 ε_n` on the diagonal.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
open LQGMetric

namespace LQGMetricKPZ.Internal

lemma ofReal_le_mul_rieszKernel {c K T : ℝ} (hc : 0 < c) (hK : 0 < K) (u : ℂ)
    (h : u ≠ 0 → T ≤ K * ‖u‖ ^ (-c)) :
    ENNReal.ofReal T ≤ ENNReal.ofReal K * rieszKernel c u := by
  by_cases hu : u = 0
  · subst hu
    have : rieszKernel c 0 = ⊤ := by
      unfold rieszKernel
      simp only [nnnorm_zero, ENNReal.coe_zero]
      exact ENNReal.zero_rpow_of_neg (by linarith)
    rw [this, ENNReal.mul_top (by simpa using hK)]
    exact le_top
  · rw [rieszKernel_eq_ofReal c hu, ← ENNReal.ofReal_mul hK.le]
    exact ENNReal.ofReal_le_ofReal (h hu)

lemma rpow_neg_le_of_le_mul {c lam t u : ℝ} (hc : 0 ≤ c) (hlam : 0 < lam) (ht : 0 < t) (hu : 0 < u)
    (h : u ≤ lam * t) : t ^ (-c) ≤ lam ^ c * u ^ (-c) := by
  have h1 : t⁻¹ ≤ lam * u⁻¹ := by
    have h2 : u * t⁻¹ ≤ lam := by
      rw [← div_eq_mul_inv, div_le_iff₀ ht]; linarith
    calc t⁻¹ = u⁻¹ * (u * t⁻¹) := by field_simp
      _ ≤ u⁻¹ * lam := by gcongr
      _ = lam * u⁻¹ := mul_comm _ _
  calc t ^ (-c) = (t⁻¹) ^ c := by rw [Real.rpow_neg ht.le, Real.inv_rpow ht.le]
    _ ≤ (lam * u⁻¹) ^ c := Real.rpow_le_rpow (by positivity) h1 hc
    _ = _ := by rw [Real.mul_rpow hlam.le (by positivity), Real.inv_rpow hu.le, Real.rpow_neg hu.le]

lemma norm_sub_le_two_eps {n : ℕ} {z w x y : ℂ} (hx : x ∈ perfSqC n z) (hy : y ∈ perfSqC n w) :
    ‖x - y‖ ≤ ‖z - w‖ + 2 * perfEps n := by
  have h1 := norm_sub_le_of_mem_perfSqC hx
  have h2 := norm_sub_le_of_mem_perfSqC hy
  calc ‖x - y‖ = ‖(x - z) + (z - w) + (w - y)‖ := by ring_nf
    _ ≤ ‖x - z‖ + ‖z - w‖ + ‖w - y‖ := norm_add₃_le
    _ ≤ _ := by rw [norm_sub_rev w y]; linarith

/-- **Pair bound in kernel form.** -/
theorem perfEn_pair_kernel_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}
    {H : ℝ → ℂ → Ω → ℝ} (hh : IsWholePlaneGFF h P) (hH : DFGPS.IsCircleAvgVersion h P H)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 2) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      (∀ z : ℂ, ENNReal.ofReal (perfEps n ^ (α ^ 2 / 2 + η)) ≤ P (perfEn H α n z)) ∧
      ∀ z ∈ perfGrid n, ∀ w ∈ perfGrid n, ∀ x ∈ perfSqC n z, ∀ y ∈ perfSqC n w,
        P (perfEn H α n z ∩ perfEn H α n w) ≤
          ENNReal.ofReal C * (rieszKernel (α ^ 2 / 2 + η) (x - y) + 1) *
            (P (perfEn H α n z) * P (perfEn H α n w)) := by
  have := hh.gaussian.isProbabilityMeasure
  set c : ℝ := α ^ 2 / 2 + η with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨N₁, hN₁⟩ := perfEn_prob_ge hh hH η hη
  obtain ⟨δ, hδ, hnear⟩ := perfEn_pair_le hh hH η hη
  obtain ⟨Cf, hCf, N₂, hfar⟩ := perfEn_pair_far_le hh hH hδ
  set C : ℝ := max (max (2 ^ c) (3 ^ c)) Cf with hCdef
  have hC2 : 2 ^ c ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hC3 : 3 ^ c ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hCf' : Cf ≤ C := le_max_right _ _
  have hCpos : 0 < C := lt_of_lt_of_le hCf hCf'
  refine ⟨C, hCpos, max N₁ N₂, fun n hn => ⟨fun z => hN₁ n ((le_max_left _ _).trans hn) α hα z, ?_⟩⟩
  intro z hz w hw x hx y hy
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn2 : N₂ ≤ n := (le_max_right _ _).trans hn
  have hε := perfEps_pos n
  set pz := P (perfEn H α n z)
  set pw := P (perfEn H α n w)
  have hker : ∀ T K : ℝ, 0 < K → K ≤ C → (∀ u : ℂ, u = x - y → u ≠ 0 → T ≤ K * ‖u‖ ^ (-c)) →
      ENNReal.ofReal T * (pz * pw) ≤
        ENNReal.ofReal C * (rieszKernel c (x - y) + 1) * (pz * pw) := by
    intro T K hK hKC hT
    have h0 : ENNReal.ofReal T ≤ ENNReal.ofReal C * (rieszKernel c (x - y) + 1) :=
      calc ENNReal.ofReal T ≤ ENNReal.ofReal K * rieszKernel c (x - y) :=
            ofReal_le_mul_rieszKernel hc0 hK _ (hT _ rfl)
        _ ≤ ENNReal.ofReal C * (rieszKernel c (x - y) + 1) := by
            gcongr
            exact le_self_add
    gcongr
  by_cases hzw : z = w
  · subst hzw
    rw [inter_self]
    have hp : ENNReal.ofReal (perfEps n ^ c) ≤ pz := hN₁ n hn1 α hα z
    have hp1 : pz ≤ 1 := prob_le_one
    have hε' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (perfEps n ^ (-c)) * pz := by
      calc (1 : ℝ≥0∞) = ENNReal.ofReal (perfEps n ^ (-c)) * ENNReal.ofReal (perfEps n ^ c) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hε]; simp
        _ ≤ _ := by gcongr
    have h1 : pz ≤ ENNReal.ofReal (perfEps n ^ (-c)) * (pz * pz) := by
      calc pz = 1 * pz := (one_mul _).symm
        _ ≤ (ENNReal.ofReal (perfEps n ^ (-c)) * pz) * pz := by gcongr
        _ = _ := by ring
    refine h1.trans ?_
    refine hker (perfEps n ^ (-c)) (2 ^ c) (by positivity) hC2 ?_
    intro u hu hu0
    have hnorm : ‖u‖ ≤ 2 * perfEps n := by
      have := norm_sub_le_two_eps hx hy
      rw [hu]; simpa using this
    exact rpow_neg_le_of_le_mul hc0.le (by norm_num) hε (norm_pos_iff.2 hu0) (by linarith)
  · have hdpos : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hzw)
    have hnd : perfEps n ≤ ‖z - w‖ := grid_dist_ge hz hw hzw
    by_cases hdl : ‖z - w‖ < δ
    · have := hnear n α hα z hz w hw hzw hdl
      rw [mul_assoc] at this
      refine this.trans ?_
      refine hker _ (3 ^ c) (by positivity) hC3 ?_
      intro u hu hu0
      have hnorm : ‖u‖ ≤ 3 * ‖z - w‖ := by
        have := norm_sub_le_two_eps hx hy
        rw [hu]; linarith
      have := rpow_neg_le_of_le_mul (c := c) hc0.le (by norm_num : (0 : ℝ) < 3) hdpos
        (norm_pos_iff.2 hu0) hnorm
      rw [show -(α ^ 2 / 2) - η = -c by rw [hc]; ring]
      rw [show ‖u‖ ^ (-c) = ‖u‖ ^ (-c) from rfl]
      exact this
    · have := hfar n hn2 α hα z w (not_lt.1 hdl)
      refine this.trans ?_
      calc ENNReal.ofReal Cf * (pz * pw) ≤ ENNReal.ofReal C * 1 * (pz * pw) := by
            gcongr; simpa using ENNReal.ofReal_le_ofReal hCf'
        _ ≤ _ := by gcongr; simp

end LQGMetricKPZ.Internal
