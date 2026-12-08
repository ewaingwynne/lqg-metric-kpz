import LQGMetric.Statement.Metric

/-!
# From local to uniform Hölder constants (deterministic)

For a continuous metric `D` on `ℂ` and a closed ball `K = B̄_R(0)`: a local bound
`D(u,v) ≤ |u-v|^χ` for `|u-v| ≤ ε` gives `D(u,v) ≤ C |u-v|^χ` on all of `K × K`, and a local bound
`|u-v|^χ' ≤ D(u,v)` for `|u-v| ≤ ε` gives `|u-v| ≤ C D(u,v)^{1/χ'}` on all of `K × K`
(boundedness, resp. positivity of `D` on the compact set `{|u-v| ≥ ε}`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ

open LQGMetric Metric Set

/-- local upper Hölder bound upgrades to a global one on a closed ball -/
theorem holder_upper_const (D : ContMetric) {χ ε R : ℝ} (hχ : 0 < χ) (hε : 0 < ε)
    (H : ∀ u ∈ closedBall (0 : ℂ) R, ∀ v ∈ closedBall (0 : ℂ) R, ‖u - v‖ ≤ ε →
      D.1 (u, v) ≤ ‖u - v‖ ^ χ) :
    ∃ C : ℝ, ∀ u ∈ closedBall (0 : ℂ) R, ∀ v ∈ closedBall (0 : ℂ) R,
      D.1 (u, v) ≤ C * ‖u - v‖ ^ χ := by
  have hK : IsCompact (closedBall (0 : ℂ) R ×ˢ closedBall (0 : ℂ) R) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn D.1.continuous.continuousOn
  have hεχ : 0 < ε ^ χ := Real.rpow_pos_of_pos hε χ
  refine ⟨max 1 (max M 0 / ε ^ χ), fun u hu v hv => ?_⟩
  have hnn : 0 ≤ ‖u - v‖ ^ χ := Real.rpow_nonneg (norm_nonneg _) χ
  by_cases hle : ‖u - v‖ ≤ ε
  · calc D.1 (u, v) ≤ ‖u - v‖ ^ χ := H u hu v hv hle
      _ = 1 * ‖u - v‖ ^ χ := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hnn
  · rw [not_le] at hle
    have h1 : ε ^ χ ≤ ‖u - v‖ ^ χ := Real.rpow_le_rpow hε.le hle.le hχ.le
    have h2 : D.1 (u, v) ≤ max M 0 := by
      have := hM (u, v) ⟨hu, hv⟩
      exact (le_abs_self _).trans (this.trans (le_max_left _ _))
    calc D.1 (u, v) ≤ max M 0 := h2
      _ = (max M 0 / ε ^ χ) * ε ^ χ := by field_simp
      _ ≤ (max M 0 / ε ^ χ) * ‖u - v‖ ^ χ :=
          mul_le_mul_of_nonneg_left h1 (div_nonneg (le_max_right _ _) hεχ.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hnn

/-- a continuous metric is nonnegative -/
theorem contMetric_nonneg (D : ContMetric) (x y : ℂ) : 0 ≤ D.1 (x, y) := by
  have h1 := D.2.triangle x y x
  have h2 := D.2.self_eq_zero x
  have h3 := D.2.symm y x
  simp only [h2] at h1
  linarith

/-- local lower (inverse-Hölder) bound upgrades to a global one on a closed ball -/
theorem holder_lower_const (D : ContMetric) {χ' ε R : ℝ} (hχ' : 0 < χ') (hε : 0 < ε)
    (H : ∀ u ∈ closedBall (0 : ℂ) R, ∀ v ∈ closedBall (0 : ℂ) R, ‖u - v‖ ≤ ε →
      ‖u - v‖ ^ χ' ≤ D.1 (u, v)) :
    ∃ C : ℝ, ∀ u ∈ closedBall (0 : ℂ) R, ∀ v ∈ closedBall (0 : ℂ) R,
      ‖u - v‖ ≤ C * D.1 (u, v) ^ (1 / χ') := by
  have hK : IsCompact (closedBall (0 : ℂ) R ×ˢ closedBall (0 : ℂ) R) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  set S : Set (ℂ × ℂ) := (closedBall (0 : ℂ) R ×ˢ closedBall (0 : ℂ) R) ∩
    {p | ε ≤ ‖p.1 - p.2‖} with hS
  have hSc : IsCompact S :=
    hK.inter_right (isClosed_le continuous_const (by fun_prop))
  obtain ⟨δ, hδ, hδS⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ S, δ ≤ D.1 p := by
    rcases S.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun p hp => by simp [he] at hp⟩
    · obtain ⟨p0, hp0, hmin⟩ := hSc.exists_isMinOn hne D.1.continuous.continuousOn
      refine ⟨D.1 p0, ?_, fun p hp => hmin hp⟩
      refine lt_of_le_of_ne (contMetric_nonneg D _ _) (fun h0 => ?_)
      have := D.2.eq_of_eq_zero p0.1 p0.2 h0.symm
      have h2 := hp0.2
      simp only [mem_setOf_eq, this, sub_self, norm_zero] at h2
      linarith
  have hδ' : 0 < δ ^ (1 / χ') := Real.rpow_pos_of_pos hδ _
  refine ⟨max 1 (2 * R * (δ ^ (1 / χ'))⁻¹), fun u hu v hv => ?_⟩
  have hnn : 0 ≤ D.1 (u, v) ^ (1 / χ') := Real.rpow_nonneg (contMetric_nonneg D _ _) _
  by_cases hle : ‖u - v‖ ≤ ε
  · have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) χ') (H u hu v hv hle)
      (by positivity : (0 : ℝ) ≤ 1 / χ')
    rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hχ'.ne', Real.rpow_one] at h1
    calc ‖u - v‖ ≤ D.1 (u, v) ^ (1 / χ') := h1
      _ = 1 * D.1 (u, v) ^ (1 / χ') := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hnn
  · rw [not_le] at hle
    have hmem : (u, v) ∈ S := ⟨⟨hu, hv⟩, hle.le⟩
    have h1 : δ ^ (1 / χ') ≤ D.1 (u, v) ^ (1 / χ') :=
      Real.rpow_le_rpow hδ.le (hδS _ hmem) (by positivity)
    have hu' : ‖u‖ ≤ R := by simpa using hu
    have hv' : ‖v‖ ≤ R := by simpa using hv
    have h2 : ‖u - v‖ ≤ 2 * R := by
      calc ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le _ _
        _ ≤ 2 * R := by linarith
    have hR : 0 ≤ 2 * R * (δ ^ (1 / χ'))⁻¹ := by
      have : 0 ≤ 2 * R := (norm_nonneg _).trans h2
      positivity
    calc ‖u - v‖ ≤ 2 * R := h2
      _ = 2 * R * (δ ^ (1 / χ'))⁻¹ * δ ^ (1 / χ') := by field_simp
      _ ≤ 2 * R * (δ ^ (1 / χ'))⁻¹ * D.1 (u, v) ^ (1 / χ') :=
          mul_le_mul_of_nonneg_left h1 hR
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hnn

end LQGMetricKPZ
