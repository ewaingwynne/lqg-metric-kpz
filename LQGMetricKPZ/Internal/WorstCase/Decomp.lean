import LQGMetricKPZ.Internal.WorstCase.Translate

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal.WC

open LQGMetric MeasureTheory Set
open scoped ENNReal NNReal

/-- the piece of `X` in the translated unit square, translated back -/
def Yz (X : Set ℂ) (z : ℤ × ℤ) : Set ℂ := (fun u => u + zc z) ⁻¹' X ∩ unitSq

lemma eq_iUnion_Yz (X : Set ℂ) : X = ⋃ z : ℤ × ℤ, (fun u => u + zc z) '' Yz X z := by
  ext w
  simp only [mem_iUnion, mem_image]
  constructor
  · intro hw
    obtain ⟨z, hz⟩ := exists_zc_mem_unit w
    exact ⟨z, w - zc z, ⟨by simpa using hw, hz⟩, by simp⟩
  · rintro ⟨z, u, ⟨hu, -⟩, rfl⟩
    exact hu

lemma dimH_translate (Y : Set ℂ) (z : ℂ) : dimH ((fun u => u + z) '' Y) = dimH Y :=
  (IsometryEquiv.addRight z).isometry.dimH_image Y

lemma dimH_Yz_le (X : Set ℂ) (z : ℤ × ℤ) : dimH (Yz X z) ≤ dimH X := by
  rw [← dimH_translate (Yz X z) (zc z)]
  refine dimH_mono ?_
  rintro _ ⟨u, ⟨hu, -⟩, rfl⟩
  exact hu

lemma dimH_eq_iSup_Yz (X : Set ℂ) : dimH X = ⨆ z : ℤ × ℤ, dimH (Yz X z) := by
  conv_lhs => rw [eq_iUnion_Yz X]
  rw [dimH_iUnion]
  simp only [dimH_translate]

/-- a.s. decomposition of the quantum dimension -/
lemma dimH_pt_eq_iSup {d : ContMetric} (dz : ℤ × ℤ → ContMetric)
    (hK : ∀ z, ∃ K : ℝ, 0 < K ∧ ∀ u v : ℂ, d.1 (u + zc z, v + zc z) = K * (dz z).1 (u, v))
    (X : Set ℂ) : dimH (d.pt '' X) = ⨆ z : ℤ × ℤ, dimH ((dz z).pt '' Yz X z) := by
  conv_lhs => rw [eq_iUnion_Yz X]
  rw [image_iUnion, dimH_iUnion]
  refine iSup_congr fun z => ?_
  obtain ⟨K, hK0, hKz⟩ := hK z
  exact dimH_image_translate hK0 hKz (Yz X z)

end LQGMetricKPZ.Internal.WC
