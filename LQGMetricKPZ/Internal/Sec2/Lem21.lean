import LQGMetricKPZ.Frozen.Defs.DimQ
import LQGMetricKPZ.Frozen.Defs.ThickPts
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Lemma 2.1 (`lem:2.1`) in the countable-stability form

For `α ∈ ℝ`, `ζ > 0` and a version `H` of the circle-average process, the sets
`thickBlock H α ζ n X` (points of `X` of norm `≤ n` whose circle-average ratio lies in
`[α - ζ, α + ζ]` for all `ε ∈ (0, 1/(n+1)]`; this is `X^{α,ζ}` with `ε̄ = 1/(n+1)`, S1 P4) are
increasing in `n` and cover `X ∩ T^α`.  The proof is deterministic in `ω`.  Countable stability
of Hausdorff dimension, for both the Euclidean and the quantum metric, gives
`dim(X ∩ T^α) = sup_n dim(X_n)` (the "for every real `c < dim` there is `N`" form of S1 P10 is
a consequence), and `dimH_le_mul_dimQ_of_levels` is the form used for Proposition 2.5.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal

open LQGMetric Set Filter Topology
open scoped ENNReal

/-- `X^{α,ζ}` with `ε̄ = 1/(n+1)`, restricted to the closed ball of radius `n`. -/
def thickBlock (H : ℝ → ℂ → ℝ) (α ζ : ℝ) (n : ℕ) (X : Set ℂ) : Set ℂ :=
  {z | z ∈ X ∧ ‖z‖ ≤ n ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / ((n : ℝ) + 1) →
    α - ζ ≤ H ε z / Real.log ε⁻¹ ∧ H ε z / Real.log ε⁻¹ ≤ α + ζ}

theorem thickBlock_subset (H : ℝ → ℂ → ℝ) (α ζ : ℝ) (n : ℕ) (X : Set ℂ) :
    thickBlock H α ζ n X ⊆ X := fun _ hz => hz.1

theorem thickBlock_mono (H : ℝ → ℂ → ℝ) (α ζ : ℝ) {n n' : ℕ} (hn : n ≤ n') (X : Set ℂ) :
    thickBlock H α ζ n X ⊆ thickBlock H α ζ n' X := by
  intro z ⟨hzX, hzn, hz⟩
  refine ⟨hzX, hzn.trans (by exact_mod_cast hn), fun ε hε hεn => hz ε hε (hεn.trans ?_)⟩
  have : (n : ℝ) ≤ n' := by exact_mod_cast hn
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- (2.2): `X ∩ T^α ⊆ ⋃ₙ X_n`. -/
theorem inter_thickPts_subset_iUnion (H : ℝ → ℂ → ℝ) (α : ℝ) {ζ : ℝ} (hζ : 0 < ζ) (X : Set ℂ) :
    X ∩ thickPts H α ⊆ ⋃ n : ℕ, thickBlock H α ζ n (X ∩ thickPts H α) := by
  intro z ⟨hzX, hzT⟩
  have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, H ε z / Real.log ε⁻¹ ∈ Icc (α - ζ) (α + ζ) :=
    hzT.eventually (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨b, hb, hb2⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (by norm_num : (0 : ℝ) < 1)).1 h1
  obtain ⟨n, hn⟩ := exists_nat_ge (max (1 / b) ‖z‖)
  refine mem_iUnion.2 ⟨n, ⟨hzX, hzT⟩, (le_max_right _ _).trans hn, fun ε hε hεn => hb2 ⟨hε, ?_⟩⟩
  have hn1 : 1 / b ≤ n := (le_max_left _ _).trans hn
  have : 1 / ((n : ℝ) + 1) < b := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_le_iff₀ hb] at hn1
    nlinarith
  exact lt_of_le_of_lt hεn this

/-- Countable stability for the Euclidean and the quantum dimension of a union. -/
theorem dimH_iUnion_eq {ι : Type*} [Countable ι] (Z : ι → Set ℂ) :
    dimH (⋃ i, Z i) = ⨆ i, dimH (Z i) := dimH_iUnion Z

theorem dimQ_iUnion_eq {ι : Type*} [Countable ι] (D : ContMetric) (Z : ι → Set ℂ) :
    dimQ D (⋃ i, Z i) = ⨆ i, dimQ D (Z i) := by
  unfold dimQ
  rw [image_iUnion]
  exact dimH_iUnion _

/-- If a set is covered by countably many subsets satisfying `dim⁰ ≤ c · dim^γ` then it does too. -/
theorem dimH_le_mul_dimQ_of_levels (D : ContMetric) {Y : Set ℂ} {Z : ℕ → Set ℂ} (hZ : Y ⊆ ⋃ n, Z n)
    (hZY : ∀ n, Z n ⊆ Y) (c : ℝ≥0∞) (h : ∀ n, dimH (Z n) ≤ c * dimQ D (Z n)) :
    dimH Y ≤ c * dimQ D Y := by
  calc dimH Y ≤ dimH (⋃ n, Z n) := dimH_mono hZ
    _ = ⨆ n, dimH (Z n) := dimH_iUnion Z
    _ ≤ c * dimQ D Y := by
      refine iSup_le fun n => (h n).trans ?_
      refine mul_le_mul_right ?_ c
      exact dimH_mono (image_mono (hZY n))

end LQGMetricKPZ.Internal
