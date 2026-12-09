import LQGMetricKPZ.Internal.Tiling.Basic
import LQGMetricKPZ.Internal.Reduction.Normalize
import LQGMetric.Field.CircleAvgAffine
import LQGMetric.Metric.WeylBasic

/-!
# Reduction to the unit square: translation by lattice points (S2 G4)

For a normalized whole-plane GFF `g` and `z ∈ ℂ`, `g_z := g(· + z) − g(· + z)_1(0)` is again a
normalized whole-plane GFF on the same space, and (Axioms III, IV) almost surely
`D_g(u + z, v + z) = e^{ξ c} D_{g_z}(u, v)` with a random constant `c`.  Hence the image
`(ℂ, D_g)` of `X ∩ (z + [0,1]²)` has the same Hausdorff dimension as that of
`(X − z) ∩ [0,1]²` in `(ℂ, D_{g_z})`.  Countable stability of `dimH` then reduces statements
about arbitrary `X ⊆ ℂ` to `X ⊆ [0,1]²`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal.WC

open LQGMetric MeasureTheory Set
open scoped ENNReal NNReal

/-- the lattice point `m + n i` -/
noncomputable def zc (z : ℤ × ℤ) : ℂ := ⟨z.1, z.2⟩

lemma exists_zc_mem_unit (w : ℂ) : ∃ z : ℤ × ℤ, w - zc z ∈ unitSq := by
  refine ⟨(⌊w.re⌋, ⌊w.im⌋), ?_⟩
  rw [mem_unitSq]
  simp only [zc, Complex.sub_re, Complex.sub_im]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [Int.floor_le w.re]
  · linarith [Int.lt_floor_add_one w.re]
  · linarith [Int.floor_le w.im]
  · linarith [Int.lt_floor_add_one w.im]

/-- a scaled translate of a metric has the same Hausdorff dimension of images -/
theorem dimH_image_translate {d d' : ContMetric} {z : ℂ} {K : ℝ} (hK : 0 < K)
    (h : ∀ u v : ℂ, d.1 (u + z, v + z) = K * d'.1 (u, v)) (Y : Set ℂ) :
    dimH (d.pt '' ((fun u => u + z) '' Y)) = dimH (d'.pt '' Y) := by
  have hKn : (0 : ℝ) ≤ K := hK.le
  have hf : LipschitzWith (Real.toNNReal K)
      (fun p : d'.Space => (d.pt (d'.unpt p + z) : d.Space)) := by
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    show d.1 (d'.unpt p + z, d'.unpt q + z) ≤ _
    rw [h, Real.coe_toNNReal _ hKn]
    exact le_of_eq rfl
  have hg : LipschitzWith (Real.toNNReal K⁻¹)
      (fun q : d.Space => (d'.pt (d.unpt q - z) : d'.Space)) := by
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    show d'.1 (d.unpt p - z, d.unpt q - z) ≤ _
    rw [Real.coe_toNNReal _ (inv_nonneg.2 hKn)]
    have := h (d.unpt p - z) (d.unpt q - z)
    simp only [sub_add_cancel] at this
    show d'.1 (d.unpt p - z, d.unpt q - z) ≤ K⁻¹ * d.1 (d.unpt p, d.unpt q)
    rw [this, ← mul_assoc, inv_mul_cancel₀ hK.ne', one_mul]
  apply le_antisymm
  swap
  · have := hg.dimH_image_le (d.pt '' ((fun u => u + z) '' Y))
    have himg : (fun q : d.Space => (d'.pt (d.unpt q - z) : d'.Space)) ''
        (d.pt '' ((fun u => u + z) '' Y)) = d'.pt '' Y := by
      ext w
      simp only [mem_image]
      constructor
      · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
        exact ⟨y, hy, by simp [ContMetric.pt, ContMetric.unpt, id]; rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, by simp [ContMetric.pt, ContMetric.unpt, id]; rfl⟩
    rw [himg] at this
    exact this
  · have := hf.dimH_image_le (d'.pt '' Y)
    have himg : (fun p : d'.Space => (d.pt (d'.unpt p + z) : d.Space)) '' (d'.pt '' Y) =
        d.pt '' ((fun u => u + z) '' Y) := by
      ext w
      simp only [mem_image]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [himg] at this
    exact this

/-- the normalised translate `g(·+z) − g(·+z)_1(0)` -/
noncomputable def gz (z : ℂ) (g : DistC) : DistC :=
  addConst (affineComp 1 z g) (-(circleAvg (affineComp 1 z g) 1 0))

theorem isNormalized_gz {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {g : Ω → DistC}
    (hg : IsNormalizedWPGFF g P) (z : ℂ) : IsNormalizedWPGFF (fun ω => gz z (g ω)) P := by
  have h1 := hg.1.affineComp one_pos z
  have hcm : Measurable fun ω => circleAvg (affineComp 1 z (g ω)) 1 0 :=
    (measurable_circleAvg_left 1 0).comp h1.measurable
  refine ⟨h1.addConst hcm.neg, ?_⟩
  filter_upwards [CircleAvg.ae_circleAvg_addConst_one_zero h1] with ω hω
  simp only [gz]
  rw [hω]; ring

theorem affineComp_eq_addFun_gz (z : ℂ) (g : DistC) :
    affineComp 1 z g = addFun (gz z g) (ContinuousMap.const ℂ (circleAvg (affineComp 1 z g) 1 0)) := by
  have h0 : ofCont (0 : C(ℂ, ℝ)) = 0 := by ext φ; simp [ofCont]
  have hcancel : ofCont (ContinuousMap.const ℂ (-(circleAvg (affineComp 1 z g) 1 0))) +
      ofCont (ContinuousMap.const ℂ (circleAvg (affineComp 1 z g) 1 0)) = 0 := by
    rw [← ofCont_add', ← h0]
    congr 1
    ext x
    simp
  simp only [gz, addConst, addFun]
  calc affineComp 1 z g = affineComp 1 z g + (ofCont (ContinuousMap.const ℂ
        (-(circleAvg (affineComp 1 z g) 1 0))) +
        ofCont (ContinuousMap.const ℂ (circleAvg (affineComp 1 z g) 1 0))) := by
        rw [hcancel]; simp
    _ = _ := by abel


lemma addConst_zero' (h : DistC) : addConst h 0 = h := by
  have h0 : ofCont (0 : C(ℂ, ℝ)) = 0 := by ext φ; simp [ofCont]
  simp [addConst, addFun, h0]

/-- **Translation by `z` for the metric** (Axioms III, IV): a.s. `D_g(u+z,v+z) = e^{ξ c} D_{g_z}(u,v)` -/
theorem ae_translate {γ : ℝ} {D : DistC → ContMetric} (hD : IsStrongLQGMetric γ D)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {g : Ω → DistC}
    (hg : IsNormalizedWPGFF g P) (z : ℂ) :
    ∀ᵐ ω ∂P, ∃ K : ℝ, 0 < K ∧ ∀ u v : ℂ,
      (D (g ω)).1 (u + z, v + z) = K * (D (gz z (g ω))).1 (u, v) := by
  have hgp := isGFFPlusCont_of_isWholePlaneGFF' hg.1
  have hgz := isNormalized_gz hg z
  have hgzp := isGFFPlusCont_of_isWholePlaneGFF' hgz.1
  filter_upwards [hD.coord P g hgp 1 one_pos z, hD.length P _ hgzp, hD.weyl P _ hgzp] with ω hc hl hw
  refine ⟨Real.exp (xiGamma γ * circleAvg (affineComp 1 z (g ω)) 1 0), Real.exp_pos _, fun u v => ?_⟩
  have h1 := hc u v
  simp only [Complex.ofReal_one, one_mul, Real.log_one, mul_zero, addConst_zero'] at h1
  rw [h1]
  have h2 := hw (ContinuousMap.const ℂ (circleAvg (affineComp 1 z (g ω)) 1 0)) u v
  rw [weylScale_const_of_isLength hl, ← affineComp_eq_addFun_gz] at h2
  have h3 := (ENNReal.ofReal_eq_ofReal_iff
    (mul_nonneg (Real.exp_pos _).le (dist_nonneg (x := (D (gz z (g ω))).pt u)
      (y := (D (gz z (g ω))).pt v)))
    (dist_nonneg (x := (D (affineComp 1 z (g ω))).pt u) (y := (D (affineComp 1 z (g ω))).pt v))).1 h2
  exact h3.symm

end LQGMetricKPZ.Internal.WC
