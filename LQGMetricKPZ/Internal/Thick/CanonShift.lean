import LQGMetricKPZ.Internal.Thick.CanonField
import LQGMetricKPZ.Internal.Anchors.exists_circleAvgVersion
import LQGMetricKPZ.Frozen.Defs.ThickPts
import QuantumZipper.Proofs.LQG.ZeroOneCM
import LQGMetric.Field.CircleAvgCov

/-!
# Packet T3b: Cameron–Martin shifts of the canonical path space

For `i ∈ CIdx` the covariance function `j ↦ cov[cX h j, cX h i]` is the restriction of the function
`gfun i (ε, z) = -(⨍_{∂B(z,ε)} f_i - ⨍_{∂B(0,1)} f_i)`, `f_i = circLog_i - circLog_{(0,1)}`, which is
continuous on all of `ℝ × ℂ`.  Rational finite combinations `shp σ` of these shifts preserve
`CPath`, shift `canonH` by a function with a finite limit at radius `0`, hence do not change the
thick-point sets (`thickPts_congr_of_tendsto`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open LQGMetric

namespace LQGMetricKPZ.Internal

/-- thick points are unchanged by an additive perturbation with a finite limit at radius `0` -/
theorem thickPts_congr_of_tendsto {H H' c : ℝ → ℂ → ℝ}
    (hHH : ∀ ε : ℝ, 0 < ε → ∀ z, H ε z = H' ε z + c ε z)
    (hc : ∀ z, ∃ L, Tendsto (fun ε => c ε z) (𝓝[>] 0) (𝓝 L)) (α : ℝ) :
    LQGMetricKPZ.thickPts H α = LQGMetricKPZ.thickPts H' α := by
  have key : ∀ z, Tendsto (fun ε : ℝ => c ε z / Real.log ε⁻¹) (𝓝[>] 0) (𝓝 0) := by
    intro z
    obtain ⟨L, hL⟩ := hc z
    have h2 : Tendsto (fun ε : ℝ => Real.log ε⁻¹) (𝓝[>] 0) atTop := by
      have := tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
      exact this.congr fun ε => by simp [Real.log_inv]
    exact hL.div_atTop h2
  have hev : ∀ z, ∀ᶠ ε in 𝓝[>] (0 : ℝ), H ε z / Real.log ε⁻¹ =
      H' ε z / Real.log ε⁻¹ + c ε z / Real.log ε⁻¹ := by
    intro z
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [hHH ε hε z, add_div]
  ext z
  simp only [LQGMetricKPZ.thickPts, Set.mem_ofPred_eq]
  constructor
  · intro h
    have := h.sub (key z)
    rw [sub_zero] at this
    exact this.congr' ((hev z).mono fun ε he => by rw [he]; ring)
  · intro h
    have := h.add (key z)
    rw [add_zero] at this
    exact this.congr' ((hev z).mono fun ε he => he.symm)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}

/-- the log-potential difference attached to an index -/
def cF (i : CIdx) : C(ℂ, ℝ) :=
  CircleAvg.circLogDiff (r' := (cpt i).1) (s' := 1) (cpt_fst_pos i).ne' one_ne_zero (cpt i).2 0

/-- the covariance function attached to an index -/
def gfun (i : CIdx) (p : ℝ × ℂ) : ℝ :=
  -(Real.circleAverage (cF i) p.2 p.1 - Real.circleAverage (cF i) 0 1)

lemma continuous_gfun (i : CIdx) : Continuous (gfun i) := by
  unfold gfun
  exact ((continuous_circleAverage_radius_centre (cF i)).sub continuous_const).neg

lemma incCov_eq_circleAverage {z : ℂ} {r : ℝ} {w : ℂ} {s : ℝ} {z' : ℂ} {r' : ℝ} {w' : ℂ} {s' : ℝ}
    (hr' : r' ≠ 0) (hs' : s' ≠ 0) :
    CircleAvg.incCov z r w s z' r' w' s' =
      -(Real.circleAverage (CircleAvg.circLogDiff hr' hs' z' w') z r -
        Real.circleAverage (CircleAvg.circLogDiff hr' hs' z' w') w s) := by
  have hci : ∀ (c : ℂ) (ρ : ℝ) (a : ℂ) (t : ℝ), t ≠ 0 →
      CircleIntegrable (CircleAvg.circLog a t) c ρ := fun c ρ a t ht =>
    ((CircleAvg.continuous_circLog ht a).continuousOn).circleIntegrable'
  show _ = -(Real.circleAverage (fun x => CircleAvg.circLog z' r' x - CircleAvg.circLog w' s' x) z r -
    Real.circleAverage (fun x => CircleAvg.circLog z' r' x - CircleAvg.circLog w' s' x) w s)
  rw [Real.circleAverage_fun_sub (hci _ _ _ _ hr') (hci _ _ _ _ hs'),
    Real.circleAverage_fun_sub (hci _ _ _ _ hr') (hci _ _ _ _ hs')]
  simp only [CircleAvg.incCov, CircleAvg.circCov]
  ring

lemma covK_cX (hh : IsWholePlaneGFF h P) (j i : CIdx) :
    QuantumZipper.CameronMartin.covK (cX h) P j i = gfun i (cpt j) := by
  unfold QuantumZipper.CameronMartin.covK cX
  rw [CircleAvg.covariance_cInc hh (cpt_fst_pos j) one_pos (cpt_fst_pos i) one_pos]
  exact incCov_eq_circleAverage (cpt_fst_pos i).ne' one_ne_zero

/-- the combination function of a rational finitely supported coefficient family -/
def gsum (σ : CIdx →₀ ℚ) (p : ℝ × ℂ) : ℝ := σ.sum fun i q => (q : ℝ) * gfun i p

lemma continuous_gsum (σ : CIdx →₀ ℚ) : Continuous (gsum σ) := by
  unfold gsum Finsupp.sum
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_gfun i)

lemma gsum_add (σ τ : CIdx →₀ ℚ) (p : ℝ × ℂ) : gsum (σ + τ) p = gsum σ p + gsum τ p := by
  unfold gsum
  rw [Finsupp.sum_add_index']
  · intro i; simp
  · intro i a b; push_cast; ring

lemma gsum_single (i : CIdx) (q : ℚ) (p : ℝ × ℂ) : gsum (Finsupp.single i q) p = q * gfun i p := by
  unfold gsum
  rw [Finsupp.sum_single_index]; simp

/-- the shift path of a rational combination -/
def shp (σ : CIdx →₀ ℚ) : CIdx → ℝ := fun j => gsum σ (cpt j)

lemma shp_add (σ τ : CIdx →₀ ℚ) : shp (σ + τ) = shp σ + shp τ := by
  funext j; simp [shp, gsum_add]

lemma shp_single (hh : IsWholePlaneGFF h P) (i : CIdx) (q : ℚ) :
    shp (Finsupp.single i q) = (q : ℝ) • fun j => QuantumZipper.CameronMartin.covK (cX h) P j i := by
  funext j; simp [shp, gsum_single, covK_cX hh]

lemma cpath_shp (σ : CIdx →₀ ℚ) : CPath (shp σ) :=
  cpath_of_continuousOn (continuous_gsum σ).continuousOn

/-- shifting a continuous path -/
lemma canonH_sub_shp {x : CIdx → ℝ} (hx : CPath x) (σ : CIdx →₀ ℚ) :
    CPath (x - shp σ) ∧ ∀ ε : ℝ, 0 < ε → ∀ z : ℂ,
      canonH ε z (x - shp σ) = canonH ε z x - gsum σ (ε, z) := by
  have hc : ContinuousOn (fun p : ℝ × ℂ => canonH p.1 p.2 x - gsum σ p)
      ((Ioi (0 : ℝ)) ×ˢ (univ : Set ℂ)) :=
    (continuousOn_canonH x).sub (continuous_gsum σ).continuousOn
  exact canonH_of_continuousOn hc fun t => by
    simp [shp, canonH_cpt hx t]

lemma cpath_sub_shp_iff {x : CIdx → ℝ} (σ : CIdx →₀ ℚ) (hx : CPath (x - shp σ)) : CPath x := by
  have := hx.add (cpath_shp σ)
  simpa using this

/-- the thick points of a path and of its shift agree -/
lemma thickPts_canonH_sub_shp {x : CIdx → ℝ} (hx : CPath x) (σ : CIdx →₀ ℚ) (α : ℝ) :
    LQGMetricKPZ.thickPts (fun ε z => canonH ε z (x - shp σ)) α =
      LQGMetricKPZ.thickPts (fun ε z => canonH ε z x) α := by
  refine thickPts_congr_of_tendsto (c := fun ε z => - gsum σ (ε, z)) ?_ ?_ α
  · intro ε hε z
    rw [(canonH_sub_shp hx σ).2 ε hε z]; ring
  · intro z
    refine ⟨-gsum σ (0, z), ?_⟩
    have : Continuous fun ε : ℝ => -gsum σ (ε, z) :=
      (continuous_gsum σ |>.comp (continuous_id.prodMk continuous_const)).neg
    exact this.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

end LQGMetricKPZ.Internal
