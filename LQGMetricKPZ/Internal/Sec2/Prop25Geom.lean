import LQGMetricKPZ.Internal.Sec2.Lem26
import LQGMetricKPZ.Internal.Sec2.Lem22
import LQGMetricKPZ.Internal.Tiling.Geom43
import LQGMetricKPZ.Infrastructure.BallContent

/-!
# Proposition 2.5, geometry of the quantum balls

Deterministic facts used in the proof of Proposition 2.5 (tex:L880-L920):

* `exists_ball_cover_centres_metric`: covers by open balls with centres in the set (any metric
  space).
* `exists_lower_of_norm_ge`: for a length metric `d` and `R, ρ > 0` there is `m > 0` with
  `d(z, w) ≥ m` whenever `‖z‖ ≤ R` and `‖w - z‖ ≥ ρ` (small `d`-balls are Euclidean-small, uniformly
  on compacts; replaces the Hölder step of the paper, which is only used there for smallness).
* `lat_annulus_lower`: a lattice bound `LatBound` gives `d(u, w) ≥ n^{-τ} n^{-ξQ} e^{ξ H(1/n, z')}`
  for `u ∈ B̄_{3/(4n)}(z')` and `w ∉ B_{3/(2n)}(z')` (crossing of the annulus, S1 G7).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal

open LQGMetric LQGMetric.Blueprint Set Metric MeasureTheory Filter Topology
open scoped ENNReal

/-- Covers with balls centred in `Y`, in any metric space. -/
theorem exists_ball_cover_centres_metric {M : Type*} [MetricSpace M] {Y : Set M} (hY : Y.Nonempty)
    {x : ℝ} (hx : dimH Y < ENNReal.ofReal x) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (z : ℕ → M) (s : ℕ → ℝ), (∀ j, z j ∈ Y) ∧ (∀ j, 0 < s j) ∧
      Y ⊆ ⋃ j, Metric.ball (z j) (s j) ∧ ∑' j, ENNReal.ofReal (s j) ^ x < ε := by
  have : Nonempty M := ⟨hY.some⟩
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have hxpos : 0 < x := ENNReal.ofReal_pos.1 (lt_of_le_of_lt bot_le hx)
  have hμ : μH[x] Y = 0 := by
    have := hausdorffMeasure_of_dimH_lt (s := Y) (d := x.toNNReal) hx
    rwa [Real.coe_toNNReal x hxpos.le] at this
  have hbc : ballContent x Y = 0 := ballContent_eq_zero_of_hausdorffMeasure_eq_zero hxpos hμ
  have hK0 : (2 : ℝ≥0∞) ^ x ≠ 0 := (ENNReal.rpow_pos_of_nonneg (by norm_num) hxpos.le).ne'
  have hKT : (2 : ℝ≥0∞) ^ x ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hxpos.le (by norm_num)
  have hlt : ballContent x Y < ε / 2 ^ x := by
    rw [hbc]; exact ENNReal.div_pos hε.ne' hKT
  unfold ballContent at hlt
  simp only [iInf_lt_iff] at hlt
  obtain ⟨c, r, hr, hcov, hsum⟩ := hlt
  classical
  let z : ℕ → M := fun j =>
    if h : (Metric.ball (c j) (r j) ∩ Y).Nonempty then h.some else hY.some
  have hzY : ∀ j, z j ∈ Y := by
    intro j
    simp only [z]
    split_ifs with h
    · exact h.some_mem.2
    · exact hY.some_mem
  refine ⟨z, fun j => 2 * r j, hzY, fun j => by linarith [hr j], ?_, ?_⟩
  · intro y hy
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcov hy)
    refine Set.mem_iUnion.2 ⟨j, ?_⟩
    have hne : (Metric.ball (c j) (r j) ∩ Y).Nonempty := ⟨y, hj, hy⟩
    have hz : z j ∈ Metric.ball (c j) (r j) := by
      simp only [z, hne, ↓reduceDIte]; exact hne.some_mem.1
    rw [Metric.mem_ball] at hj hz ⊢
    calc dist y (z j) ≤ dist y (c j) + dist (c j) (z j) := dist_triangle _ _ _
      _ < r j + r j := by rw [dist_comm (c j) (z j)]; exact add_lt_add hj hz
      _ = 2 * r j := by ring
  · have e : ∀ j, ENNReal.ofReal (2 * r j) ^ x = 2 ^ x * ENNReal.ofReal (r j) ^ x := by
      intro j
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ hxpos.le]
      simp
    simp_rw [e]
    rw [ENNReal.tsum_mul_left]
    calc 2 ^ x * ∑' j, ENNReal.ofReal (r j) ^ x < 2 ^ x * (ε / 2 ^ x) :=
          (ENNReal.mul_lt_mul_iff_right hK0 hKT).2 hsum
      _ = ε := ENNReal.mul_div_cancel hK0 hKT

/-- Small `d`-balls are Euclidean-small, uniformly on compacts. -/
theorem exists_lower_of_norm_ge {d : ContMetric} (hd : d.IsLength) {R : ℝ} (hR : 0 ≤ R) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ m : ℝ, 0 < m ∧ ∀ z w : ℂ, ‖z‖ ≤ R → ρ ≤ ‖w - z‖ → m ≤ d.1 (z, w) := by
  set T : Set (ℂ × ℂ) := closedBall (0 : ℂ) R ×ˢ sphere (0 : ℂ) ρ with hT
  set f : ℂ × ℂ → ℝ := fun p => d.1 (p.1, p.1 + p.2) with hf
  have hfc : Continuous f := by
    have := d.1.continuous.comp (Continuous.prodMk (continuous_fst) (continuous_fst.add continuous_snd))
    exact this
  have hTc : IsCompact T := (isCompact_closedBall 0 R).prod (isCompact_sphere 0 ρ)
  have hTne : T.Nonempty := by
    refine ⟨(0, (ρ : ℂ)), by simpa using hR, ?_⟩
    simp [abs_of_pos hρ]
  obtain ⟨p, hpT, hpmin⟩ := hTc.exists_isMinOn hTne hfc.continuousOn
  have hpos : 0 < f p := by
    rcases lt_or_eq_of_le (d.nonneg p.1 (p.1 + p.2)) with h | h
    · exact h
    · exfalso
      have := d.2.eq_of_eq_zero _ _ h.symm
      have h0 : p.2 = 0 := by simpa using this
      have : ‖p.2‖ = ρ := by simpa using hpT.2
      rw [h0] at this; simp at this; linarith
  refine ⟨f p, hpos, fun z w hz hw => ?_⟩
  have hz' : ‖z‖ ≤ R := hz
  -- first hit of the sphere
  have h1 := setDistIn_le_edist hd (A := {z}) (z := z) (b := ρ) (c := 2 * ρ) (by linarith)
    (u := z) (w := w) rfl (by simpa using hρ) hw
  have h2 : ENNReal.ofReal (f p) ≤ DFGPS.setDistIn d {z} (sphere z ρ) (ball z (2 * ρ)) := by
    unfold DFGPS.setDistIn
    refine le_iInf₂ fun u hu => le_iInf₂ fun v hv => ?_
    rw [mem_singleton_iff.1 hu]
    have hv' : ‖v - z‖ = ρ := by simpa using hv
    have hq : f p ≤ d.1 (z, v) := by
      have := hpmin (a := (z, v - z)) ⟨by simpa using hz', by simpa using hv'⟩
      simpa [hf] using this
    refine le_trans (ENNReal.ofReal_le_ofReal hq) ?_
    rw [← ContMetric.edist_pt]
    exact MetricGeometry.edist_le_internalEDist _ _ _
  have h3 := h2.trans h1
  rw [ContMetric.edist_pt] at h3
  exact (ENNReal.ofReal_le_ofReal_iff (d.nonneg _ _)).1 h3

end LQGMetricKPZ.Internal
