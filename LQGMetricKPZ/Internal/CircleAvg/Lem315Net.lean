import LQGMetricKPZ.Internal.CircleAvg.Lem314

/-!
# Packet G2: GHM15 Lemma 3.15, net and deterministic part of the pair-free route

The lattice net `netPts`, the same-scale Gaussian tail (variance `≤ 8` at net pairs with
`‖z - w‖ ≤ 4 δ`), and the deterministic implication `dEvent_of_good`: on the modulus event
(exponent `β = 1/3`, net mesh `δ^(3/2)/2`) the two Gaussian estimates give the discrete-good event
`DEvent` with threshold `2 √(10 r) log δ⁻¹` (`ghm15:lem3.15#pairfree-split`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory LQGMetric LQGMetric.DFGPS Filter Topology
open scoped NNReal ENNReal

namespace LQGMetricKPZ.Internal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {h : Ω → DistC}
  {H : ℝ → ℂ → Ω → ℝ}

/-- **Same-scale tail** (`ghm15:lem3.15#pairfree-first-term`): for centres `z, w` with
`‖z - w‖ ≤ 4 δ` the increment `H δ w - H δ z` has variance `≤ 8`. -/
theorem circleAvg_sameScale_tail (hh : IsWholePlaneGFF h P) (hH : IsCircleAvgVersion h P H)
    {δ : ℝ} (hδ : 0 < δ) {z w : ℂ} (hzw : ‖w - z‖ ≤ 4 * δ) {ε : ℝ} (hε : 0 ≤ ε) :
    P {ω | ε ≤ |H δ w ω - H δ z ω|} ≤ ENNReal.ofReal (2 * Real.exp (-ε ^ 2 / (2 * 8))) := by
  obtain ⟨v, hv, hlaw⟩ := cInc_law hh hδ hδ w z
  have hv8 : (v : ℝ) ≤ 8 := by
    refine hv.trans ?_
    simp only [sub_self, abs_zero, zero_add, min_self]
    rw [mul_div_assoc', div_le_iff₀ hδ]
    nlinarith
  refine (lem314_tail_of_ae_eq (hH.sub_ae_eq hδ hδ w z)).trans ?_
  exact lem314_tail_of_map (CircleAvg.measurable_cInc hh δ w δ z).aemeasurable hlaw
    (by norm_num) hv8 hε

/-- The finite lattice net of mesh `s` with indices in `[-N, N]²`. -/
def netPts (s : ℝ) (N : ℕ) : Finset ℂ :=
  ((Finset.Icc (-(N : ℤ)) N) ×ˢ (Finset.Icc (-(N : ℤ)) N)).image
    fun p => (⟨s * p.1, s * p.2⟩ : ℂ)

lemma card_netPts_le (s : ℝ) (N : ℕ) : (netPts s N).card ≤ (2 * N + 1) ^ 2 := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Int.card_Icc]
  have : (↑N + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
  rw [this, sq]

lemma exists_netPt {s R : ℝ} (hs : 0 < s) {N : ℕ} (hN : R / s + 1 ≤ N) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ∃ z' ∈ netPts s N, ‖z - z'‖ ≤ 2 * s := by
  have key : ∀ x : ℝ, |x| ≤ R → (-(N : ℤ) ≤ ⌊x / s⌋ ∧ ⌊x / s⌋ ≤ N) ∧ |x - s * ⌊x / s⌋| ≤ s := by
    intro x hx
    have h1 := Int.floor_le (x / s)
    have h2 := Int.lt_floor_add_one (x / s)
    have hx' := abs_le.1 hx
    have e1 : x / s ≤ R / s := by gcongr; exact hx'.2
    have e2 : -(R / s) ≤ x / s := by
      rw [← neg_div]; gcongr; exact hx'.1
    have hRs : R / s + 1 ≤ N := hN
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have : (-(N : ℝ)) ≤ ⌊x / s⌋ := by linarith
      exact_mod_cast this
    · have : (⌊x / s⌋ : ℝ) ≤ N := by linarith
      exact_mod_cast this
    · have a1 : s * ⌊x / s⌋ ≤ x := by
        have := mul_le_mul_of_nonneg_left h1 hs.le
        rwa [mul_div_cancel₀ _ hs.ne'] at this
      have a2 : x < s * (⌊x / s⌋ + 1) := by
        have := mul_lt_mul_of_pos_left h2 hs
        rwa [mul_div_cancel₀ _ hs.ne'] at this
      rw [abs_le]; constructor <;> nlinarith
  obtain ⟨⟨a1, a2⟩, a3⟩ := key z.re ((Complex.abs_re_le_norm z).trans hz)
  obtain ⟨⟨b1, b2⟩, b3⟩ := key z.im ((Complex.abs_im_le_norm z).trans hz)
  refine ⟨⟨s * ⌊z.re / s⌋, s * ⌊z.im / s⌋⟩, ?_, ?_⟩
  · unfold netPts
    exact Finset.mem_image.2 ⟨(⌊z.re / s⌋, ⌊z.im / s⌋), Finset.mem_product.2
      ⟨Finset.mem_Icc.2 ⟨a1, a2⟩, Finset.mem_Icc.2 ⟨b1, b2⟩⟩, rfl⟩
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.sub_re, Complex.sub_im]
    linarith

/-- The discrete-good event of GHM15 (eqn-discrete-good), with threshold `2 √(10 r) log δ⁻¹`. -/
def DEvent (H : ℝ → ℂ → Ω → ℝ) (R r δ : ℝ) (ω : Ω) : Prop :=
  ∀ z w : ℂ, ‖z‖ ≤ R → ‖w‖ ≤ R → ‖z - w‖ ≤ 2 * δ →
    |H δ w ω - H (δ ^ (1 - r)) z ω| ≤ 2 * Real.sqrt (10 * r) * Real.log δ⁻¹

lemma rpow_three_halves_third {δ : ℝ} (hδ : 0 < δ) {d : ℝ} (hd0 : 0 ≤ d)
    (hd : d ≤ δ ^ (3 / 2 : ℝ)) : d ^ (1 / 3 : ℝ) ≤ Real.sqrt δ := by
  calc d ^ (1 / 3 : ℝ) ≤ (δ ^ (3 / 2 : ℝ)) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow hd0 hd (by norm_num)
    _ = Real.sqrt δ := by
      rw [← Real.rpow_mul hδ.le, Real.sqrt_eq_rpow]; norm_num

lemma modStep {R C : ℝ} {ω : Ω} (hC : 0 ≤ C) (hM : ModBound H R (1 / 3) C ω) {z z' : ℂ}
    (hz : ‖z‖ ≤ R) (hz' : ‖z'‖ ≤ R) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hd : ‖z - z'‖ ^ (1 / 3 : ℝ) ≤ Real.sqrt ε) :
    |H ε z ω - H ε z' ω| ≤ C := by
  have := modBound_iff.1 hM z z' hz hz' ε ε hε0 hε1 hε0 hε1
    (by rw [div_self hε0.ne']; constructor <;> norm_num)
  refine this.trans ?_
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε0
  rw [sub_self, abs_zero, add_zero, div_le_iff₀ hs]
  exact mul_le_mul_of_nonneg_left hd hC |>.trans (le_of_eq (by ring))

/-- Mesh of the net at scale `δ`. -/
def netMesh (δ : ℝ) : ℝ := δ ^ (3 / 2 : ℝ) / 2

lemma netMesh_pos {δ : ℝ} (hδ : 0 < δ) : 0 < netMesh δ := by
  unfold netMesh; positivity

lemma rpow_three_halves_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) : δ ^ (3 / 2 : ℝ) ≤ δ := by
  calc δ ^ (3 / 2 : ℝ) ≤ δ ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by norm_num)
    _ = δ := Real.rpow_one δ

lemma sqrt_le_sqrt_rpow {δ r : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hr : 0 < r) :
    Real.sqrt δ ≤ Real.sqrt (δ ^ (1 - r)) := by
  refine Real.sqrt_le_sqrt ?_
  calc δ = δ ^ (1 : ℝ) := (Real.rpow_one δ).symm
    _ ≤ δ ^ (1 - r) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by linarith)

/-- **Deterministic part of the pair-free route** (`ghm15:lem3.15#pairfree-split`,
`#pairfree-union`): on the modulus event, if the same-scale increments at near net pairs are
`< (1/2) a L` and the same-centre increments at net points are `< a L`, the discrete-good event
holds. -/
lemma dEvent_of_good {R r δ C : ℝ} {ω : Ω} {N : ℕ} (hr0 : 0 < r) (hr1 : r < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hC : 0 ≤ C)
    (hL : 4 * C ≤ Real.sqrt (10 * r) * Real.log δ⁻¹)
    (hM : ModBound H (R + 1) (1 / 3) C ω) (hN : R / netMesh δ + 1 ≤ N)
    (h1 : ∀ z' ∈ netPts (netMesh δ) N, ∀ w' ∈ netPts (netMesh δ) N, ‖w' - z'‖ ≤ 4 * δ →
      |H δ w' ω - H δ z' ω| < Real.sqrt (10 * r) * Real.log δ⁻¹ / 2)
    (h2 : ∀ z' ∈ netPts (netMesh δ) N,
      |H δ z' ω - H (δ ^ (1 - r)) z' ω| < Real.sqrt (10 * r) * Real.log δ⁻¹) :
    DEvent H R r δ ω := by
  intro z w hz hw hzw
  have hs := netMesh_pos hδ0
  have h32 := rpow_three_halves_le hδ0 hδ1
  have h32' : δ ^ (3 / 2 : ℝ) ≤ 1 := h32.trans hδ1.le
  have h2s : 2 * netMesh δ = δ ^ (3 / 2 : ℝ) := by unfold netMesh; ring
  obtain ⟨z', hz'N, hzz'⟩ := exists_netPt hs hN hz
  obtain ⟨w', hw'N, hww'⟩ := exists_netPt hs hN hw
  rw [h2s] at hzz' hww'
  have hz'R : ‖z'‖ ≤ R + 1 := by
    have : ‖z'‖ ≤ ‖z‖ + ‖z - z'‖ := by
      calc ‖z'‖ = ‖z - (z - z')‖ := by rw [sub_sub_cancel]
        _ ≤ ‖z‖ + ‖z - z'‖ := norm_sub_le _ _
    linarith
  have hw'R : ‖w'‖ ≤ R + 1 := by
    have : ‖w'‖ ≤ ‖w‖ + ‖w - w'‖ := by
      calc ‖w'‖ = ‖w - (w - w')‖ := by rw [sub_sub_cancel]
        _ ≤ ‖w‖ + ‖w - w'‖ := norm_sub_le _ _
    linarith
  have hzR : ‖z‖ ≤ R + 1 := by linarith
  have hwR : ‖w‖ ≤ R + 1 := by linarith
  have hww'4 : ‖w' - z'‖ ≤ 4 * δ := by
    calc ‖w' - z'‖ = ‖(w' - w) + (w - z) + (z - z')‖ := by congr 1; ring
      _ ≤ ‖w' - w‖ + ‖w - z‖ + ‖z - z'‖ := norm_add₃_le
      _ ≤ 4 * δ := by
        rw [norm_sub_rev w' w, norm_sub_rev w z]
        linarith
  have hδr0 : 0 < δ ^ (1 - r) := Real.rpow_pos_of_pos hδ0 _
  have hδr1 : δ ^ (1 - r) ≤ 1 := Real.rpow_le_one hδ0.le hδ1.le (by linarith)
  have hd1 : ‖w - w'‖ ^ (1 / 3 : ℝ) ≤ Real.sqrt δ :=
    rpow_three_halves_third hδ0 (norm_nonneg _) hww'
  have hd2 : ‖z - z'‖ ^ (1 / 3 : ℝ) ≤ Real.sqrt (δ ^ (1 - r)) :=
    (rpow_three_halves_third hδ0 (norm_nonneg _) hzz').trans (sqrt_le_sqrt_rpow hδ0 hδ1 hr0)
  have e1 := modStep hC hM hwR hw'R hδ0 hδ1.le hd1
  have e4 := modStep hC hM hzR hz'R hδr0 hδr1 hd2
  have e2 := h1 z' hz'N w' hw'N hww'4
  have e3 := h2 z' hz'N
  have : |H δ w ω - H (δ ^ (1 - r)) z ω| ≤
      |H δ w ω - H δ w' ω| + |H δ w' ω - H δ z' ω| + |H δ z' ω - H (δ ^ (1 - r)) z' ω| +
        |H (δ ^ (1 - r)) z' ω - H (δ ^ (1 - r)) z ω| := by
    have : H δ w ω - H (δ ^ (1 - r)) z ω = (H δ w ω - H δ w' ω) + (H δ w' ω - H δ z' ω) +
        (H δ z' ω - H (δ ^ (1 - r)) z' ω) + (H (δ ^ (1 - r)) z' ω - H (δ ^ (1 - r)) z ω) := by
      ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    gcongr
    refine (abs_add_le _ _).trans ?_
    gcongr
    exact abs_add_le _ _
  rw [abs_sub_comm (H (δ ^ (1 - r)) z' ω)] at this
  linarith

lemma exp_decay_eventually {c : ℝ} (hc : 0 < c) (K : ℝ) (hK : 0 < K) :
    ∃ L0 : ℝ, 1 ≤ L0 ∧ ∀ L : ℝ, L0 ≤ L → K * Real.exp (8 * L - c * L ^ 2) ≤ 1 := by
  set M : ℝ := max (Real.log K) 0 with hM
  refine ⟨max 1 ((8 + M) / c), le_max_left _ _, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL2 : (8 + M) / c ≤ L := (le_max_right _ _).trans hL
  have hM0 : 0 ≤ M := le_max_right _ _
  have hlogK : Real.log K ≤ M := le_max_left _ _
  have h3 : 8 + M ≤ c * L := by rwa [div_le_iff₀ hc, mul_comm] at hL2
  have h4 : 8 * L + M ≤ c * L ^ 2 := by nlinarith
  calc K * Real.exp (8 * L - c * L ^ 2) = Real.exp (Real.log K + (8 * L - c * L ^ 2)) := by
        rw [Real.exp_add, Real.exp_log hK]
    _ ≤ Real.exp 0 := Real.exp_le_exp.2 (by linarith)
    _ = 1 := Real.exp_zero

end LQGMetricKPZ.Internal
