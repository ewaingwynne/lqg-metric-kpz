import LQGMetricKPZ.Infrastructure.Frostman.Construct
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Frostman's lemma for compact sets: the limit measure

For a compact `K ⊆ ℂ` with `μH[d] K ≠ 0` we extract a weak cluster point `ν` of the finite-level
probability measures `nuN K d N` on the compact space `↥K` and show that it charges every small
ball of `ℂ` at most `4 * 2^{-n d} / ε₀`.
-/

namespace LQGMetricKPZ
namespace Frostman

open MeasureTheory Metric Filter Topology
open scoped NNReal ENNReal

lemma exists_finset_roots {K : Set ℂ} (hK : Bornology.IsBounded K) :
    ∃ R : Finset (ℤ × ℤ), ∀ z ∈ K, idx 0 z ∈ R := by
  obtain ⟨C, hC⟩ := hK.exists_norm_le
  refine ⟨Finset.Icc (-⌈C⌉) ⌈C⌉ ×ˢ Finset.Icc (-⌈C⌉) ⌈C⌉, fun z hz => ?_⟩
  have h1 := (Complex.abs_re_le_norm z).trans (hC z hz)
  have h2 := (Complex.abs_im_le_norm z).trans (hC z hz)
  have hc := Int.le_ceil C
  rw [abs_le] at h1 h2
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h2a, h2b⟩ := h2
  have f1 := Int.floor_le z.re
  have f2 := Int.floor_le z.im
  simp only [idx, pow_zero, one_mul, Finset.mem_product, Finset.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact Int.le_floor.2 (by push_cast; linarith)
  · exact_mod_cast (by linarith : ((⌊z.re⌋ : ℤ) : ℝ) ≤ (⌈C⌉ : ℝ))
  · exact Int.le_floor.2 (by push_cast; linarith)
  · exact_mod_cast (by linarith : ((⌊z.im⌋ : ℤ) : ℝ) ≤ (⌈C⌉ : ℝ))

lemma rootMass_eq_sum (K : Set ℂ) (d : ℝ) (N : ℕ) (R : Finset (ℤ × ℤ))
    (hR : ∀ z ∈ K, idx 0 z ∈ R) :
    rootMass K d N = ∑ j ∈ R, (lev (dwt d) N (hitB K d N) 0 j : ℝ≥0∞) := by
  unfold rootMass
  simp only [mass_zero]
  refine tsum_eq_sum fun j hj => ?_
  have : K ∩ dSq 0 j = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨hzK, hz⟩
    exact hj (by rw [← (mem_dSq.1 hz)]; exact hR z hzK)
  have h0 := lev_eq_zero_of_empty K d N N 0 (by omega) j this
  simp [h0]

lemma exists_eps_of_hausdorff_ne_zero {K : Set ℂ} {d : ℝ} (hd : 0 < d) (hK0 : μH[d] K ≠ 0) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ L : List (ℕ × (ℤ × ℤ)), Covered K L → ε ≤ listCost d L := by
  by_contra hcon
  push Not at hcon
  refine hK0 (hausdorffMeasure_eq_zero_of_covers hd fun ε hε => ?_)
  obtain ⟨L, hL, hlt⟩ := hcon ε hε
  exact ⟨L, hL, hlt⟩

/-- Weak limit of the finite-level measures on `↥K`. -/
theorem exists_limit_measure {K : Set ℂ} (hK : IsCompact K) {d : ℝ} (hd : 0 < d)
    (hK0 : μH[d] K ≠ 0) :
    ∃ (ε₀ : ℝ≥0) (_ : 0 < ε₀) (ν : ProbabilityMeasure K), ∀ (x : ℂ) (ρ : ℝ) (n : ℕ),
      2 * ρ ≤ (1 / 2 : ℝ) ^ n →
        (ν : Measure K) ((↑) ⁻¹' ball x ρ) ≤ 4 * ((dwt d n : ℝ≥0∞) / ε₀) := by
  obtain ⟨ε₀, hε₀, hcov⟩ := exists_eps_of_hausdorff_ne_zero hd hK0
  have hne : K.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact hK0 (by rw [h]; exact measure_empty)
  have : Nonempty K := hne.to_subtype
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  obtain ⟨R, hR⟩ := exists_finset_roots hK.isBounded
  have hroot : ∀ N, (ε₀ : ℝ≥0∞) ≤ rootMass K d N := by
    intro N
    rw [rootMass_eq_sum K d N R hR]
    obtain ⟨L, hL, hc⟩ := exists_cover_of_roots K d N R hR
    have := (hcov L hL).trans hc
    rw [← ENNReal.ofNNReal_finsetSum]
    exact_mod_cast this
  have hW0 : ∀ N, rootMass K d N ≠ 0 := fun N =>
    ne_of_gt (lt_of_lt_of_le (by exact_mod_cast hε₀) (hroot N))
  have hWtop : ∀ N, rootMass K d N ≠ ⊤ := fun N => by
    rw [rootMass_eq_sum K d N R hR, ← ENNReal.ofNNReal_finsetSum]; exact ENNReal.coe_ne_top
  let seq : ℕ → ProbabilityMeasure K := fun N =>
    ⟨nuN K d N, ⟨nuN_univ d N (hW0 N) (hWtop N)⟩⟩
  have hseq : ∀ N, (seq N : Measure K) = nuN K d N := fun N => rfl
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨ν, -, hν⟩ := isCompact_univ.ultrafilter_le_nhds (Ultrafilter.map seq 𝒰) (by simp)
  have hlim : Tendsto seq 𝒰 (𝓝 ν) := by
    have h2 : map seq (𝒰 : Filter ℕ) ≤ 𝓝 ν := by simpa using hν
    exact h2
  refine ⟨ε₀, hε₀, ν, fun x ρ n hρ => ?_⟩
  have hG : IsOpen (((↑) : K → ℂ) ⁻¹' ball x ρ) := isOpen_ball.preimage continuous_subtype_val
  calc (ν : Measure K) ((↑) ⁻¹' ball x ρ)
      ≤ (𝒰 : Filter ℕ).liminf fun N => (seq N : Measure K) ((↑) ⁻¹' ball x ρ) :=
        ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hG
    _ ≤ (𝒰 : Filter ℕ).liminf fun _ => 4 * ((dwt d n : ℝ≥0∞) / ε₀) := by
        refine liminf_le_liminf ?_
        filter_upwards [h𝒰 (eventually_ge_atTop n)] with N hN
        rw [hseq]
        refine (nuN_ball_le d hN x hρ).trans ?_
        gcongr
        exact hroot N
    _ = 4 * ((dwt d n : ℝ≥0∞) / ε₀) := liminf_const _

end Frostman

open MeasureTheory Metric ENNReal NNReal

/-- **Frostman's lemma, compact case.** A compact set `K ⊆ ℂ` with `μH[d] K ≠ 0` carries a
nonzero finite measure, concentrated on `K`, with `μ (closedBall x r) ≤ C * r ^ d` for all balls. -/
theorem frostman_compact {K : Set ℂ} (hK : IsCompact K) {d : ℝ} (hd : 0 < d)
    (hK0 : μH[d] K ≠ 0) :
    ∃ μ : Measure ℂ, IsFiniteMeasure μ ∧ μ Kᶜ = 0 ∧ μ K ≠ 0 ∧
      ∃ C : ℝ≥0, ∀ (x : ℂ) (r : ℝ), 0 < r → μ (closedBall x r) ≤ C * ENNReal.ofReal r ^ d := by
  obtain ⟨ε₀, hε₀, ν, hν⟩ := Frostman.exists_limit_measure hK hd hK0
  have hmap : ∀ A : Set ℂ, MeasurableSet A →
      (ν : Measure K).map Subtype.val A = (ν : Measure K) (Subtype.val ⁻¹' A) :=
    fun A hA => Measure.map_apply measurable_subtype_coe hA
  have huniv : (ν : Measure K).map Subtype.val Set.univ = 1 := by
    rw [hmap _ MeasurableSet.univ]; simp
  refine ⟨(ν : Measure K).map Subtype.val, ?_, ?_, ?_,
    4 * 8 ^ d * ε₀⁻¹ + 4 ^ d, ?_⟩
  · exact ⟨by rw [huniv]; exact ENNReal.one_lt_top⟩
  · rw [hmap _ hK.isClosed.measurableSet.compl]
    simp
  · rw [hmap _ hK.isClosed.measurableSet]
    simp
  · intro x r hr
    have hC : ((4 * 8 ^ d * ε₀⁻¹ + 4 ^ d : ℝ≥0) : ℝ≥0∞) =
        4 * 8 ^ d * (ε₀ : ℝ≥0∞)⁻¹ + 4 ^ d := by
      rw [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_inv hε₀.ne',
        ENNReal.coe_rpow_of_nonneg _ hd.le, ENNReal.coe_rpow_of_nonneg _ hd.le]
      norm_cast
    rw [hC]
    rcases le_or_gt r (1 / 4) with hr4 | hr4
    · obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one (x := 4 * r) (y := (1 / 2 : ℝ))
        (by positivity) (by linarith) (by norm_num) (by norm_num)
      rw [hmap _ isClosed_closedBall.measurableSet]
      have h1 : (ν : Measure K) (Subtype.val ⁻¹' closedBall x r) ≤
          (ν : Measure K) (Subtype.val ⁻¹' ball x (2 * r)) :=
        measure_mono (Set.preimage_mono (closedBall_subset_ball (by linarith)))
      refine h1.trans ((hν x (2 * r) n (by linarith)).trans ?_)
      have h2 : (Frostman.dwt d n : ℝ≥0∞) ≤ 8 ^ d * ENNReal.ofReal r ^ d := by
        have e1 : (Frostman.dwt d n : ℝ≥0∞) = ((2 : ℝ≥0)⁻¹ ^ n : ℝ≥0) ^ d := by
          rw [← ENNReal.coe_rpow_of_nonneg _ hd.le]; rfl
        have e2 : (((2 : ℝ≥0)⁻¹ ^ n : ℝ≥0) : ℝ≥0∞) ≤ 8 * ENNReal.ofReal r := by
          have : (((2 : ℝ≥0)⁻¹ ^ n : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
            rw [← ENNReal.ofReal_coe_nnreal]; congr 1; simp [one_div]
          rw [this]
          have hh : (1 / 2 : ℝ) ^ n ≤ 8 * r := by
            have : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2) ^ n / 2 := by ring
            linarith
          calc ENNReal.ofReal ((1 / 2 : ℝ) ^ n) ≤ ENNReal.ofReal (8 * r) :=
                ENNReal.ofReal_le_ofReal hh
            _ = 8 * ENNReal.ofReal r := by
                rw [ENNReal.ofReal_mul (by norm_num)]; simp
        rw [e1]
        calc (((2 : ℝ≥0)⁻¹ ^ n : ℝ≥0) : ℝ≥0∞) ^ d ≤ (8 * ENNReal.ofReal r) ^ d :=
              ENNReal.rpow_le_rpow e2 hd.le
          _ = 8 ^ d * ENNReal.ofReal r ^ d := ENNReal.mul_rpow_of_nonneg _ _ hd.le
      calc 4 * ((Frostman.dwt d n : ℝ≥0∞) / ε₀) ≤ 4 * ((8 ^ d * ENNReal.ofReal r ^ d) / ε₀) := by
            gcongr
        _ = 4 * 8 ^ d * (ε₀ : ℝ≥0∞)⁻¹ * ENNReal.ofReal r ^ d := by
            rw [div_eq_mul_inv]; ring
        _ ≤ _ := by gcongr; exact le_self_add
    · rw [hmap _ isClosed_closedBall.measurableSet]
      have h1 : (ν : Measure K) (Subtype.val ⁻¹' closedBall x r) ≤ 1 := prob_le_one
      refine h1.trans ?_
      have h2 : (1 : ℝ≥0∞) ≤ 4 * ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.one_le_ofReal.2 (by linarith)
      calc (1 : ℝ≥0∞) ≤ (4 * ENNReal.ofReal r) ^ d := ENNReal.one_le_rpow h2 hd
        _ = 4 ^ d * ENNReal.ofReal r ^ d := ENNReal.mul_rpow_of_nonneg _ _ hd.le
        _ ≤ _ := by gcongr; exact le_add_self

/-- Frostman's lemma for compact sets, stated with `d < dimH K`. -/
theorem frostman_compact_of_lt_dimH {K : Set ℂ} (hK : IsCompact K) {d : ℝ} (hd : 0 < d)
    (hlt : ENNReal.ofReal d < dimH K) :
    ∃ μ : Measure ℂ, IsFiniteMeasure μ ∧ μ Kᶜ = 0 ∧ μ K ≠ 0 ∧
      ∃ C : ℝ≥0, ∀ (x : ℂ) (r : ℝ), 0 < r → μ (closedBall x r) ≤ C * ENNReal.ofReal r ^ d := by
  refine frostman_compact hK hd ?_
  have h : ((d.toNNReal : ℝ≥0) : ℝ≥0∞) < dimH K := by rwa [← ENNReal.ofReal.eq_1]
  have := hausdorffMeasure_of_lt_dimH h
  rw [Real.coe_toNNReal d hd.le] at this
  rw [this]
  exact ENNReal.top_ne_zero

end LQGMetricKPZ
