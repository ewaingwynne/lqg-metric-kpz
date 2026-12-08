import LQGMetricKPZ.Infrastructure.Frostman.CoverNull
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# The finite-level measures

For `K ⊆ ℂ`, `d`, and a level `N`, `nuN K d N` is the finite measure on `↥K` obtained by putting the
mass `mass N k / rootMass` of every level-`N` square at a chosen point of `K` inside it.  Its mass
of every dyadic square of level `n ≤ N` is at most `2^{-n d} / rootMass`.
-/

namespace LQGMetricKPZ
namespace Frostman

open MeasureTheory Metric Filter Topology
open scoped NNReal ENNReal

lemma measurable_idx (n : ℕ) : Measurable (idx n) := by
  unfold idx
  exact ((Int.measurable_floor.comp (measurable_const.mul Complex.measurable_re)).prodMk
    (Int.measurable_floor.comp (measurable_const.mul Complex.measurable_im)))

lemma measurableSet_dSq (n : ℕ) (k : ℤ × ℤ) : MeasurableSet (dSq n k) :=
  (measurable_idx n) (measurableSet_singleton k)

lemma idx_iterate (n : ℕ) (z : ℂ) : ∀ e, idx n z = par^[e] (idx (n + e) z) := by
  intro e
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [Function.iterate_succ_apply, show n + (e + 1) = (n + e) + 1 from rfl, par_idx]
    exact ih

lemma lev_le_dwt {K : Set ℂ} {d : ℝ} {N n : ℕ} (hn : n ≤ N) (k : ℤ × ℤ) :
    lev (dwt d) N (hitB K d N) n k ≤ dwt d n := by
  rcases hn.lt_or_eq with h | rfl
  · exact lev_le_wt _ h k
  · rw [lev_top]; unfold hitB; split_ifs <;> simp

/-- Total mass at level `0`. -/
noncomputable def rootMass (K : Set ℂ) (d : ℝ) (N : ℕ) : ℝ≥0∞ :=
  ∑' j, (mass (dwt d) N (hitB K d N) 0 j : ℝ≥0∞)

section
variable (K : Set ℂ) [Nonempty K]

/-- A chosen point of `K` in the level-`N` square `k` (if there is one). -/
noncomputable def ptN (N : ℕ) (k : ℤ × ℤ) : K :=
  open scoped Classical in
  if h : (K ∩ dSq N k).Nonempty then ⟨h.choose, h.choose_spec.1⟩ else Classical.arbitrary K

/-- The finite-level measure on `↥K`. -/
noncomputable def nuN (d : ℝ) (N : ℕ) : Measure K :=
  Measure.sum fun k =>
    ((mass (dwt d) N (hitB K d N) N k : ℝ≥0∞) / rootMass K d N) • Measure.dirac (ptN K N k)

variable {K}

lemma idx_ptN {d : ℝ} {N : ℕ} {k : ℤ × ℤ} (hk : mass (dwt d) N (hitB K d N) N k ≠ 0) :
    idx N (ptN K N k : ℂ) = k := by
  have hle := mass_le_lev (wt := dwt d) (hitB K d N) N le_rfl k
  rw [lev_top] at hle
  by_cases h : (K ∩ dSq N k).Nonempty
  · simp only [ptN, h, ↓reduceDIte]
    exact h.choose_spec.2
  · exfalso
    apply hk
    have : hitB K d N k = 0 := by simp [hitB, h]
    rw [this] at hle
    exact le_antisymm hle zero_le

lemma nuN_apply (d : ℝ) (N : ℕ) {A : Set K} (hA : MeasurableSet A) :
    nuN K d N A = ∑' k, ((mass (dwt d) N (hitB K d N) N k : ℝ≥0∞) / rootMass K d N) *
      A.indicator 1 (ptN K N k) := by
  unfold nuN
  rw [Measure.sum_apply _ hA]
  refine tsum_congr fun k => ?_
  rw [Measure.smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul]

/-- The mass of a dyadic square of level `n ≤ N` under `nuN`. -/
lemma nuN_dSq_le (d : ℝ) {N n : ℕ} (hn : n ≤ N) (i : ℤ × ℤ) :
    nuN K d N ((↑) ⁻¹' dSq n i) ≤ (dwt d n : ℝ≥0∞) / rootMass K d N := by
  have hA : MeasurableSet (((↑) : K → ℂ) ⁻¹' dSq n i) :=
    (measurableSet_dSq n i).preimage measurable_subtype_coe
  rw [nuN_apply d N hA]
  have h1 : ∀ k, ((mass (dwt d) N (hitB K d N) N k : ℝ≥0∞) / rootMass K d N) *
      (((↑) : K → ℂ) ⁻¹' dSq n i).indicator 1 (ptN K N k) ≤
      (if par^[N - n] k = i then (mass (dwt d) N (hitB K d N) N k : ℝ≥0∞) else 0) *
        (rootMass K d N)⁻¹ := by
    intro k
    by_cases hk : mass (dwt d) N (hitB K d N) N k = 0
    · simp [hk]
    · have hi := idx_ptN hk
      have : (ptN K N k : ℂ) ∈ dSq n i ↔ par^[N - n] k = i := by
        rw [mem_dSq, idx_iterate n _ (N - n), Nat.add_sub_cancel' hn, hi]
      by_cases hpk : par^[N - n] k = i
      · have : (ptN K N k : ℂ) ∈ dSq n i := this.2 hpk
        simp [Set.indicator, this, hpk, div_eq_mul_inv]
      · simp [Set.indicator, hpk, this]
  calc _ ≤ ∑' k, (if par^[N - n] k = i then (mass (dwt d) N (hitB K d N) N k : ℝ≥0∞) else 0) *
        (rootMass K d N)⁻¹ := ENNReal.tsum_le_tsum h1
    _ = (∑' k, if par^[N - n] k = i then (mass (dwt d) N (hitB K d N) N k : ℝ≥0∞) else 0) *
        (rootMass K d N)⁻¹ := ENNReal.tsum_mul_right
    _ ≤ (mass (dwt d) N (hitB K d N) n i : ℝ≥0∞) * (rootMass K d N)⁻¹ := by
        gcongr
        have := tsum_desc_le (wt := dwt d) (N := N) (hitB K d N) (N - n) n (by omega) i
        rwa [Nat.add_sub_cancel' hn] at this
    _ ≤ (dwt d n : ℝ≥0∞) * (rootMass K d N)⁻¹ := by
        gcongr
        exact_mod_cast (mass_le_lev (wt := dwt d) (hitB K d N) n hn i).trans (lev_le_dwt hn i)
    _ = _ := (div_eq_mul_inv _ _).symm

lemma nuN_univ (d : ℝ) (N : ℕ) (h0 : rootMass K d N ≠ 0) (htop : rootMass K d N ≠ ⊤) :
    nuN K d N Set.univ = 1 := by
  rw [nuN_apply d N MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one, div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right, tsum_mass_eq (wt := dwt d) (hitB K d N) N le_rfl]
  exact ENNReal.mul_inv_cancel h0 htop

/-- Mass of a small ball under `nuN`: four dyadic squares suffice. -/
lemma nuN_ball_le (d : ℝ) {N n : ℕ} (hn : n ≤ N) (x : ℂ) {ρ : ℝ} (hρ : 2 * ρ ≤ (1 / 2 : ℝ) ^ n) :
    nuN K d N ((↑) ⁻¹' ball x ρ) ≤ 4 * ((dwt d n : ℝ≥0∞) / rootMass K d N) := by
  have hsub := Set.preimage_mono (f := ((↑) : K → ℂ)) (ball_subset_four (x := x) hρ)
  simp only [Set.preimage_union] at hsub
  refine (measure_mono hsub).trans ?_
  refine (measure_union_le _ _).trans ?_
  refine (add_le_add_left (measure_union_le _ _) _).trans ?_
  refine (add_le_add_left (add_le_add_left (measure_union_le _ _) _) _).trans ?_
  have := nuN_dSq_le (K := K) d hn
  calc _ ≤ _ := add_le_add (add_le_add (add_le_add (this _) (this _)) (this _)) (this _)
    _ = _ := by ring

end

end Frostman
end LQGMetricKPZ
