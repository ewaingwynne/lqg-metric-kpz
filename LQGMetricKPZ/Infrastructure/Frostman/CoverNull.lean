import LQGMetricKPZ.Infrastructure.Frostman.Content
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-!
# Small dyadic covers force `μH[d] = 0`

If a set `K ⊆ ℂ` can be covered by finite families of half-open dyadic squares of arbitrarily
small total cost `∑ 2^{-m d}`, then `μH[d] K = 0` for `d > 0`.
-/

namespace LQGMetricKPZ
namespace Frostman

open MeasureTheory Metric Filter Topology
open scoped NNReal ENNReal

lemma ediam_dSq_le_coe (m : ℕ) (k : ℤ × ℤ) :
    ediam (dSq m k) ≤ ((2 * (2 : ℝ≥0)⁻¹ ^ m : ℝ≥0) : ℝ≥0∞) := by
  refine (ediam_dSq_le m k).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_coe_nnreal]
  congr 1
  simp [one_div]

lemma ediam_dSq_rpow_le {d : ℝ} (hd : 0 ≤ d) (m : ℕ) (k : ℤ × ℤ) :
    ediam (dSq m k) ^ d ≤ ((2 : ℝ≥0) ^ d * dwt d m : ℝ≥0) := by
  calc ediam (dSq m k) ^ d ≤ ((2 * (2 : ℝ≥0)⁻¹ ^ m : ℝ≥0) : ℝ≥0∞) ^ d :=
        ENNReal.rpow_le_rpow (ediam_dSq_le_coe m k) hd
    _ = ((2 * (2 : ℝ≥0)⁻¹ ^ m) ^ d : ℝ≥0) := (ENNReal.coe_rpow_of_nonneg _ hd).symm
    _ = _ := by rw [NNReal.mul_rpow]; rfl

lemma dwt_le_listCost (d : ℝ) {L : List (ℕ × (ℤ × ℤ))} {p : ℕ × (ℤ × ℤ)} (hp : p ∈ L) :
    dwt d p.1 ≤ listCost d L := by
  induction L with
  | nil => simp at hp
  | cons a L ih =>
    simp only [listCost, List.map_cons, List.sum_cons] at ih ⊢
    rcases List.mem_cons.1 hp with rfl | h
    · exact le_self_add
    · exact (ih h).trans le_add_self

lemma sum_ediam_le (d : ℝ) (hd : 0 ≤ d) (L : List (ℕ × (ℤ × ℤ))) :
    (L.map fun p => ediam (dSq p.1 p.2) ^ d).sum ≤ (((2 : ℝ≥0) ^ d * listCost d L : ℝ≥0) : ℝ≥0∞) := by
  induction L with
  | nil => simp [listCost_nil]
  | cons a L ih =>
    have : listCost d (a :: L) = dwt d a.1 + listCost d L := by simp [listCost]
    rw [List.map_cons, List.sum_cons, this, mul_add, ENNReal.coe_add]
    exact add_le_add (ediam_dSq_rpow_le hd a.1 a.2) ih

lemma tsum_getElem? {α : Type*} (F : Option α → ℝ≥0∞) (hF : F none = 0) (L : List α) :
    ∑' i : ℕ, F L[i]? = (L.map fun a => F (some a)).sum := by
  induction L with
  | nil => simp [hF]
  | cons a L ih =>
    rw [tsum_eq_zero_add' ENNReal.summable]
    simp [ih]

theorem hausdorffMeasure_eq_zero_of_covers {K : Set ℂ} {d : ℝ} (hd : 0 < d)
    (h : ∀ ε : ℝ≥0, 0 < ε → ∃ L : List (ℕ × (ℤ × ℤ)), Covered K L ∧ listCost d L < ε) :
    μH[d] K = 0 := by
  choose L hL hc using fun n : ℕ => h ((2 : ℝ≥0)⁻¹ ^ n) (by positivity)
  let g : Option (ℕ × (ℤ × ℤ)) → Set ℂ := fun o => o.elim ∅ fun p => dSq p.1 p.2
  let t : ∀ n : ℕ, ℕ → Set ℂ := fun n i => g (L n)[i]?
  let r : ℕ → ℝ≥0∞ := fun n => ((2 * ((2 : ℝ≥0)⁻¹ ^ n) ^ d⁻¹ : ℝ≥0) : ℝ≥0∞)
  have hlim : Tendsto (fun n : ℕ => (2 : ℝ≥0)⁻¹ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have hlim2 : Tendsto (fun n : ℕ => ((2 : ℝ≥0)⁻¹ ^ n) ^ d⁻¹) atTop (𝓝 0) := by
    have := ((NNReal.continuous_rpow_const (inv_nonneg.2 hd.le)).tendsto 0).comp hlim
    rw [NNReal.zero_rpow (inv_ne_zero hd.ne')] at this
    exact this
  have hr : Tendsto r atTop (𝓝 0) := by
    have := hlim2.const_mul (2 : ℝ≥0)
    rw [mul_zero] at this
    exact ENNReal.tendsto_coe.2 this
  have ht : ∀ᶠ n in atTop, ∀ i, ediam (t n i) ≤ r n := by
    refine Eventually.of_forall fun n i => ?_
    cases hi : (L n)[i]? with
    | none => simp [t, g, hi]
    | some p =>
      have hp : p ∈ L n := List.mem_of_getElem? hi
      have h1 : dwt d p.1 ≤ (2 : ℝ≥0)⁻¹ ^ n := (dwt_le_listCost d hp).trans (hc n).le
      have h2 : (2 : ℝ≥0)⁻¹ ^ p.1 ≤ ((2 : ℝ≥0)⁻¹ ^ n) ^ d⁻¹ :=
        (NNReal.le_rpow_inv_iff hd).2 h1
      simp only [t, g, hi, Option.elim]
      refine (ediam_dSq_le_coe p.1 p.2).trans ?_
      exact ENNReal.coe_le_coe.2 (by gcongr)
  have hst : ∀ᶠ n in atTop, K ⊆ ⋃ i, t n i := by
    refine Eventually.of_forall fun n z hz => ?_
    obtain ⟨p, hp, hzp⟩ := hL n z hz
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hp
    exact Set.mem_iUnion.2 ⟨i, by simpa [t, g, hi] using hzp⟩
  have hbound : ∀ n, ∑' i, ediam (t n i) ^ d ≤ (((2 : ℝ≥0) ^ d * (2 : ℝ≥0)⁻¹ ^ n : ℝ≥0) : ℝ≥0∞) := by
    intro n
    have h0 : ediam (g none) ^ d = 0 := by simp [g, hd]
    have := tsum_getElem? (fun o => ediam (g o) ^ d) h0 (L n)
    simp only [t]
    rw [this]
    refine (sum_ediam_le d hd.le (L n)).trans ?_
    exact ENNReal.coe_le_coe.2 (by gcongr; exact (hc n).le)
  have hlim3 : Tendsto (fun n : ℕ => (((2 : ℝ≥0) ^ d * (2 : ℝ≥0)⁻¹ ^ n : ℝ≥0) : ℝ≥0∞)) atTop
      (𝓝 0) := by
    have := hlim.const_mul ((2 : ℝ≥0) ^ d)
    rw [mul_zero] at this
    exact ENNReal.tendsto_coe.2 this
  refine le_antisymm ?_ zero_le
  calc μH[d] K ≤ liminf (fun n => ∑' i, ediam (t n i) ^ d) atTop :=
        Measure.hausdorffMeasure_le_liminf_tsum d K r hr t ht hst
    _ ≤ liminf (fun n : ℕ => (((2 : ℝ≥0) ^ d * (2 : ℝ≥0)⁻¹ ^ n : ℝ≥0) : ℝ≥0∞)) atTop :=
        liminf_le_liminf (Eventually.of_forall hbound)
    _ = 0 := hlim3.liminf_eq

end Frostman
end LQGMetricKPZ
