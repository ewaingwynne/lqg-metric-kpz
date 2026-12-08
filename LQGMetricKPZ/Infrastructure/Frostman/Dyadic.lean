import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Half-open dyadic squares in `ℂ`

The half-open dyadic square of level `n` and index `k : ℤ × ℤ` is
`{z | ⌊2ⁿ Re z⌋ = k.1 ∧ ⌊2ⁿ Im z⌋ = k.2}`.  We record that the squares of a fixed level
partition `ℂ`, that the squares of level `n + 1` refine those of level `n` through the
parent map `par`, that a square of level `n` has diameter `< 2 · 2⁻ⁿ`, and that a small ball is
covered by four squares of a suitable level.  These are the geometric inputs for the
mass-distribution proof of Frostman's lemma.
-/

namespace LQGMetricKPZ
namespace Frostman

open Metric

/-- Index of the half-open dyadic square of level `n` containing `z`. -/
noncomputable def idx (n : ℕ) (z : ℂ) : ℤ × ℤ :=
  (⌊(2 : ℝ) ^ n * z.re⌋, ⌊(2 : ℝ) ^ n * z.im⌋)

/-- Parent index (square of the next coarser level). -/
def par (k : ℤ × ℤ) : ℤ × ℤ := (k.1 / 2, k.2 / 2)

/-- The half-open dyadic square of level `n` and index `k`. -/
def dSq (n : ℕ) (k : ℤ × ℤ) : Set ℂ := {z | idx n z = k}

lemma mem_dSq {n : ℕ} {k : ℤ × ℤ} {z : ℂ} : z ∈ dSq n k ↔ idx n z = k := Iff.rfl

lemma floor_two_mul_ediv_two (y : ℝ) : ⌊2 * y⌋ / 2 = ⌊y⌋ := by
  symm
  rw [Int.floor_eq_iff]
  have h1 := Int.floor_le (2 * y)
  have h2 := Int.lt_floor_add_one (2 * y)
  have h3 : (2 : ℤ) * (⌊2 * y⌋ / 2) ≤ ⌊2 * y⌋ := by omega
  have h4 : ⌊2 * y⌋ ≤ 2 * (⌊2 * y⌋ / 2) + 1 := by omega
  have h3' : (2 : ℝ) * ((⌊2 * y⌋ / 2 : ℤ) : ℝ) ≤ (⌊2 * y⌋ : ℝ) := by exact_mod_cast h3
  have h4' : (⌊2 * y⌋ : ℝ) ≤ 2 * ((⌊2 * y⌋ / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast h4
  constructor <;> linarith

lemma par_idx (n : ℕ) (z : ℂ) : par (idx (n + 1) z) = idx n z := by
  unfold par idx
  have e1 : (2 : ℝ) ^ (n + 1) * z.re = 2 * ((2 : ℝ) ^ n * z.re) := by ring
  have e2 : (2 : ℝ) ^ (n + 1) * z.im = 2 * ((2 : ℝ) ^ n * z.im) := by ring
  simp only [e1, e2, floor_two_mul_ediv_two]

lemma dSq_succ_subset {n : ℕ} {c : ℤ × ℤ} : dSq (n + 1) c ⊆ dSq n (par c) := by
  intro z hz
  rw [mem_dSq] at hz ⊢
  rw [← par_idx, hz]

lemma dSq_eq_iUnion (n : ℕ) (k : ℤ × ℤ) :
    dSq n k = ⋃ c ∈ {c : ℤ × ℤ | par c = k}, dSq (n + 1) c := by
  ext z
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, mem_dSq, exists_prop]
  constructor
  · intro h
    exact ⟨idx (n + 1) z, by rw [par_idx, h], rfl⟩
  · rintro ⟨c, hc, hz⟩
    rw [← par_idx, hz, hc]

/-- Two points of the same dyadic square of level `n` are at distance `< 2 * (1/2)^n`. -/
lemma dist_lt_of_mem_dSq {n : ℕ} {k : ℤ × ℤ} {z w : ℂ} (hz : z ∈ dSq n k) (hw : w ∈ dSq n k) :
    dist z w < 2 * (1 / 2 : ℝ) ^ n := by
  rw [mem_dSq] at hz hw
  have hre : ⌊(2 : ℝ) ^ n * z.re⌋ = ⌊(2 : ℝ) ^ n * w.re⌋ := by
    have := congrArg Prod.fst (hz.trans hw.symm); simpa [idx] using this
  have him : ⌊(2 : ℝ) ^ n * z.im⌋ = ⌊(2 : ℝ) ^ n * w.im⌋ := by
    have := congrArg Prod.snd (hz.trans hw.symm); simpa [idx] using this
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor hre
  have h2 := Int.abs_sub_lt_one_of_floor_eq_floor him
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have e : ((2 : ℝ) ^ n * z.re - (2 : ℝ) ^ n * w.re) = (2 : ℝ) ^ n * (z - w).re := by
    simp [Complex.sub_re]; ring
  have e' : ((2 : ℝ) ^ n * z.im - (2 : ℝ) ^ n * w.im) = (2 : ℝ) ^ n * (z - w).im := by
    simp [Complex.sub_im]; ring
  rw [e, abs_mul, abs_of_pos hp] at h1
  rw [e', abs_mul, abs_of_pos hp] at h2
  have hq : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  have h1' : |(z - w).re| < (1 / 2 : ℝ) ^ n := lt_of_mul_lt_mul_left (by linarith) hp.le
  have h2' : |(z - w).im| < (1 / 2 : ℝ) ^ n := lt_of_mul_lt_mul_left (by linarith) hp.le
  rw [dist_eq_norm]
  calc ‖z - w‖ ≤ |(z - w).re| + |(z - w).im| := Complex.norm_le_abs_re_add_abs_im _
    _ < 2 * (1 / 2 : ℝ) ^ n := by linarith

lemma ediam_dSq_le (n : ℕ) (k : ℤ × ℤ) :
    ediam (dSq n k) ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ n) := by
  refine Metric.ediam_le fun z hz w hw => ?_
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (dist_lt_of_mem_dSq hz hw).le

lemma floor_eq_or_succ {y t : ℝ} (hty : t < y) (hyt : y < t + 1) :
    ⌊y⌋ = ⌊t⌋ ∨ ⌊y⌋ = ⌊t⌋ + 1 := by
  have h1 : ⌊t⌋ ≤ ⌊y⌋ := Int.floor_mono hty.le
  have h2 : ⌊y⌋ < ⌊t⌋ + 2 := by
    rw [Int.floor_lt]; push_cast
    have := Int.lt_floor_add_one t
    linarith
  omega

/-- A ball of radius `ρ` is covered by four dyadic squares of level `n` if `2ρ ≤ 2⁻ⁿ`. -/
lemma ball_subset_four {x : ℂ} {ρ : ℝ} {n : ℕ} (hρ : 2 * ρ ≤ (1 / 2 : ℝ) ^ n) :
    ball x ρ ⊆ dSq n (⌊(2 : ℝ) ^ n * (x.re - ρ)⌋, ⌊(2 : ℝ) ^ n * (x.im - ρ)⌋) ∪
      dSq n (⌊(2 : ℝ) ^ n * (x.re - ρ)⌋ + 1, ⌊(2 : ℝ) ^ n * (x.im - ρ)⌋) ∪
      dSq n (⌊(2 : ℝ) ^ n * (x.re - ρ)⌋, ⌊(2 : ℝ) ^ n * (x.im - ρ)⌋ + 1) ∪
      dSq n (⌊(2 : ℝ) ^ n * (x.re - ρ)⌋ + 1, ⌊(2 : ℝ) ^ n * (x.im - ρ)⌋ + 1) := by
  intro z hz
  rw [mem_ball, dist_eq_norm] at hz
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have hq : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  have hρ' : (2 : ℝ) ^ n * (2 * ρ) ≤ 1 := by
    calc (2 : ℝ) ^ n * (2 * ρ) ≤ (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n := by gcongr
      _ = 1 := hq
  have hre := (Complex.abs_re_le_norm (z - x)).trans_lt hz
  have him := (Complex.abs_im_le_norm (z - x)).trans_lt hz
  rw [Complex.sub_re, abs_lt] at hre
  rw [Complex.sub_im, abs_lt] at him
  have h1 := floor_eq_or_succ (y := (2 : ℝ) ^ n * z.re) (t := (2 : ℝ) ^ n * (x.re - ρ))
    (by nlinarith) (by nlinarith)
  have h2 := floor_eq_or_succ (y := (2 : ℝ) ^ n * z.im) (t := (2 : ℝ) ^ n * (x.im - ρ))
    (by nlinarith) (by nlinarith)
  simp only [Set.mem_union, mem_dSq, idx, Prod.mk.injEq]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]

end Frostman
end LQGMetricKPZ
