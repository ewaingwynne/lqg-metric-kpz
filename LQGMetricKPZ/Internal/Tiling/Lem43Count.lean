import LQGMetricKPZ.Internal.Tiling.Basic
import LQGMetricKPZ.Internal.Tiling.Count

/-!
# Lemma 4.3: the counted set and the reduction to a sum over scales

`largeTiles d m t` is the finite set of indices of squares `S ∈ ℛ_m` with `|S| > 2^{-tm}`
(`mem_largeTiles`).  `largeTiles_prob_le`: Markov's inequality reduces
`P[#largeTiles > T]` to `T⁻¹ ∑_{n < ⌈tm⌉} ∑_{S ∈ 𝒟_n} P[S ∈ ℛ_m]` (`lem:4.3#sum-scales`,
`lem:4.3#markov-count`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal

open LQGMetric MeasureTheory Set
open scoped ENNReal

open Classical in
/-- the squares `S ∈ ℛ_m` with `|S| > 2^{-tm}` (all of them lie in `𝒟_n` with `n < tm`) -/
noncomputable def largeTiles (d : ContMetric) (m : ℕ) (t : ℝ) : Finset DSq :=
  ((Finset.range ⌈t * m⌉₊).biUnion dyadicIdx).filter fun q => q ∈ tilingOf d m

lemma side_eq_rpow (q : DSq) : q.side = (2 : ℝ) ^ (-(q.n : ℝ)) := by
  unfold DSq.side
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]

lemma mem_largeTiles {d : ContMetric} {m : ℕ} {t : ℝ} {q : DSq} :
    q ∈ largeTiles d m t ↔ q ∈ tilingOf d m ∧ (2 : ℝ) ^ (-(t * m)) < q.side := by
  classical
  unfold largeTiles
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨⟨n, hn, hq⟩, h⟩
    refine ⟨h, ?_⟩
    have hq' := (mem_dyadicIdx.1 hq).1
    rw [side_eq_rpow, hq']
    refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_
    have := Nat.lt_ceil.1 hn
    linarith
  · rintro ⟨h, hlt⟩
    refine ⟨⟨q.n, ?_, mem_dyadicIdx.2 ⟨rfl, h.1⟩⟩, h⟩
    rw [side_eq_rpow] at hlt
    have := (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 hlt
    exact Nat.lt_ceil.2 (by linarith)

open Classical in
theorem largeTiles_prob_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (D : Ω → ContMetric)
    (m : ℕ) (t : ℝ) {T : ℝ} (hT : 0 < T) :
    P {ω | T < ((largeTiles (D ω) m t).card : ℝ)} ≤ (ENNReal.ofReal T)⁻¹ *
      ∑ n ∈ Finset.range ⌈t * m⌉₊, ∑ q ∈ dyadicIdx n, P {ω | q ∈ tilingOf (D ω) m} := by
  have h1 := measure_count_gt_le P ((Finset.range ⌈t * m⌉₊).biUnion dyadicIdx)
    (fun q => {ω | q ∈ tilingOf (D ω) m}) hT
  have hdisj : (↑(Finset.range ⌈t * m⌉₊) : Set ℕ).PairwiseDisjoint dyadicIdx := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro q hqa hqb
    exact hab ((mem_dyadicIdx.1 hqa).1.symm.trans (mem_dyadicIdx.1 hqb).1)
  rw [Finset.sum_biUnion hdisj] at h1
  refine le_trans (measure_mono fun ω (hω : T < _) => ?_) h1
  show T < _
  have e : largeTiles (D ω) m t = {i ∈ (Finset.range ⌈t * m⌉₊).biUnion dyadicIdx |
      ω ∈ {ω | i ∈ tilingOf (D ω) m}} := by
    ext q; simp [largeTiles]
  rw [e] at hω
  convert hω using 3

end LQGMetricKPZ.Internal
