import LQGMetric.Blueprint.DFGPSEstimates
import LQGMetric.Metric.InternalC
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Closed dyadic squares `𝒟_n` and the random collection `ℛ_m` (paper §4)

Paper §4 (tex:L1011–L1190, `source/paper.txt` L1105, L1279–L1286), audit `review/source-audit/S2.md`
§4.2.

* `DSq`: an index `(n, i, j)` of the **closed** dyadic square
  `[i 2⁻ⁿ,(i+1) 2⁻ⁿ] × [j 2⁻ⁿ,(j+1) 2⁻ⁿ]` (the base `gridSquare`).  Closed squares are used because
  the paper sums `sup_S D_h` over closed squares and the covering/side-length conventions of the
  paper (`|S|` = side length) are for closed squares (S2 §7, node `def:Dn`).  Squares are indexed
  by `DSq` rather than stored as `Set ℂ` so that the side length and the parent are functions of the
  index; `DSq.set` is injective on each level (`DSq.set_injOn`), so `dyadicSquares n : Set (Set ℂ)`
  has `4ⁿ` elements.
* `dyadicIdx n`: the `4ⁿ` indices of the squares of `𝒟_n` contained in `[0,1]²`.
* `nbhdFrontier A r = ∂B_r(A)` (frontier of the open `r`-neighbourhood), `boundaryDist d A r =
  d(A, ∂B_r(A))` (distance between sets for the continuous metric `d`, in `[0,∞]`).
* `tilingOf d m`: the collection `ℛ_m` (tex:L1176–L1186) for a continuous metric `d`, **as a set
  of indices**, not as a partition (S2 F2/AUTO-9: "tiling" is not used; only the covering
  property `tilingOf_covers` is).  `tiling D h m ω` is the random version.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGMetricKPZ.Internal

open LQGMetric LQGMetric.Blueprint Set Metric Complex
open scoped ENNReal

/-- Index `(n, i, j)` of the closed dyadic square `[i 2⁻ⁿ,(i+1) 2⁻ⁿ] × [j 2⁻ⁿ,(j+1) 2⁻ⁿ]`. -/
@[ext] structure DSq where
  n : ℕ
  i : ℤ
  j : ℤ
  deriving DecidableEq

namespace DSq

/-- the side length `|S| = 2⁻ⁿ` -/
noncomputable def side (q : DSq) : ℝ := (2⁻¹ : ℝ) ^ q.n

/-- the closed dyadic square -/
def set (q : DSq) : Set ℂ := gridSquare q.side (q.i, q.j)

/-- the dyadic parent `S'` (side `2|S|`, in the lattice `2|S|ℤ²`); for `n = 0` it is `[0,2]²`,
which is not contained in `[0,1]²` -/
def parentSet (q : DSq) : Set ℂ := gridSquare (2 * q.side) (q.i / 2, q.j / 2)

/-- `S ⊆ [0,1]²`: the index range of `𝒟_n` -/
def InUnit (q : DSq) : Prop := 0 ≤ q.i ∧ q.i < 2 ^ q.n ∧ 0 ≤ q.j ∧ q.j < 2 ^ q.n

lemma side_pos (q : DSq) : 0 < q.side := pow_pos (by norm_num) _

lemma side_le_one (q : DSq) : q.side ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

lemma mem_set {q : DSq} {x : ℂ} : x ∈ q.set ↔
    q.i * q.side ≤ x.re ∧ x.re ≤ (q.i + 1) * q.side ∧
      q.j * q.side ≤ x.im ∧ x.im ≤ (q.j + 1) * q.side := Iff.rfl

lemma mem_parentSet {q : DSq} {x : ℂ} : x ∈ q.parentSet ↔
    ((q.i / 2 : ℤ) : ℝ) * (2 * q.side) ≤ x.re ∧ x.re ≤ (((q.i / 2 : ℤ) : ℝ) + 1) * (2 * q.side) ∧
      ((q.j / 2 : ℤ) : ℝ) * (2 * q.side) ≤ x.im ∧
        x.im ≤ (((q.j / 2 : ℤ) : ℝ) + 1) * (2 * q.side) := Iff.rfl

lemma set_eq_reProdIm (q : DSq) : q.set =
    Icc ((q.i : ℝ) * q.side) ((q.i + 1) * q.side) ×ℂ
      Icc ((q.j : ℝ) * q.side) ((q.j + 1) * q.side) := by
  ext x
  simp only [mem_set, mem_reProdIm, mem_Icc]
  tauto

lemma parentSet_eq_reProdIm (q : DSq) : q.parentSet =
    Icc (((q.i / 2 : ℤ) : ℝ) * (2 * q.side)) ((((q.i / 2 : ℤ) : ℝ) + 1) * (2 * q.side)) ×ℂ
      Icc (((q.j / 2 : ℤ) : ℝ) * (2 * q.side)) ((((q.j / 2 : ℤ) : ℝ) + 1) * (2 * q.side)) := by
  ext x
  simp only [mem_parentSet, mem_reProdIm, mem_Icc]
  tauto

lemma isCompact_set (q : DSq) : IsCompact q.set := by
  rw [set_eq_reProdIm]; exact isCompact_Icc.reProdIm isCompact_Icc

lemma isCompact_parentSet (q : DSq) : IsCompact q.parentSet := by
  rw [parentSet_eq_reProdIm]; exact isCompact_Icc.reProdIm isCompact_Icc

/-- the real-valued floor-division fact `2 * (i / 2) ≤ i ≤ 2 * (i / 2) + 1` -/
lemma two_mul_ediv_le (i : ℤ) : 2 * (i / 2) ≤ i ∧ i ≤ 2 * (i / 2) + 1 := by omega

lemma set_subset_parentSet (q : DSq) : q.set ⊆ q.parentSet := by
  intro x hx
  rw [mem_set] at hx
  rw [mem_parentSet]
  obtain ⟨h1, h2⟩ := two_mul_ediv_le q.i
  obtain ⟨h3, h4⟩ := two_mul_ediv_le q.j
  have h1' : (2 : ℝ) * ((q.i / 2 : ℤ) : ℝ) ≤ q.i := by exact_mod_cast h1
  have h2' : (q.i : ℝ) ≤ 2 * ((q.i / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast h2
  have h3' : (2 : ℝ) * ((q.j / 2 : ℤ) : ℝ) ≤ q.j := by exact_mod_cast h3
  have h4' : (q.j : ℝ) ≤ 2 * ((q.j / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast h4
  have hs := q.side_pos
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]

/-- the centre of the dyadic square -/
noncomputable def center (q : DSq) : ℂ := ⟨(q.i + 1 / 2) * q.side, (q.j + 1 / 2) * q.side⟩

end DSq

/-- the unit square `[0,1]²` -/
def unitSq : Set ℂ := (DSq.mk 0 0 0).set

lemma mem_unitSq {x : ℂ} : x ∈ unitSq ↔ 0 ≤ x.re ∧ x.re ≤ 1 ∧ 0 ≤ x.im ∧ x.im ≤ 1 := by
  simp [unitSq, DSq.set, DSq.side, gridSquare]

lemma DSq.set_subset_unitSq {q : DSq} (hq : q.InUnit) : q.set ⊆ unitSq := by
  intro x hx
  rw [mem_unitSq]
  rw [DSq.mem_set] at hx
  obtain ⟨hi0, hi1, hj0, hj1⟩ := hq
  have hs : q.side * 2 ^ q.n = 1 := by
    unfold DSq.side
    rw [← mul_pow]; norm_num
  have hi0' : (0 : ℝ) ≤ q.i := by exact_mod_cast hi0
  have hj0' : (0 : ℝ) ≤ q.j := by exact_mod_cast hj0
  have hi1' : (q.i : ℝ) + 1 ≤ 2 ^ q.n := by exact_mod_cast hi1
  have hj1' : (q.j : ℝ) + 1 ≤ 2 ^ q.n := by exact_mod_cast hj1
  have hpos := q.side_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [hx.1]
  · nlinarith [hx.2.1]
  · nlinarith [hx.2.2.1]
  · nlinarith [hx.2.2.2]

/-- the `4ⁿ` indices of the dyadic squares of `𝒟_n` -/
def dyadicIdx (n : ℕ) : Finset DSq :=
  ((Finset.Ico (0 : ℤ) (2 ^ n)) ×ˢ (Finset.Ico (0 : ℤ) (2 ^ n))).image fun p => ⟨n, p.1, p.2⟩

lemma mem_dyadicIdx {n : ℕ} {q : DSq} : q ∈ dyadicIdx n ↔ q.n = n ∧ q.InUnit := by
  unfold dyadicIdx DSq.InUnit
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Ico, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
    exact ⟨rfl, h1, h2, h3, h4⟩
  · rintro ⟨rfl, h1, h2, h3, h4⟩
    exact ⟨q.i, q.j, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩

lemma card_dyadicIdx (n : ℕ) : (dyadicIdx n).card = 4 ^ n := by
  unfold dyadicIdx
  rw [Finset.card_image_of_injective _ (fun a b h => by
    simpa [Prod.ext_iff] using h)]
  rw [Finset.card_product, Int.card_Ico]
  have : ((2 : ℤ) ^ n - 0).toNat = 2 ^ n := by
    rw [sub_zero]; exact_mod_cast Int.toNat_natCast (2 ^ n)
  rw [this, ← mul_pow]; norm_num

/-- `𝒟_n`: the closed dyadic squares of side `2⁻ⁿ` contained in `[0,1]²` -/
def dyadicSquares (n : ℕ) : Set (Set ℂ) := DSq.set '' (dyadicIdx n : Set DSq)

/-- the squares of one level are determined by their index -/
lemma DSq.set_injOn (n : ℕ) : Set.InjOn DSq.set (dyadicIdx n : Set DSq) := by
  intro q hq q' hq' h
  rw [Finset.mem_coe, mem_dyadicIdx] at hq hq'
  have hn : q.n = q'.n := hq.1.trans hq'.1.symm
  have hs : q.side = q'.side := by unfold DSq.side; rw [hn]
  have hpos := q.side_pos
  have hmem : ∀ q q' : DSq, q.side = q'.side → q.set ⊆ q'.set → q.i = q'.i ∧ q.j = q'.j := by
    intro q q' hs hsub
    have hpos := q.side_pos
    have hx : (⟨q.i * q.side, q.j * q.side⟩ : ℂ) ∈ q.set := by
      rw [DSq.mem_set]; refine ⟨le_rfl, ?_, le_rfl, ?_⟩ <;> dsimp <;> nlinarith
    have hy : (⟨(q.i + 1) * q.side, (q.j + 1) * q.side⟩ : ℂ) ∈ q.set := by
      rw [DSq.mem_set]; refine ⟨?_, le_rfl, ?_, le_rfl⟩ <;> dsimp <;> nlinarith
    have h1 := hsub hx
    have h2 := hsub hy
    rw [DSq.mem_set] at h1 h2
    rw [← hs] at h1 h2
    dsimp at h1 h2
    have e1 : (q.i : ℝ) = q'.i := by
      have a1 : (q'.i : ℝ) * q.side ≤ q.i * q.side := h1.1
      have a2 : (q.i + 1 : ℝ) * q.side ≤ (q'.i + 1) * q.side := h2.2.1
      have b1 : (q'.i : ℝ) ≤ q.i := le_of_mul_le_mul_right a1 hpos
      have b2 : (q.i : ℝ) ≤ q'.i := by
        have := le_of_mul_le_mul_right a2 hpos; linarith
      exact le_antisymm b2 b1
    have e2 : (q.j : ℝ) = q'.j := by
      have a1 : (q'.j : ℝ) * q.side ≤ q.j * q.side := h1.2.2.1
      have a2 : (q.j + 1 : ℝ) * q.side ≤ (q'.j + 1) * q.side := h2.2.2.2
      have b1 : (q'.j : ℝ) ≤ q.j := le_of_mul_le_mul_right a1 hpos
      have b2 : (q.j : ℝ) ≤ q'.j := by
        have := le_of_mul_le_mul_right a2 hpos; linarith
      exact le_antisymm b2 b1
    exact ⟨by exact_mod_cast e1, by exact_mod_cast e2⟩
  obtain ⟨a, b⟩ := hmem q q' hs h.le
  exact DSq.ext hn a b

lemma ncard_dyadicSquares (n : ℕ) : (dyadicSquares n).ncard = 4 ^ n := by
  unfold dyadicSquares
  rw [Set.ncard, (DSq.set_injOn n).encard_image, ← Set.ncard, Set.ncard_coe_finset, card_dyadicIdx]

/-- every point of `[0,1]²` lies in a square of `𝒟_n` -/
lemma exists_mem_dyadicIdx {z : ℂ} (hz : z ∈ unitSq) (n : ℕ) :
    ∃ q ∈ dyadicIdx n, z ∈ q.set := by
  rw [mem_unitSq] at hz
  obtain ⟨h0, h1, h2, h3⟩ := hz
  set N : ℝ := 2 ^ n with hN
  have hNpos : 0 < N := by positivity
  have hNn : (1 : ℝ) ≤ N := one_le_pow₀ (by norm_num)
  let i : ℤ := min ⌊N * z.re⌋ (2 ^ n - 1)
  let j : ℤ := min ⌊N * z.im⌋ (2 ^ n - 1)
  have hs : (2⁻¹ : ℝ) ^ n * N = 1 := by rw [hN, ← mul_pow]; norm_num
  have hsN : (2⁻¹ : ℝ) ^ n = 1 / N := by
    field_simp; linarith
  refine ⟨⟨n, i, j⟩, ?_, ?_⟩
  · rw [mem_dyadicIdx]
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · show 0 ≤ min ⌊N * z.re⌋ (2 ^ n - 1)
      refine le_min (Int.floor_nonneg.2 (by positivity)) ?_
      have : (1 : ℤ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      omega
    · show min ⌊N * z.re⌋ (2 ^ n - 1) < 2 ^ n
      exact lt_of_le_of_lt (min_le_right _ _) (by omega)
    · show 0 ≤ min ⌊N * z.im⌋ (2 ^ n - 1)
      refine le_min (Int.floor_nonneg.2 (by positivity)) ?_
      have : (1 : ℤ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      omega
    · show min ⌊N * z.im⌋ (2 ^ n - 1) < 2 ^ n
      exact lt_of_le_of_lt (min_le_right _ _) (by omega)
  · rw [DSq.mem_set]
    have side_eq : (DSq.mk n i j).side = 1 / N := hsN
    show (i : ℝ) * (DSq.mk n i j).side ≤ z.re ∧ z.re ≤ (i + 1) * (DSq.mk n i j).side ∧
      (j : ℝ) * (DSq.mk n i j).side ≤ z.im ∧ z.im ≤ ((j : ℝ) + 1) * (DSq.mk n i j).side
    rw [side_eq]
    have key : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → ∀ k : ℤ, k = min ⌊N * y⌋ (2 ^ n - 1) →
        (k : ℝ) * (1 / N) ≤ y ∧ y ≤ ((k : ℝ) + 1) * (1 / N) := by
      intro y hy0 hy1 k hk
      have hN2 : (2 : ℝ) ^ n = N := hN.symm
      constructor
      · have : (k : ℝ) ≤ N * y := by
          calc (k : ℝ) ≤ ⌊N * y⌋ := by
                rw [hk]; exact_mod_cast min_le_left _ _
            _ ≤ N * y := Int.floor_le _
        rw [mul_one_div, div_le_iff₀ hNpos]; linarith
      · rw [mul_one_div, le_div_iff₀ hNpos]
        rcases min_choice ⌊N * y⌋ (2 ^ n - 1) with hc | hc
        · rw [hk, hc]
          have := Int.lt_floor_add_one (N * y)
          linarith
        · rw [hk, hc]
          push_cast
          rw [hN2]
          nlinarith
    obtain ⟨a1, a2⟩ := key z.re h0 h1 i rfl
    obtain ⟨b1, b2⟩ := key z.im h2 h3 j rfl
    exact ⟨a1, a2, b1, b2⟩

/-- `∂B_r(A)`: the frontier of the open Euclidean `r`-neighbourhood `B_r(A)` -/
def nbhdFrontier (A : Set ℂ) (r : ℝ) : Set ℂ := frontier (thickening r A)

/-- `D(A, ∂B_r(A))` -/
noncomputable def boundaryDist (d : ContMetric) (A : Set ℂ) (r : ℝ) : ℝ≥0∞ :=
  setDist d A (nbhdFrontier A r)

/-- **The random collection `ℛ_m`** (4.15) for a continuous metric `d`: the dyadic squares `S` of
`[0,1]²` with `d(S, ∂B_{|S|}(S)) ≤ 2⁻ᵐ` and `d(S', ∂B_{|S'|}(S')) > 2⁻ᵐ`.  A set of indices, not a
partition. -/
noncomputable def tilingOf (d : ContMetric) (m : ℕ) : Set DSq :=
  {q | q.InUnit ∧ boundaryDist d q.set q.side ≤ ENNReal.ofReal ((2⁻¹ : ℝ) ^ m) ∧
    ENNReal.ofReal ((2⁻¹ : ℝ) ^ m) < boundaryDist d q.parentSet (2 * q.side)}

/-- `ℛ_m` for the metric `D_h` of a field sample -/
noncomputable def tiling (D : DistC → ContMetric) {Ω : Type*} (h : Ω → DistC) (m : ℕ) (ω : Ω) :
    Set DSq :=
  tilingOf (D (h ω)) m

/-- the quantum diameter `sup_{u,v ∈ A} d(u,v)` (in `[0,∞]`) -/
noncomputable def qdiam (d : ContMetric) (A : Set ℂ) : ℝ≥0∞ :=
  ⨆ u ∈ A, ⨆ v ∈ A, ENNReal.ofReal (d.1 (u, v))

end LQGMetricKPZ.Internal
