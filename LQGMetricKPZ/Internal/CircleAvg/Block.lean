import LQGMetricKPZ.Internal.CircleAvg.Band
import BrownianMotion.Continuity.KolmogorovChentsov

/-!
# Packet G1, step 3: one block of the band field

Application of the Kolmogorov--Chentsov moment inequality (`countable_kolmogorov_chentsov`, base
`BrownianMotion`) to the band field on a ball of radius `2` in `ℝ × ℝ × ℝ` (covering exponent `3`,
constant `512`): the expected Hölder functional is bounded by `blockK m β`, uniformly in the band `k`
and in the centre; almost surely the continuous version is `β`-Hölder on the ball with constant `L`
as soon as the supremum is at most `L^(2m)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Metric
open scoped ENNReal NNReal

noncomputable section

namespace LQGMetricKPZ.Internal

lemma closedBall_two_eq (x : P3) :
    (Metric.closedBall x 2 : Set P3) = Metric.closedEBall x (((2 : ℝ≥0) : ℝ≥0∞)) := by
  rw [Metric.closedEBall_coe]
  simp

/-- Closed balls of radius `2` in `ℝ³` have covering exponent `3` with constant `512`. -/
lemma hasCoveringExponent_closedBall (x : P3) :
    HasCoveringExponent (Metric.closedBall x 2 : Set P3) 512 3 := by
  have hdiam : Metric.ediam (Metric.closedBall x 2 : Set P3) ≤ 4 := by
    rw [closedBall_two_eq]
    refine Metric.ediam_closedEBall_le.trans ?_
    norm_num
  refine ⟨lt_of_le_of_lt hdiam (by norm_num), fun ε hε => ?_⟩
  have hε4 : (ε : ℝ≥0∞) ≤ 4 := hε.trans hdiam
  rw [closedBall_two_eq]
  refine (Metric.coveringNumber_closedEBall_le ε x 2).trans ?_
  have hfin : Module.finrank ℝ P3 = 3 := by simp
  rw [hfin]
  rcases eq_or_ne ε 0 with rfl | hε0
  · simp
  have hεpos : (0 : ℝ≥0∞) < ε := by positivity
  have h1 : (1 : ℝ≥0∞) ≤ 4 / ε := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hεpos.ne') (Or.inr (by norm_num)), one_mul]
    exact hε4
  have h2 : (2 * ((2 : ℝ≥0) : ℝ≥0∞) / ε + 1) ≤ 8 / ε := by
    calc (2 * ((2 : ℝ≥0) : ℝ≥0∞) / ε + 1) ≤ 4 / ε + 4 / ε := by
          gcongr
          · norm_num
      _ = 8 / ε := by
          rw [← ENNReal.add_div]; norm_num
  calc (2 * ((2 : ℝ≥0) : ℝ≥0∞) / ε + 1) ^ 3 ≤ (8 / ε) ^ 3 := by gcongr
    _ = 512 * (ε : ℝ≥0∞)⁻¹ ^ (3 : ℝ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, div_eq_mul_inv, mul_pow]
      norm_num

/-- The points of `ℝ³` with rational coordinates. -/
def ratPts : Set P3 :=
  Set.range (Prod.map (fun q : ℚ => (q : ℝ)) (Prod.map (fun q : ℚ => (q : ℝ)) (fun q : ℚ => (q : ℝ))))

lemma ratPts_countable : ratPts.Countable := Set.countable_range _

lemma dense_ratPts : Dense ratPts := by
  have h : DenseRange (fun q : ℚ => (q : ℝ)) := Rat.denseRange_cast
  exact h.prodMap (h.prodMap h)

lemma closedBall_subset_closure_ratPts (c : P3) :
    (Metric.closedBall c 2 : Set P3) ⊆ closure (ratPts ∩ Metric.closedBall c 2) := by
  have h1 : Metric.ball c 2 ⊆ closure (ratPts ∩ Metric.ball c 2) := by
    intro x hx
    have := Metric.isOpen_ball.closure_inter (s := ratPts) (t := Metric.ball c 2)
    exact this ⟨by rw [dense_ratPts.closure_eq]; trivial, hx⟩
  have h2 : closure (ratPts ∩ Metric.ball c 2) ⊆ closure (ratPts ∩ Metric.closedBall c 2) :=
    closure_mono (Set.inter_subset_inter_right _ Metric.ball_subset_closedBall)
  intro x hx
  rw [← closure_ball c (by norm_num : (2 : ℝ) ≠ 0)] at hx
  have := closure_mono h1 hx
  rw [closure_closure] at this
  exact h2 this

/-- Hölder bounds on a set pass to its closure, for continuous functions. -/
lemma holder_extend {f : P3 → ℝ} (hf : Continuous f) {S U : Set P3} (hSU : U ⊆ closure S)
    {L b : ℝ} (hb : 0 ≤ b)
    (h : ∀ s ∈ S, ∀ t ∈ S, |f s - f t| ≤ L * dist s t ^ b) :
    ∀ s ∈ U, ∀ t ∈ U, |f s - f t| ≤ L * dist s t ^ b := by
  have hcl : IsClosed {p : P3 × P3 | |f p.1 - f p.2| ≤ L * dist p.1 p.2 ^ b} := by
    refine isClosed_le (by fun_prop) ?_
    exact continuous_const.mul ((continuous_fst.dist continuous_snd).rpow_const fun _ => Or.inr hb)
  have hsub : S ×ˢ S ⊆ {p : P3 × P3 | |f p.1 - f p.2| ≤ L * dist p.1 p.2 ^ b} :=
    fun p hp => h p.1 hp.1 p.2 hp.2
  have := closure_minimal hsub hcl
  rw [closure_prod_eq] at this
  intro s hs t ht
  exact this (show (s, t) ∈ closure S ×ˢ closure S from ⟨hSU hs, hSU ht⟩)

open MeasureTheory ProbabilityTheory LQGMetric LQGMetric.DFGPS

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {h : Ω → DistC}
  {H : ℝ → ℂ → Ω → ℝ}

lemma continuous_bandR (k : ℕ) : Continuous (bandR k) := by
  unfold bandR; fun_prop

lemma continuous_bandZ (k : ℕ) : Continuous (bandZ k) := by
  have h2 : Continuous fun s : P3 =>
      (Complex.equivRealProdCLM.symm ((1 / 2 : ℝ) ^ k * s.2.1, (1 / 2 : ℝ) ^ k * s.2.2) : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop)
  exact h2

lemma continuous_bandProc (hH : IsCircleAvgVersion h P H) (k : ℕ) (ω : Ω) :
    Continuous fun s => bandProc H k s ω := by
  have hg : Continuous fun s : P3 => (bandR k s, bandZ k s) :=
    (continuous_bandR k).prodMk (continuous_bandZ k)
  have hc : Continuous fun s : P3 => H (bandR k s) (bandZ k s) ω :=
    (hH.cont ω).comp_continuous hg (fun s => ⟨bandR_pos k s, Set.mem_univ _⟩)
  exact hc.sub continuous_const

/-- The block supremum (the Kolmogorov--Chentsov Hölder functional of the band field on the ball of
radius `2` around `c`, over its rational points). -/
def blockSup (h : Ω → DistC) (k m : ℕ) (β : ℝ≥0) (c : P3) (ω : Ω) : ℝ≥0∞ :=
  ⨆ (s : (ratPts ∩ Metric.closedBall c 2 : Set P3)) (t : (ratPts ∩ Metric.closedBall c 2 : Set P3)),
    edist (bandProcY h k s ω) (bandProcY h k t ω) ^ ((2 * m : ℕ) : ℝ) /
      edist (s : P3) t ^ ((β : ℝ) * ((2 * m : ℕ) : ℝ))

/-- The uniform bound on the expectation of the block supremum. -/
def blockK (m : ℕ) (β : ℝ≥0) : ℝ≥0∞ :=
  (bandM m : ℝ≥0∞) * constL 512 3 ((2 * m : ℕ) : ℝ) (m : ℝ) (β : ℝ)

lemma lintegral_blockSup_le (hh : IsWholePlaneGFF h P) (k m : ℕ) (hm : 3 < m) {β : ℝ≥0}
    (hβ : 0 < β) (c : P3) :
    ∫⁻ ω, blockSup h k m β c ω ∂P ≤ blockK m β := by
  have : Countable (ratPts ∩ Metric.closedBall c 2 : Set P3) :=
    (ratPts_countable.mono Set.inter_subset_left).to_subtype
  have hm0 : 0 < m := by omega
  exact countable_kolmogorov_chentsov (hasCoveringExponent_closedBall c)
    (isKolmogorovProcess_bandProcY hh k m hm0).IsAEKolmogorovProcess (by norm_num)
    (by exact_mod_cast hm) hβ (ratPts ∩ Metric.closedBall c 2) Set.inter_subset_right

lemma blockK_lt_top {m : ℕ} (hm : 3 < m) {β : ℝ≥0}
    (hβlt : (β : ℝ) < ((m : ℝ) - 3) / ((2 * m : ℕ) : ℝ)) : blockK m β < ∞ := by
  have hm0 : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by
    have : 0 < m := by omega
    exact_mod_cast Nat.mul_pos two_pos this
  exact ENNReal.mul_lt_top (by simp) (constL_lt_top (by simp) (by norm_num) hm0
    (by exact_mod_cast hm) hβlt)

lemma abs_le_of_edist_le {a b : ℝ} {C β : ℝ≥0} {x y : P3}
    (h : edist a b ≤ (C : ℝ≥0∞) * edist x y ^ (β : ℝ)) :
    |a - b| ≤ C * dist x y ^ (β : ℝ) := by
  rw [edist_dist, edist_dist, Real.dist_eq,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg β.coe_nonneg, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul C.coe_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  exact h

lemma toNNReal_rpow_le {A : ℝ≥0∞} {L : ℝ≥0} {m : ℕ} (hm : 0 < m)
    (h : A ≤ (L : ℝ≥0∞) ^ (2 * m)) :
    (A ^ (((2 * m : ℕ) : ℝ))⁻¹).toNNReal ≤ L := by
  have hp : ((2 * m : ℕ) : ℝ) ≠ 0 := by
    have : 0 < 2 * m := by omega
    exact_mod_cast this.ne'
  refine (ENNReal.toNNReal_mono ENNReal.coe_ne_top ?_).trans_eq (ENNReal.toNNReal_coe L)
  calc A ^ (((2 * m : ℕ) : ℝ))⁻¹ ≤ ((L : ℝ≥0∞) ^ (2 * m)) ^ (((2 * m : ℕ) : ℝ))⁻¹ :=
        ENNReal.rpow_le_rpow h (by positivity)
    _ = L := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_inv_cancel₀ hp, ENNReal.rpow_one]

/-- Hölder bound for one block, from the finiteness of its supremum:
a.s. the supremum is finite, and whenever it is `≤ L^(2m)` the band field is `β`-Hölder with constant
`L` on the whole ball of radius `2` around `c` (centre-by-centre, with the continuous version). -/
theorem ae_block_holder (hh : IsWholePlaneGFF h P) (hH : IsCircleAvgVersion h P H) (k m : ℕ)
    (hm : 3 < m) {β : ℝ≥0} (hβ : 0 < β)
    (hβlt : (β : ℝ) < ((m : ℝ) - 3) / ((2 * m : ℕ) : ℝ)) (c : P3) :
    ∀ᵐ ω ∂P, blockSup h k m β c ω < ∞ ∧ ∀ L : ℝ≥0,
      blockSup h k m β c ω ≤ (L : ℝ≥0∞) ^ (2 * m) →
        ∀ s ∈ Metric.closedBall c 2, ∀ t ∈ Metric.closedBall c 2,
          |bandProc H k s ω - bandProc H k t ω| ≤ L * dist s t ^ (β : ℝ) := by
  have hm0 : 0 < m := by omega
  have hX := isKolmogorovProcess_bandProcY hh k m hm0
  have hcount : (ratPts : Set P3).Countable := ratPts_countable
  have hfin : ∀ᵐ ω ∂P, blockSup h k m β c ω < ∞ :=
    hX.ae_iSup_rpow_edist_div_lt_top (hasCoveringExponent_closedBall c) (by simp)
      (by norm_num) (by exact_mod_cast hm) hβ hβlt
      (hcount.mono Set.inter_subset_left) Set.inter_subset_right
  have hhold := ae_mem_holderSet (U := Metric.closedBall c 2) (β := β) (X := bandProcY h k)
    (hasCoveringExponent_closedBall c) hX (by simp) (by norm_num) (by exact_mod_cast hm) hβ hβlt
    hcount
  have hae : ∀ᵐ ω ∂P, ∀ s ∈ ratPts, bandProc H k s ω = bandProcY h k s ω :=
    (MeasureTheory.ae_ball_iff hcount).2 fun s _ => bandProc_ae_eq hH k s
  filter_upwards [hfin, hhold, hae] with ω hω1 hω2 hω3
  refine ⟨hω1, fun L hL => ?_⟩
  have hHol := holderOnWith_of_mem_holderSet (U := Metric.closedBall c 2) (X := bandProcY h k)
    (hasCoveringExponent_closedBall c) hX.p_pos hβ hω2
  have hCL := toNNReal_rpow_le hm0 hL
  have hS : ∀ s ∈ ratPts ∩ Metric.closedBall c 2, ∀ t ∈ ratPts ∩ Metric.closedBall c 2,
      |bandProc H k s ω - bandProc H k t ω| ≤ L * dist s t ^ (β : ℝ) := by
    intro s hs t ht
    have h1 := hHol (x := ⟨s, hs.1⟩) hs.2 (y := ⟨t, ht.1⟩) ht.2
    have h2 := abs_le_of_edist_le (a := bandProcY h k s ω) (b := bandProcY h k t ω)
      (x := s) (y := t) (C := L) (β := β) (h1.trans (by gcongr <;> first | exact hCL | exact le_rfl))
    rw [hω3 s hs.1, hω3 t ht.1]
    exact h2
  exact holder_extend (continuous_bandProc hH k ω) (closedBall_subset_closure_ratPts c)
    β.coe_nonneg hS

end LQGMetricKPZ.Internal
