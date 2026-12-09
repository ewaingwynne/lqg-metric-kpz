import LQGMetricKPZ.Internal.Thick.NuMoments
import LQGMetricKPZ.Infrastructure.Energy.WeakLimit

/-!
# Packet T3a: positive probability of a perfect-point measure with finite energy (G-A6b + G-A7)

`exists_event_perfect_measure`: from the one-point lower bound and the kernel-form pair bound (for
`n ≥ N`), a Frostman probability measure `μ` on a compact `K ⊆ [0,1)²` with `c + b < d`, there is a
measurable event `G` of positive probability such that for every `ω ∈ G` there is a probability
measure `π` on `K`, carried by the perfect points `𝒫^α(H, K)(ω)`, with finite `b`-energy.

`G` is `limsup_n {1/2 < ν_n(ℂ) < L, I_b(ν_n) < M L}` for the measures `ν_n = perfNu …` (shifted by
`max N 1`); the implication on `G` is deterministic in `ω`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal

namespace LQGMetricKPZ

open Internal

variable {Ω : Type*} [MeasurableSpace Ω]

lemma iInter_perfFj_subset (H : ℝ → ℂ → Ω → ℝ) (α : ℝ) (K : Set ℂ) (n₀ : ℕ) (ω : Ω) :
    (⋂ j, perfFj H α K (j + n₀) ω) ⊆ perfectPts H α K ω := by
  intro x hx
  refine mem_iInter₂.2 fun k hk => ?_
  have h1 : x ∈ perfFj H α K (k + n₀) ω := mem_iInter.1 hx k
  refine closure_mono ?_ h1
  intro y hy
  simp only [mem_iUnion, mem_Ici] at hy ⊢
  obtain ⟨m, hm, z, hz, hyz⟩ := hy
  exact ⟨m, (Nat.le_add_right k n₀).trans hm, z, hz, hyz⟩

/-- **Positive probability of a measure on the perfect points with finite energy.** -/
theorem exists_event_perfect_measure {P : Measure Ω} [IsProbabilityMeasure P]
    {H : ℝ → ℂ → Ω → ℝ} {α : ℝ} {K : Set ℂ} (hKc : IsCompact K) (hK : K ⊆ perfUnitHalfOpen)
    {μ : Measure ℂ} [IsProbabilityMeasure μ] (hμK : μ Kᶜ = 0) {d : ℝ} {Cμ : ℝ≥0}
    (hμF : ∀ (x : ℂ) (r : ℝ), 0 < r → μ (closedBall x r) ≤ Cμ * ENNReal.ofReal r ^ d)
    {c b : ℝ} (hc : 0 < c) (hb : 0 < b) (hcb : c + b < d) {C : ℝ} (hC : 0 < C) {N : ℕ}
    (hEm : ∀ n z, MeasurableSet (perfEn H α n z))
    (hone : ∀ n ≥ N, ∀ z, ENNReal.ofReal (perfEps n ^ c) ≤ P (perfEn H α n z))
    (hpair : ∀ n ≥ N, ∀ z ∈ perfGrid n, ∀ w ∈ perfGrid n, ∀ x ∈ perfSqC n z, ∀ y ∈ perfSqC n w,
      P (perfEn H α n z ∩ perfEn H α n w) ≤
        ENNReal.ofReal C * (rieszKernel c (x - y) + 1) * (P (perfEn H α n z) * P (perfEn H α n w))) :
    ∃ G : Set Ω, MeasurableSet G ∧ 0 < P G ∧ ∀ ω ∈ G, ∃ π : Measure ℂ, IsProbabilityMeasure π ∧
      π Kᶜ = 0 ∧ π (perfectPts H α K ω) = 1 ∧ energy b π < ⊤ := by
  set n₀ : ℕ := max N 1 with hn₀
  have hNn : ∀ n, N ≤ n + n₀ := fun n => (le_max_left N 1).trans (Nat.le_add_left _ _)
  have hPne : ∀ n z, P (perfEn H α (n + n₀) z) ≠ 0 := by
    intro n z h0
    have := hone (n + n₀) (hNn n) z
    rw [h0] at this
    have hpos : 0 < ENNReal.ofReal (perfEps (n + n₀) ^ c) :=
      ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (perfEps_pos _) c)
    exact absurd (lt_of_lt_of_le hpos this) (lt_irrefl _)
  -- finiteness of the energies
  have e1 : energy c μ < ⊤ :=
    energy_lt_top_of_frostman hc.le (by linarith) hμF
  have e2 : energy (c + b) μ < ⊤ :=
    energy_lt_top_of_frostman (by linarith) hcb hμF
  have e3 : energy b μ < ⊤ :=
    energy_lt_top_of_frostman hb.le (by linarith) hμF
  set M₂ : ℝ≥0∞ := ENNReal.ofReal C * (energy c μ + 1) with hM₂
  set M₃ : ℝ≥0∞ := ENNReal.ofReal C * (energy (c + b) μ + energy b μ) with hM₃
  have hM₂t : M₂ ≠ ⊤ := (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.2 ⟨e1, ENNReal.one_lt_top⟩)).ne
  have hM₃t : M₃ ≠ ⊤ := (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.2 ⟨e2, e3⟩)).ne
  set M : ℝ≥0 := (max M₂ M₃).toNNReal with hM
  have hMt : max M₂ M₃ ≠ ⊤ := max_lt (lt_top_iff_ne_top.2 hM₂t) (lt_top_iff_ne_top.2 hM₃t) |>.ne
  have hM₂M : M₂ ≤ M := (le_max_left _ _).trans (ENNReal.coe_toNNReal hMt).ge
  have hM₃M : M₃ ≤ M := (le_max_right _ _).trans (ENNReal.coe_toNNReal hMt).ge
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  obtain ⟨G, hGm, hGP, hG⟩ := exists_event_weak_limit (P := P) (K := K) hKc
    (F := fun j ω => perfFj H α K (j + n₀) ω) (fun j ω => isClosed_perfFj H α K _ ω) hb
    (M := M) (fun n => perfNu H α P μ K (n + n₀))
    (fun n ω => isFiniteMeasure_perfNu (fun z => hPne n z) ω)
    (fun n => measurable_perfNu (hEm _))
    (fun n ω => perfNu_compl_eq_zero hKm hμK ω)
    (fun j n ω hjn => perfNu_compl_perfFj (hEm _) (by omega) ω)
    (fun n => lintegral_perfNu_univ (hEm _) (hPne n) hK hμK)
    (fun n => (perfNu_second_moment_le (hEm _) (hPne n)
      (fun z hz w hw x hx y hy => hpair _ (hNn n) z hz w hw x hx y hy)).trans hM₂M)
    (fun n => (perfNu_energy_le hb hc (hEm _) (hPne n)
      (fun z hz w hw x hx y hy => hpair _ (hNn n) z hz w hw x hx y hy)).trans hM₃M)
  refine ⟨G, hGm, lt_of_lt_of_le (ENNReal.inv_pos.2 (ENNReal.mul_ne_top (by simp) (by simp))) hGP,
    fun ω hω => ?_⟩
  obtain ⟨π, hπ, hπK, hπF, hπE⟩ := hG ω hω
  refine ⟨π, hπ, hπK, ?_, hπE⟩
  refine le_antisymm prob_le_one ?_
  rw [← hπF]
  exact measure_mono (iInter_perfFj_subset H α K n₀ ω)

end LQGMetricKPZ
