import LQGMetricKPZ.Infrastructure.Energy.Limit
import LQGMetricKPZ.Infrastructure.Energy.Measurability

/-!
# The weak-limit lemma (G-A7)

`exists_event_weak_limit`: from first and second moment bounds `E ν_n = 1`, `E ν_n² ≤ M`,
`E energy_b(ν_n) ≤ M`, a Paley–Zygmund argument gives events `G_n` of probability
`≥ (8(M+1))⁻¹`; the event `G = limsup G_n` (measurable, positive probability) is the exported event.
On `G`, a subsequence of the normalised `ν_n` converges weakly (`Energy.Limit`) to a probability
measure charging `⋂ j, F j ω` fully with finite energy.
-/

open MeasureTheory ENNReal NNReal Filter Topology

namespace LQGMetricKPZ

lemma two_mul_le_mul_sq_add_inv (x : ℝ≥0∞) (t : ℝ≥0) (ht : 0 < t) :
    2 * x ≤ (t : ℝ≥0∞) * x ^ 2 + (t : ℝ≥0∞)⁻¹ := by
  rcases eq_or_ne x ⊤ with rfl | hx
  · simp [ht.ne']
  lift x to ℝ≥0 using hx
  have : 2 * x ≤ t * x ^ 2 + t⁻¹ := by
    have ht' : (0 : ℝ) < t := ht
    have : (2 * (x : ℝ)) ≤ t * x ^ 2 + (t : ℝ)⁻¹ := by
      rw [← sub_nonneg]
      have : (t : ℝ) * x ^ 2 + (t : ℝ)⁻¹ - 2 * x = ((t : ℝ) * x - 1) ^ 2 / t := by
        field_simp; ring
      rw [this]; positivity
    exact_mod_cast this
  have h2 : ((2 * x : ℝ≥0) : ℝ≥0∞) ≤ ((t * x ^ 2 + t⁻¹ : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast this
  simpa [ENNReal.coe_inv ht.ne'] using h2

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Paley–Zygmund** in the form used: `E X = 1`, `E X² ≤ M` give `P (1/2 < X) ≥ 1/(4M)`. -/
theorem paley_zygmund {X : Ω → ℝ≥0∞} (hX : Measurable X) (h1 : ∫⁻ ω, X ω ∂P = 1) {M : ℝ≥0}
    (hM : 0 < M) (h2 : ∫⁻ ω, X ω ^ 2 ∂P ≤ M) : ((4 : ℝ≥0∞) * M)⁻¹ ≤ P {ω | 1 / 2 < X ω} := by
  set A : Set Ω := {ω | 1 / 2 < X ω} with hA
  have hAm : MeasurableSet A := measurableSet_lt measurable_const hX
  set t : ℝ≥0 := (2 * M)⁻¹ with ht
  have ht0 : 0 < t := by positivity
  -- step 1: ∫ X ≤ 1/2 + ∫ X 1_A
  have s1 : (1 : ℝ≥0∞) ≤ 1 / 2 + ∫⁻ ω, A.indicator X ω ∂P := by
    calc (1 : ℝ≥0∞) = ∫⁻ ω, X ω ∂P := h1.symm
      _ ≤ ∫⁻ ω, (1 / 2 + A.indicator X ω) ∂P := by
          refine lintegral_mono fun ω => ?_
          by_cases hω : ω ∈ A
          · rw [Set.indicator_of_mem hω]; exact le_add_self
          · rw [Set.indicator_of_notMem hω]
            rw [add_zero]; exact not_lt.1 hω
      _ = 1 / 2 + ∫⁻ ω, A.indicator X ω ∂P := by
          rw [lintegral_add_left measurable_const, lintegral_const]; simp
  -- step 2: 2 ∫ X 1_A ≤ t M + t⁻¹ P A
  have s2 : 2 * ∫⁻ ω, A.indicator X ω ∂P ≤ (t : ℝ≥0∞) * M + (t : ℝ≥0∞)⁻¹ * P A := by
    rw [← lintegral_const_mul' _ _ (by simp)]
    calc ∫⁻ ω, 2 * A.indicator X ω ∂P
        ≤ ∫⁻ ω, ((t : ℝ≥0∞) * X ω ^ 2 + (t : ℝ≥0∞)⁻¹ * A.indicator 1 ω) ∂P := by
          refine lintegral_mono fun ω => ?_
          by_cases hω : ω ∈ A
          · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
            simpa using two_mul_le_mul_sq_add_inv (X ω) t ht0
          · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]; simp
      _ = (t : ℝ≥0∞) * ∫⁻ ω, X ω ^ 2 ∂P + (t : ℝ≥0∞)⁻¹ * P A := by
          rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (hX.pow_const 2),
            lintegral_const_mul _ (measurable_one.indicator hAm), lintegral_indicator_one hAm]
      _ ≤ _ := by gcongr
  have hM0 : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast hM.ne'
  have hMt : (M : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have h2M : ((2 : ℝ≥0∞) * M) ≠ 0 := mul_ne_zero two_ne_zero hM0
  have h2Mt : ((2 : ℝ≥0∞) * M) ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hMt
  have htE : (t : ℝ≥0∞) = ((2 : ℝ≥0∞) * M)⁻¹ := by
    rw [ht, ENNReal.coe_inv (by positivity)]; push_cast; rfl
  have htM : (t : ℝ≥0∞) * M = 1 / 2 := by
    rw [htE, ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_assoc,
      mul_comm (M : ℝ≥0∞)⁻¹, ENNReal.mul_inv_cancel hM0 hMt, mul_one, one_div]
  have htinv : (t : ℝ≥0∞)⁻¹ = 2 * M := by rw [htE, inv_inv]
  set I := ∫⁻ ω, A.indicator X ω ∂P with hI
  have s3 : (1 / 2 : ℝ≥0∞) ≤ I := by
    refine (ENNReal.add_le_add_iff_left (a := 1 / 2) (by simp)).1 ?_
    rw [ENNReal.add_halves 1]
    exact s1
  have s4 : (1 : ℝ≥0∞) ≤ 1 / 2 + (2 * M) * P A := by
    calc (1 : ℝ≥0∞) = 2 * (1 / 2) := by simp [ENNReal.mul_inv_cancel]
      _ ≤ 2 * I := by gcongr
      _ ≤ _ := by rw [htM, htinv] at s2; exact s2
  have s5 : (1 / 2 : ℝ≥0∞) ≤ (2 * M) * P A := by
    refine (ENNReal.add_le_add_iff_left (a := 1 / 2) (by simp)).1 ?_
    rw [ENNReal.add_halves 1]
    exact s4
  have s6 : ((2 : ℝ≥0∞) * M)⁻¹ * (1 / 2) ≤ P A :=
    (ENNReal.inv_mul_le_iff h2M h2Mt).2 s5
  calc ((4 : ℝ≥0∞) * M)⁻¹ = ((2 : ℝ≥0∞) * M)⁻¹ * (1 / 2) := by
        have : (4 : ℝ≥0∞) * M = (2 * M) * 2 := by
          rw [mul_comm, mul_assoc, mul_comm (M : ℝ≥0∞)]; ring
        rw [this, ENNReal.mul_inv (Or.inr (by norm_num)) (Or.inr (by norm_num)), one_div]
    _ ≤ P A := s6


lemma mul_inv_mul_inv {k : ℝ≥0∞} (h0 : k ≠ 0) (ht : k ≠ ⊤) (x : ℝ≥0∞) :
    k * (k * x)⁻¹ = x⁻¹ := by
  rw [ENNReal.mul_inv (Or.inl h0) (Or.inl ht), ← mul_assoc, ENNReal.mul_inv_cancel h0 ht,
    one_mul]

lemma energy_smul (b : ℝ) (c : ℝ≥0∞) (hc : c ≠ ⊤) (μ : Measure ℂ) [SFinite μ] :
    energy b (c • μ) = c * c * energy b μ := by
  unfold energy
  simp_rw [lintegral_smul_measure]
  simp only [smul_eq_mul]
  rw [lintegral_const_mul' _ _ hc, mul_assoc]

omit [IsProbabilityMeasure P] in
/-- Markov's inequality in the form `P {m s ≤ f} ≤ s⁻¹` when `∫⁻ f ≤ m`. -/
lemma meas_ge_le_inv {f : Ω → ℝ≥0∞} (hf : Measurable f) {m s : ℝ≥0} (hm : 0 < m) (hs : 0 < s)
    (h : ∫⁻ ω, f ω ∂P ≤ m) : P {ω | (m : ℝ≥0∞) * s ≤ f ω} ≤ (s : ℝ≥0∞)⁻¹ := by
  have hm0 : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast hm.ne'
  have hs0 : (s : ℝ≥0∞) ≠ 0 := by exact_mod_cast hs.ne'
  have hms : (m : ℝ≥0∞) * s ≠ 0 := mul_ne_zero hm0 hs0
  have hmst : (m : ℝ≥0∞) * s ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top
  refine (meas_ge_le_lintegral_div hf.aemeasurable hms hmst).trans ?_
  calc (∫⁻ ω, f ω ∂P) / ((m : ℝ≥0∞) * s) ≤ (m : ℝ≥0∞) / ((m : ℝ≥0∞) * s) := by gcongr
    _ = (s : ℝ≥0∞)⁻¹ := by
        rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hm0) (Or.inl ENNReal.coe_ne_top),
          mul_comm (m : ℝ≥0∞)⁻¹, ← mul_assoc, mul_comm (m : ℝ≥0∞), mul_assoc,
          ENNReal.mul_inv_cancel hm0 ENNReal.coe_ne_top, mul_one]


/-- **Weak-limit lemma** (G-A7, "the usual argument"; HMP Lemma 3.4 / GHM §3.4 steps 7-8).

`ν n ω` are random finite measures on `ℂ`, measurable in `ω` (for the Giry σ-algebra), supported in
the compact `K`, with `ν n ω` supported in the closed set `F j ω` (random closed sets) for `n ≥ j`, `E[ν n ℂ] = 1`,
`E[(ν n ℂ)²] ≤ M` and `E[energy b (ν n)] ≤ M`.  Then there is a measurable event `G` with
`P G ≥ (8 (M+1))⁻¹ > 0` such that for every `ω ∈ G` there is a probability measure `ν'` supported
on `K`, with `ν' (⋂ j, F j ω) = 1` and finite `b`-energy.  (`G` is `limsup_n {1/2 < ν n ℂ < 16(M+1),
energy b (ν n) < 16 (M+1)²}`.) -/
theorem exists_event_weak_limit {K : Set ℂ} (hK : IsCompact K) {F : ℕ → Ω → Set ℂ}
    (hF : ∀ j ω, IsClosed (F j ω)) {b : ℝ} (hb : 0 < b) {M : ℝ≥0}
    (ν : ℕ → Ω → Measure ℂ) (hfin : ∀ n ω, IsFiniteMeasure (ν n ω))
    (hmeas : ∀ n, Measurable (ν n)) (hsuppK : ∀ n ω, ν n ω Kᶜ = 0)
    (hsuppF : ∀ j n ω, j ≤ n → ν n ω (F j ω)ᶜ = 0)
    (hmean : ∀ n, ∫⁻ ω, ν n ω Set.univ ∂P = 1)
    (hsq : ∀ n, ∫⁻ ω, (ν n ω Set.univ) ^ 2 ∂P ≤ M)
    (hen : ∀ n, ∫⁻ ω, energy b (ν n ω) ∂P ≤ M) :
    ∃ G : Set Ω, MeasurableSet G ∧ ((8 : ℝ≥0∞) * ((M + 1 : ℝ≥0) : ℝ≥0∞))⁻¹ ≤ P G ∧
      ∀ ω ∈ G, ∃ π : Measure ℂ, IsProbabilityMeasure π ∧ π Kᶜ = 0 ∧ π (⋂ j, F j ω) = 1 ∧
        energy b π < ⊤ := by
  set M₁ : ℝ≥0 := M + 1 with hM₁
  have hM₁0 : 0 < M₁ := by positivity
  have hM₁0' : (M₁ : ℝ≥0∞) ≠ 0 := by exact_mod_cast hM₁0.ne'
  have hM₁t : (M₁ : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  set L : ℝ≥0 := 16 * M₁ with hL
  have hL0 : 0 < L := by positivity
  set X : ℕ → Ω → ℝ≥0∞ := fun n ω => ν n ω Set.univ with hXdef
  set En : ℕ → Ω → ℝ≥0∞ := fun n ω => energy b (ν n ω) with hEdef
  have hX : ∀ n, Measurable (X n) := fun n =>
    (Measure.measurable_coe MeasurableSet.univ).comp (hmeas n)
  have hE : ∀ n, Measurable (En n) := fun n => measurable_energy b (ν n) (hmeas n) (hfin n)
  let Gn : ℕ → Set Ω := fun n => {ω | 1 / 2 < X n ω ∧ X n ω < L ∧ En n ω < (M₁ : ℝ≥0∞) * L}
  have hGn : ∀ n, MeasurableSet (Gn n) := fun n =>
    (measurableSet_lt measurable_const (hX n)).inter
      ((measurableSet_lt (hX n) measurable_const).inter
        (measurableSet_lt (hE n) measurable_const))
  -- lower bound on `P (Gn n)`
  have hc4 : 4 * ((16 : ℝ≥0∞) * M₁)⁻¹ = ((4 : ℝ≥0∞) * M₁)⁻¹ := by
    have : (16 : ℝ≥0∞) * M₁ = 4 * (4 * M₁) := by rw [← mul_assoc]; norm_num
    rw [this]; exact mul_inv_mul_inv (by norm_num) (by norm_num) _
  have hc2 : 2 * ((16 : ℝ≥0∞) * M₁)⁻¹ = ((8 : ℝ≥0∞) * M₁)⁻¹ := by
    have : (16 : ℝ≥0∞) * M₁ = 2 * (8 * M₁) := by rw [← mul_assoc]; norm_num
    rw [this]; exact mul_inv_mul_inv (by norm_num) (by norm_num) _
  have hMM : ((M : ℝ≥0) : ℝ≥0∞) ≤ M₁ := by
    exact_mod_cast (le_add_of_nonneg_right zero_le_one : M ≤ M + 1)
  have hLc : (L : ℝ≥0∞) = 16 * M₁ := by simp [hL]
  have hGlow : ∀ n, ((8 : ℝ≥0∞) * M₁)⁻¹ ≤ P (Gn n) := by
    intro n
    have hpz := paley_zygmund (P := P) (hX n) (hmean n) hM₁0
      ((hsq n).trans hMM)
    have hB : P {ω | (1 : ℝ≥0∞) * L ≤ X n ω} ≤ (L : ℝ≥0∞)⁻¹ := by
      have := meas_ge_le_inv (P := P) (hX n) (m := 1) (s := L) one_pos hL0
        (by simpa using (hmean n).le)
      simpa using this
    have hC : P {ω | (M₁ : ℝ≥0∞) * L ≤ En n ω} ≤ (L : ℝ≥0∞)⁻¹ :=
      meas_ge_le_inv (P := P) (hE n) hM₁0 hL0
        ((hen n).trans hMM)
    have hsub : {ω | 1 / 2 < X n ω} ⊆ Gn n ∪ {ω | (1 : ℝ≥0∞) * L ≤ X n ω} ∪
        {ω | (M₁ : ℝ≥0∞) * L ≤ En n ω} := by
      intro ω hω
      by_cases h1 : (1 : ℝ≥0∞) * L ≤ X n ω
      · exact Or.inl (Or.inr h1)
      by_cases h2 : (M₁ : ℝ≥0∞) * L ≤ En n ω
      · exact Or.inr h2
      exact Or.inl (Or.inl ⟨hω, by simpa using not_le.1 h1, not_le.1 h2⟩)
    have h3 : ((4 : ℝ≥0∞) * M₁)⁻¹ ≤ P (Gn n) + (L : ℝ≥0∞)⁻¹ + (L : ℝ≥0∞)⁻¹ := by
      refine hpz.trans ((measure_mono hsub).trans ?_)
      calc _ ≤ P (Gn n ∪ {ω | (1 : ℝ≥0∞) * L ≤ X n ω}) + P {ω | (M₁ : ℝ≥0∞) * L ≤ En n ω} :=
            measure_union_le _ _
        _ ≤ (P (Gn n) + P {ω | (1 : ℝ≥0∞) * L ≤ X n ω}) + P {ω | (M₁ : ℝ≥0∞) * L ≤ En n ω} := by
            gcongr; exact measure_union_le _ _
        _ ≤ _ := by gcongr
    have hcL : ((L : ℝ≥0∞))⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by exact_mod_cast hL0.ne')
    have h4 : 2 * (L : ℝ≥0∞)⁻¹ + 2 * (L : ℝ≥0∞)⁻¹ ≤ P (Gn n) + 2 * (L : ℝ≥0∞)⁻¹ := by
      calc _ = 4 * (L : ℝ≥0∞)⁻¹ := by
            rw [← add_mul]; norm_num
        _ = ((4 : ℝ≥0∞) * M₁)⁻¹ := by rw [hLc, hc4]
        _ ≤ P (Gn n) + (L : ℝ≥0∞)⁻¹ + (L : ℝ≥0∞)⁻¹ := h3
        _ = _ := by rw [add_assoc, ← two_mul]
    have h5 := (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top (by norm_num) hcL)).1 h4
    rw [← hc2]; rwa [hLc] at h5
  -- the limsup event
  let T : ℕ → Set Ω := fun n => ⋃ m, ⋃ (_ : n ≤ m), Gn m
  have hTm : ∀ n, MeasurableSet (T n) := fun n =>
    MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ => hGn m
  have hTanti : Antitone T := fun n n' hnn' => by
    intro ω hω
    simp only [T, Set.mem_iUnion] at hω ⊢
    obtain ⟨m, hm, hω⟩ := hω
    exact ⟨m, hnn'.trans hm, hω⟩
  refine ⟨⋂ n, T n, MeasurableSet.iInter hTm, ?_, ?_⟩
  · have := tendsto_measure_iInter_atTop (μ := P) (fun n => (hTm n).nullMeasurableSet) hTanti
      ⟨0, measure_ne_top _ _⟩
    refine ge_of_tendsto' this fun n => ?_
    exact (hGlow n).trans (measure_mono fun ω hω => Set.mem_iUnion₂.2 ⟨n, le_rfl, hω⟩)
  · intro ω hω
    have hfreq : ∃ᶠ n in atTop, ω ∈ Gn n := by
      rw [Filter.frequently_atTop]
      intro n
      have := Set.mem_iInter.1 hω n
      simp only [T, Set.mem_iUnion] at this
      obtain ⟨m, hm, hω'⟩ := this
      exact ⟨m, hm, hω'⟩
    obtain ⟨φ, hφ, hφG⟩ := Filter.extraction_of_frequently_atTop hfreq
    have hmass : ∀ k, (1 / 2 : ℝ≥0∞) < X (φ k) ω ∧ X (φ k) ω < L := fun k => ⟨(hφG k).1, (hφG k).2.1⟩
    have hm0 : ∀ k, X (φ k) ω ≠ 0 := fun k =>
      (lt_of_le_of_lt zero_le (hmass k).1).ne'
    have hmt : ∀ k, X (φ k) ω ≠ ⊤ := fun k => ((hmass k).2.trans_le le_top).ne
    let μ : ℕ → Measure ℂ := fun k => (X (φ k) ω)⁻¹ • ν (φ k) ω
    have hμ : ∀ k, IsProbabilityMeasure (μ k) := fun k =>
      ⟨by simp only [μ, Measure.smul_apply, smul_eq_mul]
          exact ENNReal.inv_mul_cancel (hm0 k) (hmt k)⟩
    have hinv : ∀ k, (X (φ k) ω)⁻¹ ≤ 2 := fun k => by
      have := ENNReal.inv_lt_inv.2 (hmass k).1
      rw [one_div, inv_inv] at this
      exact this.le
    have hμE : ∀ k, energy b (μ k) ≤ 4 * ((M₁ : ℝ≥0∞) * L) := fun k => by
      have := hfin (φ k) ω
      simp only [μ]
      rw [energy_smul b _ (ENNReal.inv_ne_top.2 (hm0 k))]
      calc (X (φ k) ω)⁻¹ * (X (φ k) ω)⁻¹ * energy b (ν (φ k) ω)
          ≤ (2 * 2) * ((M₁ : ℝ≥0∞) * L) := by
            gcongr
            · exact hinv k
            · exact hinv k
            · exact (hφG k).2.2.le
        _ = 4 * ((M₁ : ℝ≥0∞) * L) := by norm_num
    have hμK : ∀ k, μ k Kᶜ = 0 := fun k => by
      simp [μ, hsuppK]
    have hμF : ∀ j, ∀ᶠ k in atTop, μ k (F j ω)ᶜ = 0 := fun j => by
      filter_upwards [eventually_ge_atTop j] with k hk
      simp [μ, hsuppF j (φ k) ω ((hk.trans (hφ.id_le k)))]
    obtain ⟨π, hπ, hπK, hπF, hπE⟩ :=
      exists_weakLimit_measure_energy hK (fun j => hF j ω) hb (E := 4 * ((M₁ : ℝ≥0∞) * L)) μ hμ hμK hμE hμF
    refine ⟨π, hπ, hπK, hπF, lt_of_le_of_lt hπE ?_⟩
    exact ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top (by simp) (by simp))

end LQGMetricKPZ