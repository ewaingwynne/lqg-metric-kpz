import LQGMetricKPZ.Internal.Thick.BMPiece

/-!
# Packet T1: small-ball positivity for Brownian motion

`CtsBM.small_ball_pos`: `P(sup_{[0,1]} |B| ≤ r) > 0` for every `r > 0`.  Chaining of `N` independent
pieces (`CtsBM.piece_lower`, independence of the blocks by zero covariance) with the deterministic
assembly `ball_of_pieces`.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
namespace LQGMetricKPZ.Internal
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

lemma exists_piece_index (N : ℕ) (hN : 0 < N) (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ N) :
    ∃ k : ℕ, k < N ∧ (k : ℝ) ≤ x ∧ x ≤ k + 1 := by
  by_cases h : ⌊x⌋₊ < N
  · exact ⟨⌊x⌋₊, h, Nat.floor_le h0, (Nat.lt_floor_add_one x).le⟩
  · refine ⟨N - 1, by omega, ?_, ?_⟩
    · have : (N : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast not_lt.1 h
      have := Nat.floor_le h0
      have hN1 : ((N - 1 : ℕ) : ℝ) = N - 1 := by
        rw [Nat.cast_sub hN]; simp
      rw [hN1]; linarith
    · have hN1 : ((N - 1 : ℕ) : ℝ) = N - 1 := by
        rw [Nat.cast_sub hN]; simp
      rw [hN1]; linarith

/-- Deterministic assembly: bounded pieces with bounded endpoints give a bounded path. -/
lemma ball_of_pieces (b : ℝ≥0 → ℝ) (N : ℕ) (hN : 0 < N) (a ρ r : ℝ) (hr : N * ρ + a ≤ r)
    (ha : 0 ≤ a) (hρ : 0 ≤ ρ) (hb0 : b 0 = 0)
    (hpiece : ∀ k : ℕ, k < N →
      (∀ q : ℚ, 0 ≤ q → q ≤ 1 / (N : ℚ) →
        |b ((k : ℝ≥0) * (((1 / (N : ℚ) : ℚ) : ℝ).toNNReal) + ((q : ℝ).toNNReal)) -
          b ((k : ℝ≥0) * (((1 / (N : ℚ) : ℚ) : ℝ).toNNReal))| ≤ a) ∧
      |b ((k : ℝ≥0) * (((1 / (N : ℚ) : ℚ) : ℝ).toNNReal) + (((1 / (N : ℚ) : ℚ) : ℝ).toNNReal)) -
          b ((k : ℝ≥0) * (((1 / (N : ℚ) : ℚ) : ℝ).toNNReal))| ≤ ρ) :
    ∀ q : ℚ, 0 ≤ q → q ≤ 1 → |b (q : ℝ).toNNReal| ≤ r := by
  set δ' : ℝ≥0 := (((1 / (N : ℚ) : ℚ) : ℝ).toNNReal) with hδ'
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hδr : (δ' : ℝ) = 1 / N := by
    rw [hδ', Real.coe_toNNReal _ (by push_cast; positivity)]; push_cast; rfl
  have tel : ∀ j : ℕ, j ≤ N → |b ((j : ℝ≥0) * δ')| ≤ j * ρ := by
    intro j
    induction j with
    | zero => intro _; simp [hb0]
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := (hpiece j (by omega)).2
      have e : ((j + 1 : ℕ) : ℝ≥0) * δ' = (j : ℝ≥0) * δ' + δ' := by push_cast; ring
      rw [e]
      calc |b ((j : ℝ≥0) * δ' + δ')| = |(b ((j : ℝ≥0) * δ' + δ') - b ((j : ℝ≥0) * δ')) +
            b ((j : ℝ≥0) * δ')| := by ring_nf
        _ ≤ ρ + j * ρ := (abs_add_le _ _).trans (add_le_add h2 h1)
        _ = ((j + 1 : ℕ) : ℝ) * ρ := by push_cast; ring
  intro q hq0 hq1
  obtain ⟨k, hkN, hk1, hk2⟩ := exists_piece_index N hN ((q : ℝ) * N) (by positivity)
    (by have : (q : ℝ) ≤ 1 := by exact_mod_cast hq1
        nlinarith)
  set q' : ℚ := q - k * (1 / (N : ℚ)) with hq'
  have hq'R : ((q' : ℚ) : ℝ) = (q : ℝ) - k / N := by
    rw [hq']; push_cast; ring
  have hq'0 : 0 ≤ q' := by
    refine Rat.cast_nonneg (K := ℝ) |>.1 ?_
    rw [hq'R]
    have : (k : ℝ) / N ≤ q := by rw [div_le_iff₀ hNr]; exact hk1
    linarith
  have hq'1 : q' ≤ 1 / (N : ℚ) := by
    refine (Rat.cast_le (K := ℝ)).1 ?_
    rw [hq'R]; push_cast
    have : (q : ℝ) ≤ ((k : ℝ) + 1) / N := by rw [le_div_iff₀ hNr]; exact hk2
    have e : ((k : ℝ) + 1) / N = k / N + 1 / N := by ring
    linarith
  have hsum : (q : ℝ).toNNReal = (k : ℝ≥0) * δ' + (q' : ℝ).toNNReal := by
    apply NNReal.coe_injective
    rw [NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ (by exact_mod_cast hq0),
      Real.coe_toNNReal _ (Rat.cast_nonneg.2 hq'0), NNReal.coe_natCast, hδr, hq'R]
    ring
  have h1 := tel k hkN.le
  have h2 := (hpiece k hkN).1 q' hq'0 hq'1
  rw [hsum]
  have htri := abs_sub_abs_le_abs_sub (b ((k : ℝ≥0) * δ' + (q' : ℝ).toNNReal)) (b ((k : ℝ≥0) * δ'))
  calc |b ((k : ℝ≥0) * δ' + (q' : ℝ).toNNReal)| ≤
      |b ((k : ℝ≥0) * δ' + (q' : ℝ).toNNReal) - b ((k : ℝ≥0) * δ')| + |b ((k : ℝ≥0) * δ')| := by
        linarith
    _ ≤ a + k * ρ := add_le_add h2 h1
    _ ≤ r := by
      have : (k : ℝ) ≤ N := by exact_mod_cast hkN.le
      nlinarith

lemma bmEv_mono {B : ℝ≥0 → Ω → ℝ} {J : Set ℝ} {f g g' : ℝ → ℝ} (h : ∀ s, g s ≤ g' s) :
    bmEv B J f g ⊆ bmEv B J f g' := fun _ hω s hs => (hω s hs).trans (h _)

/-- Small-ball positivity: `P(sup_{[0,1]} |B| ≤ r) > 0`. -/
theorem CtsBM.small_ball_pos (hB : CtsBM B P) {r : ℝ} (hr : 0 < r) :
    0 < P (bmEv B (Icc 0 1) (fun _ => 0) (fun _ => r)) := by
  have hprob := hB.isProb
  obtain ⟨M, hM, hMP⟩ := hB.exists_bound
  set N : ℕ := ⌈(8 * M / r) ^ 2⌉₊ + 1 with hNdef
  have hN : 0 < N := Nat.succ_pos _
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set δ : ℚ := 1 / (N : ℚ) with hδ
  have hδpos : (0 : ℚ) < δ := by rw [hδ]; positivity
  have hδR : ((δ : ℚ) : ℝ) = 1 / N := by rw [hδ]; push_cast; rfl
  have hδR0 : (0 : ℝ) < δ := by rw [hδR]; positivity
  set δ' : ℝ≥0 := (δ : ℝ).toNNReal with hδ'
  have hδ'R : (δ' : ℝ) = δ := Real.coe_toNNReal _ hδR0.le
  have hδ'0 : δ' ≠ 0 := by
    intro h; have : (δ' : ℝ) = 0 := by rw [h]; rfl
    linarith
  set a : ℝ := r / 2 with ha
  set ρ : ℝ := r / (2 * N) with hρ
  have ha0 : 0 < a := by positivity
  have hρ0 : 0 < ρ := by positivity
  have hMδ : M * Real.sqrt δ ≤ a / 4 := by
    have h1 : (8 * M / r) ^ 2 ≤ N := by
      have := Nat.le_ceil ((8 * M / r) ^ 2)
      have h2 : (⌈(8 * M / r) ^ 2⌉₊ : ℝ) ≤ N := by
        rw [hNdef]; push_cast; linarith
      linarith
    have h3 : Real.sqrt δ ≤ r / (8 * M) := by
      have h4 : (δ : ℝ) ≤ (r / (8 * M)) ^ 2 := by
        have hX : 0 < (8 * M / r) ^ 2 := by positivity
        have : (r / (8 * M)) ^ 2 = 1 / (8 * M / r) ^ 2 := by
          field_simp
        rw [this, hδR]
        exact one_div_le_one_div_of_le hX h1
      calc Real.sqrt δ ≤ Real.sqrt ((r / (8 * M)) ^ 2) := Real.sqrt_le_sqrt h4
        _ = r / (8 * M) := Real.sqrt_sq (by positivity)
    calc M * Real.sqrt δ ≤ M * (r / (8 * M)) := by gcongr
      _ = a / 4 := by rw [ha]; field_simp; ring
  -- the shifted Brownian motions
  set tk : ℕ → ℝ≥0 := fun k => (k : ℝ≥0) * δ' with htk
  have hW : ∀ k, CtsBM (fun t ω => B (tk k + t) ω - B (tk k) ω) P := fun k => hB.shift (tk k)
  have hH1 : ∀ k, (1 / 2 : ℝ≥0∞) ≤ P (bmEv (fun t ω => B (tk k + t) ω - B (tk k) ω)
      (Icc 0 (δ : ℝ)) (fun _ => 0) (fun _ => a / 4)) := by
    intro k
    have h0 := hB.sup_scale hMP hδ'0
    rw [hδ'R] at h0
    have h5 : (1 / 2 : ℝ≥0∞) ≤ P (bmEv B (Icc 0 (δ : ℝ)) (fun _ => 0) (fun _ => a / 4)) := by
      refine h0.trans (measure_mono (bmEv_mono fun _ => ?_))
      exact hMδ
    rw [(hW k).prob_bmEv_eq hB (ratDense_Icc le_rfl hδR0) continuous_const continuous_const]
    exact h5
  -- the piece events
  set S := {q : ℚ // 0 ≤ q ∧ q ≤ δ} with hS
  have hδS : 0 ≤ δ ∧ δ ≤ δ := ⟨hδpos.le, le_rfl⟩
  set M' : Set (S → ℝ) := {y | (∀ q, |y q| ≤ a) ∧ |y ⟨δ, hδS⟩| ≤ ρ} with hM'
  have hM'm : MeasurableSet M' := by
    have : M' = (⋂ q : S, {y : S → ℝ | |y q| ≤ a}) ∩ {y : S → ℝ | |y ⟨δ, hδS⟩| ≤ ρ} := by
      ext y; simp [hM']
    rw [this]
    exact (MeasurableSet.iInter fun q => measurableSet_le
      (continuous_abs.measurable.comp (measurable_pi_apply q)) measurable_const).inter
      (measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply _)) measurable_const)
  set X : Fin N → S → Ω → ℝ := fun k q ω => B (tk k + (q.1 : ℝ).toNNReal) ω - B (tk k) ω with hX
  have hXG : IsGaussianProcess (fun p : (k : Fin N) × S => X p.1 p.2) P := by
    exact isGaussianProcess_inc (B := B) hB.bm.isGaussianProcess
      (fun p : (k : Fin N) × S => tk p.1 + (p.2.1 : ℝ).toNNReal) (fun p => tk p.1)
  have hXm : ∀ k s, AEMeasurable (X k s) P := fun k s =>
    (((hB.meas _).sub (hB.meas _))).aemeasurable
  have hqle : ∀ q : S, (q.1 : ℝ).toNNReal ≤ δ' := fun q =>
    Real.toNNReal_le_toNNReal (by exact_mod_cast q.2.2)
  have hcovlt : ∀ k k' : Fin N, k < k' → ∀ s s', cov[X k s, X k' s'; P] = 0 := by
    intro k k' hkk s s'
    refine bm_cov_inc_zero hB.bm (le_add_right le_rfl) ?_ (le_add_right le_rfl)
    have hk : (k : ℝ≥0) + 1 ≤ k' := by exact_mod_cast hkk
    calc tk k + (s.1 : ℝ).toNNReal ≤ tk k + δ' := add_le_add le_rfl (hqle s)
      _ = ((k : ℝ≥0) + 1) * δ' := by simp only [htk]; ring
      _ ≤ tk k' := by simp only [htk]; gcongr
  have hcov : ∀ k k', k ≠ k' → ∀ s s', cov[X k s, X k' s'; P] = 0 := by
    intro k k' hne s s'
    rcases lt_or_gt_of_ne hne with h | h
    · exact hcovlt k k' h s s'
    · rw [covariance_comm]; exact hcovlt k' k h s' s
  have hprod := gauss_blocks_meas_biInter hXG hXm hcov (fun _ => M') (fun _ => hM'm) Finset.univ
  have hEk : ∀ k : Fin N, pieceConst δ a ρ ≤ P {ω | (fun s => X k s ω) ∈ M'} := by
    intro k
    have := (hW k).piece_lower δ hδpos ha0 hρ0 (hH1 k)
    exact this
  have hlow : pieceConst δ a ρ ^ N ≤ P (⋂ k ∈ (Finset.univ : Finset (Fin N)),
      {ω | (fun s => X k s ω) ∈ M'}) := by
    rw [hprod]
    calc pieceConst δ a ρ ^ N = ∏ _k : Fin N, pieceConst δ a ρ := by simp
      _ ≤ _ := Finset.prod_le_prod' fun k _ => hEk k
  have hpos : 0 < pieceConst δ a ρ ^ N :=
    ENNReal.pow_pos (pieceConst_pos hδpos ha0 hρ0) N
  have hincl : (⋂ k ∈ (Finset.univ : Finset (Fin N)), {ω | (fun s => X k s ω) ∈ M'}) ∩
      {ω | B 0 ω = 0} ⊆ bmEv B (Icc 0 1) (fun _ => 0) (fun _ => r) := by
    rintro ω ⟨hE, h0⟩
    rw [bmEv_eq_rat hB.cont (ratDense_Icc le_rfl one_pos) continuous_const continuous_const]
    intro q hq
    have hq' : 0 ≤ q ∧ q ≤ 1 := by
      constructor <;> [exact_mod_cast hq.1; exact_mod_cast hq.2]
    have := ball_of_pieces (fun t => B t ω) N hN a ρ r (by rw [hρ, ha]; field_simp; linarith)
      ha0.le hρ0.le h0 (fun k hk => ?_) q hq'.1 hq'.2
    · simpa [QuantumZipper.BMLLN.ratPath] using this
    · have hk := Set.mem_iInter₂.1 hE ⟨k, hk⟩ (Finset.mem_univ _)
      refine ⟨fun q hq0 hq1 => ?_, ?_⟩
      · exact hk.1 ⟨q, hq0, hq1⟩
      · exact hk.2
  have hconull : P {ω | B 0 ω = 0}ᶜ = 0 := hB.bm.eval_zero_ae_eq_zero
  calc (0 : ℝ≥0∞) < _ := hpos
    _ ≤ _ := hlow
    _ = P ((⋂ k ∈ (Finset.univ : Finset (Fin N)), {ω | (fun s => X k s ω) ∈ M'}) ∩
      {ω | B 0 ω = 0}) := (measure_inter_conull hconull).symm
    _ ≤ _ := measure_mono hincl
end LQGMetricKPZ.Internal
