import LQGMetricKPZ.Internal.Thick.PerfKeys
import LQGMetricKPZ.Internal.Thick.FieldBM
import LQGMetricKPZ.Internal.Thick.TwoArith
import LQGMetricKPZ.Internal.Thick.OnePoint

/-!
# Packet T1b: the two-point estimate for perfect points, distance form (GHM15 Lemma 4.6)

`perfEn_pair_le`: for every `η > 0` there is `δ > 0` such that for all levels `n`, all `α ∈ [0, 2]`
and all distinct grid centres `z, w` of level `n` with `‖z - w‖ < δ`,
`P(E^n(z) ∩ E^n(w)) ≤ ‖z - w‖^{-α²/2 - η} P(E^n(z)) P(E^n(w))`.

Proof (HMP Lemma 3.3): with `ε_{l+1}/2 ≤ ‖z - w‖ < ε_l/2`, drop the events `E_j(z)`, `j ≤ l + 1` and
`E_j(w)`, `l - 1 ≤ j ≤ l + 1`; the remaining ones live on pairwise separated annuli, hence are
independent (`perfEvs_pair_prob_eq`); the dropped ones are bounded below by the tube lemma.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
open LQGMetric

namespace LQGMetricKPZ.Internal

section Geometry

/-- distinct grid centres of level `n` are at distance `≥ ε_n` -/
lemma grid_dist_ge {n : ℕ} {z w : ℂ} (hz : z ∈ perfGrid n) (hw : w ∈ perfGrid n) (hne : z ≠ w) :
    perfEps n ≤ ‖z - w‖ := by
  obtain ⟨a, b, -, -, rfl⟩ := hz
  obtain ⟨a', b', -, -, rfl⟩ := hw
  have he := perfEps_pos n
  have key : ∀ x y : ℕ, x ≠ y → perfEps n ≤ |((x : ℝ) + 1 / 2) * perfEps n - ((y : ℝ) + 1 / 2) * perfEps n| := by
    intro x y hxy
    have h1 : (1 : ℝ) ≤ |(x : ℝ) - y| := by
      rcases lt_or_gt_of_ne hxy with h | h
      · have : (x : ℝ) + 1 ≤ y := by exact_mod_cast h
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      · have : (y : ℝ) + 1 ≤ x := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]; linarith
    have : ((x : ℝ) + 1 / 2) * perfEps n - ((y : ℝ) + 1 / 2) * perfEps n = ((x : ℝ) - y) * perfEps n := by ring
    rw [this, abs_mul, abs_of_pos he]
    nlinarith
  by_cases hab : a = a'
  · have hbb : b ≠ b' := fun e => hne (by subst hab; subst e; rfl)
    refine (key b b' hbb).trans ?_
    have := Complex.abs_im_le_norm (⟨((a : ℝ) + 1 / 2) * perfEps n, ((b : ℝ) + 1 / 2) * perfEps n⟩ -
      ⟨((a' : ℝ) + 1 / 2) * perfEps n, ((b' : ℝ) + 1 / 2) * perfEps n⟩ : ℂ)
    simpa using this
  · refine (key a a' hab).trans ?_
    have := Complex.abs_re_le_norm (⟨((a : ℝ) + 1 / 2) * perfEps n, ((b : ℝ) + 1 / 2) * perfEps n⟩ -
      ⟨((a' : ℝ) + 1 / 2) * perfEps n, ((b' : ℝ) + 1 / 2) * perfEps n⟩ : ℂ)
    simpa using this

/-- the splitting scale: `ε_{l+1}/2 ≤ d < ε_l/2`, `l ≥ L`, `l + 1 ≤ n` -/
lemma exists_split_scale {d : ℝ} (hd : 0 < d) {L : ℕ} (hL : 1 ≤ L) (hdL : d < perfEps L / 2) {n : ℕ}
    (hn : perfEps n ≤ d) :
    ∃ l : ℕ, L ≤ l ∧ perfEps (l + 1) / 2 ≤ d ∧ d < perfEps l / 2 ∧ l + 1 ≤ n := by
  classical
  have hex : ∃ m : ℕ, perfEps (m + 1) / 2 ≤ d :=
    ⟨n, by
      have := perfEps_antitone (Nat.le_succ n)
      have := perfEps_pos (n + 1)
      linarith⟩
  set l := Nat.find hex with hl
  have hS : perfEps (l + 1) / 2 ≤ d := Nat.find_spec hex
  have hLl : L ≤ l := by
    by_contra hlt
    have hlt' : l < L := not_le.1 hlt
    have := perfEps_antitone (show l + 1 ≤ L by omega)
    linarith
  have hlt : d < perfEps l / 2 := by
    obtain ⟨l', hl'⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    have hmin := not_le.1 (Nat.find_min hex (show l' < l by omega))
    rw [hl']; exact hmin
  refine ⟨l, hLl, hS, hlt, ?_⟩
  by_contra hcon
  have h1 := perfEps_antitone (show n ≤ l by omega)
  have := perfEps_pos l
  linarith

lemma eps_add_two_le {l : ℕ} (hl : 2 ≤ l) :
    perfEps (l + 2) ≤ perfEps (l + 1) / 4 ∧ perfEps (l + 1) ≤ perfEps l / 3 := by
  have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
  constructor
  · have e : perfEps (l + 1 + 1) = perfEps (l + 1) / ((l : ℝ) + 1 + 1) := by
      rw [perfEps_succ]; push_cast; ring
    have h := perfEps_pos (l + 1)
    show perfEps (l + 1 + 1) ≤ _
    rw [e]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  · rw [perfEps_succ]
    have h := perfEps_pos l
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith

end Geometry

lemma perfEvs_anti (α : ℝ) (n : ℕ) {Ω : Type*} (H : ℝ → ℂ → Ω → ℝ) (z : ℂ) {D D' : Finset ℕ}
    (h : D' ⊆ D) : perfEvs H α n z D ⊆ perfEvs H α n z D' := by
  rintro ω ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  simp only [mem_iInter] at h2 ⊢
  exact fun j hj => h2 j (h hj)

lemma prod_C_rpow (C₀ a : ℝ) (m : ℕ) :
    ∏ j ∈ Finset.Icc 1 m, (C₀ * ((j : ℝ) + 1) ^ (-a)) =
      C₀ ^ m * ((((m + 1).factorial : ℕ) : ℝ)) ^ (-a) := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel,
    Real.finsetProd_rpow _ _ (fun j _ => by positivity), prod_Icc_succ_cast]

/-- **Two-point estimate, distance form** (GHM Lemma 4.6 / HMP Lemma 3.3,
`ghm15:lem4.6#distance-form`): uniformly in `α ∈ [0, 2]`, the level `n` and distinct grid centres
`z, w` of level `n` with `‖z - w‖ < δ(η)`. -/
theorem perfEn_pair_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}
    {H : ℝ → ℂ → Ω → ℝ} (hh : IsWholePlaneGFF h P) (hH : DFGPS.IsCircleAvgVersion h P H) :
    ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, ∀ α ∈ Icc (0 : ℝ) 2, ∀ z ∈ perfGrid n,
      ∀ w ∈ perfGrid n, z ≠ w → ‖z - w‖ < δ →
      P (perfEn H α n z ∩ perfEn H α n w) ≤
        ENNReal.ofReal (‖z - w‖ ^ (-(α ^ 2 / 2) - η)) * P (perfEn H α n z) * P (perfEn H α n w) := by
  classical
  intro η hη
  obtain ⟨C, hC, hE⟩ := perfE_prob_ge hh hH
  have hC₀ : 0 < min C 1 := lt_min hC one_pos
  obtain ⟨L, hL⟩ := twoPoint_arith hη hC₀ (min_le_right _ _)
  refine ⟨perfEps (max L 2) / 2, by have := perfEps_pos (max L 2); positivity, ?_⟩
  intro n α hα z hz w hw hne hd
  have hdpos : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hnd : perfEps n ≤ ‖z - w‖ := grid_dist_ge hz hw hne
  obtain ⟨l, hlL, hl1, hl2, hln⟩ := exists_split_scale hdpos (by omega : 1 ≤ max L 2) hd hnd
  have hl2' : 2 ≤ l := le_trans (le_max_right _ _) hlL
  have hLl : L ≤ l := le_trans (le_max_left _ _) hlL
  set d := ‖z - w‖ with hd_def
  set a : ℝ := α ^ 2 / 2 with ha_def
  have ha0 : 0 ≤ a := by positivity
  have ha2 : a ≤ 2 := by nlinarith [hα.1, hα.2]
  set C₀ : ℝ := min C 1 with hC₀_def
  -- the retained and dropped scales
  set kz : Finset ℕ := (Finset.Icc 1 n).filter (fun j => l + 2 ≤ j) with hkz
  set dz : Finset ℕ := (Finset.Icc 1 n).filter (fun j => ¬ l + 2 ≤ j) with hdz_def
  set kw : Finset ℕ := (Finset.Icc 1 n).filter (fun j => l + 2 ≤ j ∨ j + 2 ≤ l) with hkw
  set dw : Finset ℕ := (Finset.Icc 1 n).filter (fun j => ¬ (l + 2 ≤ j ∨ j + 2 ≤ l)) with hdw_def
  have hvz : ∀ j ∈ kz, 1 ≤ j ∧ j ≤ n := fun j hj => Finset.mem_Icc.1 (Finset.mem_filter.1 hj).1
  have hvw : ∀ j ∈ kw, 1 ≤ j ∧ j ≤ n := fun j hj => Finset.mem_Icc.1 (Finset.mem_filter.1 hj).1
  -- geometry
  have hε := eps_add_two_le hl2'
  have hε1 : 2 * perfEps (l + 2) ≤ d := by linarith [hε.1]
  have hε2 : d + perfEps (l + 2) ≤ perfEps l := by
    have := perfEps_pos (l + 1)
    have := perfEps_pos (l + 2)
    linarith [hε.1, hε.2]
  have hcross : ∀ k ∈ keysOf kz, ∀ k' ∈ keysOf kw,
      AnnSep z (kA k) (kB n k) w (kA k') (kB n k') := by
    intro k hk k' hk'
    have hb1 : kB n k ≤ perfEps (l + 2) := by
      rcases mem_keysOf.1 hk with rfl | ⟨j, hj, rfl⟩
      · exact perfEps_antitone (by omega)
      · exact perfEps_antitone (Finset.mem_filter.1 hj).2
    rcases mem_keysOf.1 hk' with rfl | ⟨j', hj', rfl⟩
    · right; right
      have hb2 : kB n none ≤ perfEps (l + 2) := perfEps_antitone (by omega)
      linarith
    · rcases (Finset.mem_filter.1 hj').2 with h | h
      · right; right
        have hb2 : kB n (some j') ≤ perfEps (l + 2) := perfEps_antitone h
        linarith
      · left
        have : perfEps l ≤ kA (some j') := perfEps_antitone (by omega : j' + 1 ≤ l)
        linarith
  have hmono : perfEn H α n z ∩ perfEn H α n w ⊆ perfEvs H α n z kz ∩ perfEvs H α n w kw :=
    inter_subset_inter (perfEvs_anti α n H z (Finset.filter_subset _ _))
      (perfEvs_anti α n H w (Finset.filter_subset _ _))
  have hpair := perfEvs_pair_prob_eq hh hH α n z w kz kw hvz hvw hcross
  -- the factorisations of the one-point probabilities
  have hPz : P (perfEn H α n z) =
      (P (perfF H z (n + 1)) * ∏ j ∈ kz, P (perfE H α z j)) * ∏ j ∈ dz, P (perfE H α z j) := by
    rw [perfEn_eq_perfEvs, perfEvs_prob_eq hh hH α n z _ (fun j hj => Finset.mem_Icc.1 hj),
      mul_assoc, Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 n) (fun j => l + 2 ≤ j)]
  have hPw : P (perfEn H α n w) =
      (P (perfF H w (n + 1)) * ∏ j ∈ kw, P (perfE H α w j)) * ∏ j ∈ dw, P (perfE H α w j) := by
    rw [perfEn_eq_perfEvs, perfEvs_prob_eq hh hH α n w _ (fun j hj => Finset.mem_Icc.1 hj),
      mul_assoc, Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 n)
        (fun j => l + 2 ≤ j ∨ j + 2 ≤ l)]
  -- lower bounds for the dropped events
  have hterm : ∀ (c : ℂ) (j : ℕ), 1 ≤ j →
      ENNReal.ofReal (C₀ * ((j : ℝ) + 1) ^ (-a)) ≤ P (perfE H α c j) := by
    intro c j hj
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hE α hα.1 c j hj)
    have : 0 ≤ ((j : ℝ) + 1) ^ (-a) := by positivity
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) this
  have hdz : dz = Finset.Icc 1 (l + 1) := by
    ext j
    simp only [hdz_def, Finset.mem_filter, Finset.mem_Icc]
    omega
  have hLz : ENNReal.ofReal (C₀ ^ (l + 1) * ((((l + 2).factorial : ℕ) : ℝ)) ^ (-a)) ≤
      ∏ j ∈ dz, P (perfE H α z j) := by
    rw [hdz]
    have := prod_C_rpow C₀ a (l + 1)
    have e : (((l + 1 + 1).factorial : ℕ) : ℝ) = (((l + 2).factorial : ℕ) : ℝ) := rfl
    rw [e] at this
    rw [← this, ENNReal.ofReal_prod_of_nonneg (fun j _ => by positivity)]
    exact Finset.prod_le_prod fun j hj => hterm z j (Finset.mem_Icc.1 hj).1
  set y : ℝ := C₀ * ((l : ℝ) + 2) ^ (-a) with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 := by
    have h1 : ((l : ℝ) + 2) ^ (-a) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)])
        (by linarith)
    calc y ≤ 1 * 1 := mul_le_mul (min_le_right _ _) h1 (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have hdwsub : dw ⊆ Finset.Icc (l - 1) (l + 1) := by
    intro j hj
    simp only [hdw_def, Finset.mem_filter, Finset.mem_Icc] at hj ⊢
    omega
  have hdwcard : dw.card ≤ 3 := by
    refine (Finset.card_le_card hdwsub).trans ?_
    rw [Nat.card_Icc]; omega
  have hLw : ENNReal.ofReal (y ^ 3) ≤ ∏ j ∈ dw, P (perfE H α w j) := by
    have h1 : ∀ j ∈ dw, ENNReal.ofReal y ≤ P (perfE H α w j) := by
      intro j hj
      have hj' := Finset.mem_filter.1 hj
      have hj1 := (Finset.mem_Icc.1 hj'.1).1
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hterm w j hj1)
      have hjl : (j : ℝ) + 1 ≤ (l : ℝ) + 2 := by
        have : j + 1 ≤ l + 2 := by
          have := hdwsub hj
          simp only [Finset.mem_Icc] at this; omega
        exact_mod_cast this
      have := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < (j : ℝ) + 1) hjl
        (by linarith : -a ≤ 0)
      exact mul_le_mul_of_nonneg_left this hC₀.le
    calc ENNReal.ofReal (y ^ 3) = (ENNReal.ofReal y) ^ 3 := ENNReal.ofReal_pow hy0 3
      _ ≤ (ENNReal.ofReal y) ^ dw.card :=
          pow_le_pow_of_le_one zero_le (by simpa using hy1) hdwcard
      _ = ∏ j ∈ dw, ENNReal.ofReal y := (Finset.prod_const _).symm
      _ ≤ _ := Finset.prod_le_prod h1
  -- the real constant
  set Λ : ℝ := C₀ ^ (l + 1) * ((((l + 2).factorial : ℕ) : ℝ)) ^ (-a) * y ^ 3 with hΛ
  have hΛpos : 0 < Λ := by positivity
  have hΛ1 : 1 ≤ Λ * ((l.factorial : ℝ)) ^ (a + η) := hL l hLl a ha0 ha2
  have hfl : (0 : ℝ) < l.factorial := by exact_mod_cast Nat.factorial_pos l
  have hinv : Λ⁻¹ ≤ d ^ (-a - η) := by
    have h1 : Λ⁻¹ ≤ ((l.factorial : ℝ)) ^ (a + η) := by
      calc Λ⁻¹ = Λ⁻¹ * 1 := (mul_one _).symm
        _ ≤ Λ⁻¹ * (Λ * ((l.factorial : ℝ)) ^ (a + η)) := by gcongr
        _ = _ := by field_simp
    have h2 : (l.factorial : ℝ) ≤ d⁻¹ := by
      rw [le_inv_comm₀ hfl hdpos]
      have : d < perfEps l := by have := perfEps_pos l; linarith
      simpa [perfEps] using this.le
    have h3 : d ^ (-a - η) = (d⁻¹) ^ (a + η) := by
      rw [show -a - η = -(a + η) by ring, Real.rpow_neg hdpos.le, Real.inv_rpow hdpos.le]
    rw [h3]
    exact h1.trans (Real.rpow_le_rpow hfl.le h2 (by linarith))
  -- assembly
  set Qz := P (perfF H z (n + 1)) * ∏ j ∈ kz, P (perfE H α z j) with hQz
  set Qw := P (perfF H w (n + 1)) * ∏ j ∈ kw, P (perfE H α w j) with hQw
  set Dz := ∏ j ∈ dz, P (perfE H α z j) with hDz
  set Dw := ∏ j ∈ dw, P (perfE H α w j) with hDw
  have hofΛ : ENNReal.ofReal Λ =
      ENNReal.ofReal (C₀ ^ (l + 1) * ((((l + 2).factorial : ℕ) : ℝ)) ^ (-a)) *
        ENNReal.ofReal (y ^ 3) := ENNReal.ofReal_mul (by positivity)
  have key : Qz * Qw ≤ ENNReal.ofReal Λ⁻¹ * (P (perfEn H α n z) * P (perfEn H α n w)) := by
    calc Qz * Qw = ENNReal.ofReal Λ⁻¹ * ENNReal.ofReal Λ * (Qz * Qw) := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.2 hΛpos.le), inv_mul_cancel₀ hΛpos.ne',
            ENNReal.ofReal_one, one_mul]
      _ = ENNReal.ofReal Λ⁻¹ * ((ENNReal.ofReal (C₀ ^ (l + 1) *
            ((((l + 2).factorial : ℕ) : ℝ)) ^ (-a)) * ENNReal.ofReal (y ^ 3)) * (Qz * Qw)) := by
          rw [hofΛ, mul_assoc]
      _ ≤ ENNReal.ofReal Λ⁻¹ * ((Dz * Dw) * (Qz * Qw)) := by gcongr
      _ = ENNReal.ofReal Λ⁻¹ * ((Qz * Dz) * (Qw * Dw)) := by ring
      _ = _ := by rw [hPz, hPw]
  calc P (perfEn H α n z ∩ perfEn H α n w)
      ≤ P (perfEvs H α n z kz ∩ perfEvs H α n w kw) := measure_mono hmono
    _ = Qz * Qw := hpair
    _ ≤ ENNReal.ofReal Λ⁻¹ * (P (perfEn H α n z) * P (perfEn H α n w)) := key
    _ ≤ ENNReal.ofReal (d ^ (-a - η)) * (P (perfEn H α n z) * P (perfEn H α n w)) := by
        gcongr
    _ = _ := by rw [mul_assoc]

end LQGMetricKPZ.Internal
