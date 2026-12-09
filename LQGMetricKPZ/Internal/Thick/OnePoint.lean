import LQGMetricKPZ.Internal.Thick.PerfKeys
import LQGMetricKPZ.Internal.Thick.FieldBM
import LQGMetricKPZ.Internal.Thick.FactArith

/-!
# Packet T1b: the one-point estimate for perfect points (GHM15 Lemma 4.5)

`perfEn_prob_ge`: for every `η > 0` there is `N` such that for all `n ≥ N`, all `α ∈ [0, 2]`
(uniformly) and all centres `z`, `P(E^n(z)) ≥ ε_n^{α²/2 + η}`.
Proof: the product law `perfEvs_prob_eq`, the tube bound `perfE_prob_ge` for each `E_j`, the cone
bound `perfF_prob_ge` for `F_{n+1}`, and `∏_{j ≤ n}(j+1) = (n+1)!`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
open LQGMetric

namespace LQGMetricKPZ.Internal

lemma prod_Icc_succ_cast (n : ℕ) :
    ∏ j ∈ Finset.Icc 1 n, ((j : ℝ) + 1) = (((n + 1).factorial : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.factorial_succ (m + 1)]
    push_cast; ring

/-- the real inequality behind the one-point estimate -/
lemma onePoint_arith {η : ℝ} (hη : 0 < η) {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (hC₀1 : C₀ ≤ 1) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ a : ℝ, 0 ≤ a → a ≤ 2 →
      perfEps n ^ (a + η) ≤ c₀ * C₀ ^ n * ((((n + 1).factorial : ℕ) : ℝ)) ^ (-a) := by
  obtain ⟨N, hN⟩ := exists_mul_pow_le_factorial_rpow hη (A := max 1 c₀⁻¹) (K := C₀⁻¹)
    (le_max_left _ _) (one_le_inv_iff₀.2 ⟨hC₀, hC₀1⟩)
  refine ⟨N, fun n hn a ha0 ha2 => ?_⟩
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 := hN n hn
  have hpoly : ((n : ℝ) + 1) ^ a ≤ ((n : ℝ) + 2) ^ 10 := by
    calc ((n : ℝ) + 1) ^ a ≤ ((n : ℝ) + 1) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) ha2
      _ = ((n : ℝ) + 1) ^ 2 := by norm_cast
      _ ≤ ((n : ℝ) + 2) ^ 2 := by gcongr; linarith
      _ ≤ ((n : ℝ) + 2) ^ 10 := pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (by norm_num)
  -- `(n+2)^10 ≤ c₀ C₀^n (n!)^η`
  have hkey : ((n : ℝ) + 1) ^ a ≤ c₀ * C₀ ^ n * (n.factorial : ℝ) ^ η := by
    refine hpoly.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity)))
    have hA : 1 ≤ max 1 c₀⁻¹ * c₀ := by
      calc (1 : ℝ) = c₀⁻¹ * c₀ := by field_simp
        _ ≤ _ := by gcongr; exact le_max_right _ _
    have : c₀ * C₀ ^ n * (max 1 c₀⁻¹ * C₀⁻¹ ^ n * ((n : ℝ) + 2) ^ 10) =
        (max 1 c₀⁻¹ * c₀) * ((n : ℝ) + 2) ^ 10 := by
      rw [inv_pow]; field_simp
    rw [this]
    nlinarith [pow_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)] : (0 : ℝ) ≤ (n : ℝ) + 2) 10]
  have e1 : perfEps n ^ (a + η) = ((n.factorial : ℝ) ^ a * (n.factorial : ℝ) ^ η)⁻¹ := by
    unfold perfEps
    rw [Real.inv_rpow hf.le, Real.rpow_add hf]
  have e2 : ((((n + 1).factorial : ℕ) : ℝ)) ^ (-a) =
      ((n.factorial : ℝ) ^ a * ((n : ℝ) + 1) ^ a)⁻¹ := by
    rw [Real.rpow_neg (by positivity), Nat.factorial_succ]
    push_cast
    rw [Real.mul_rpow hn1.le hf.le]; ring_nf
  rw [e1, e2]
  have hfa : 0 < (n.factorial : ℝ) ^ a := Real.rpow_pos_of_pos hf a
  have hfη : 0 < (n.factorial : ℝ) ^ η := Real.rpow_pos_of_pos hf η
  have hn1a : 0 < ((n : ℝ) + 1) ^ a := Real.rpow_pos_of_pos hn1 a
  have hD : 0 < c₀ * C₀ ^ n := by positivity
  have h2 : ((n.factorial : ℝ) ^ η)⁻¹ ≤ c₀ * C₀ ^ n * (((n : ℝ) + 1) ^ a)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hn1a, inv_mul_le_iff₀ hfη]
    linarith [hkey, mul_comm (c₀ * C₀ ^ n) ((n.factorial : ℝ) ^ η)]
  calc ((n.factorial : ℝ) ^ a * (n.factorial : ℝ) ^ η)⁻¹
      = ((n.factorial : ℝ) ^ a)⁻¹ * ((n.factorial : ℝ) ^ η)⁻¹ := mul_inv _ _
    _ ≤ ((n.factorial : ℝ) ^ a)⁻¹ * (c₀ * C₀ ^ n * (((n : ℝ) + 1) ^ a)⁻¹) := by gcongr
    _ = c₀ * C₀ ^ n * ((n.factorial : ℝ) ^ a * ((n : ℝ) + 1) ^ a)⁻¹ := by rw [mul_inv]; ring

/-- **One-point estimate** (GHM Lemma 4.5, `ghm15:lem4.5`): uniformly in `α ∈ [0, 2]` and in the
centre `z`, `P(E^n(z)) ≥ ε_n^{α²/2 + η}` for `n ≥ N(η)`. -/
theorem perfEn_prob_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}
    {H : ℝ → ℂ → Ω → ℝ} (hh : IsWholePlaneGFF h P) (hH : DFGPS.IsCircleAvgVersion h P H) :
    ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n ≥ N, ∀ α ∈ Icc (0 : ℝ) 2, ∀ z : ℂ,
      ENNReal.ofReal (perfEps n ^ (α ^ 2 / 2 + η)) ≤ P (perfEn H α n z) := by
  intro η hη
  obtain ⟨C, hC, hE⟩ := perfE_prob_ge hh hH
  obtain ⟨c₀, hc₀, hF⟩ := perfF_prob_ge hh hH
  have hC₀ : 0 < min C 1 := lt_min hC one_pos
  obtain ⟨N, hN⟩ := onePoint_arith hη hc₀ hC₀ (min_le_right _ _)
  refine ⟨N, fun n hn α hα z => ?_⟩
  have ha0 : 0 ≤ α ^ 2 / 2 := by positivity
  have ha2 : α ^ 2 / 2 ≤ 2 := by nlinarith [hα.1, hα.2]
  have hD : ∀ j ∈ Finset.Icc 1 n, 1 ≤ j ∧ j ≤ n := fun j hj => Finset.mem_Icc.1 hj
  rw [perfEn_eq_perfEvs, perfEvs_prob_eq hh hH α n z _ hD]
  have hprodE : ∏ j ∈ Finset.Icc 1 n, ENNReal.ofReal (min C 1 * ((j : ℝ) + 1) ^ (-(α ^ 2 / 2))) ≤
      ∏ j ∈ Finset.Icc 1 n, P (perfE H α z j) := by
    refine Finset.prod_le_prod fun j hj => ?_
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hE α hα.1 z j (Finset.mem_Icc.1 hj).1)
    gcongr
    exact min_le_left _ _
  have hreal : c₀ * ∏ j ∈ Finset.Icc 1 n, (min C 1 * ((j : ℝ) + 1) ^ (-(α ^ 2 / 2))) =
      c₀ * (min C 1) ^ n * ((((n + 1).factorial : ℕ) : ℝ)) ^ (-(α ^ 2 / 2)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel,
      Real.finsetProd_rpow _ _ (fun j _ => by positivity), prod_Icc_succ_cast]
    ring
  calc ENNReal.ofReal (perfEps n ^ (α ^ 2 / 2 + η))
      ≤ ENNReal.ofReal (c₀ * (min C 1) ^ n * ((((n + 1).factorial : ℕ) : ℝ)) ^ (-(α ^ 2 / 2))) :=
        ENNReal.ofReal_le_ofReal (hN n hn _ ha0 ha2)
    _ = ENNReal.ofReal c₀ * ∏ j ∈ Finset.Icc 1 n,
          ENNReal.ofReal (min C 1 * ((j : ℝ) + 1) ^ (-(α ^ 2 / 2))) := by
        rw [← hreal, ENNReal.ofReal_mul hc₀.le,
          ENNReal.ofReal_prod_of_nonneg (fun j _ => by positivity)]
    _ ≤ P (perfF H z (n + 1)) * ∏ j ∈ Finset.Icc 1 n, P (perfE H α z j) :=
        mul_le_mul' (hF z (n + 1)) hprodE

end LQGMetricKPZ.Internal
