import LQGMetricKPZ.Internal.Thick.FactArith
import LQGMetricKPZ.Internal.Thick.Defs

/-!
# Packet T1b: arithmetic for the two-point estimate

`twoPoint_arith`: the constant lost by dropping the events at scales `≤ l + 1` at `z` and `l - 1, l, l + 1`
at `w` is at most `(l!)^(a + η)` for `l` large, uniformly in `a ∈ [0, 2]`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Topology Set

namespace LQGMetricKPZ.Internal

lemma twoPoint_arith {η : ℝ} (hη : 0 < η) {C₀ : ℝ} (hC₀ : 0 < C₀) (hC₀1 : C₀ ≤ 1) :
    ∃ L : ℕ, ∀ l ≥ L, ∀ a : ℝ, 0 ≤ a → a ≤ 2 →
      1 ≤ C₀ ^ (l + 1) * ((((l + 2).factorial : ℕ) : ℝ)) ^ (-a) *
        (C₀ * ((l : ℝ) + 2) ^ (-a)) ^ 3 * ((l.factorial : ℝ)) ^ (a + η) := by
  obtain ⟨L, hL⟩ := exists_mul_pow_le_factorial_rpow hη (A := (C₀⁻¹) ^ 4) (K := C₀⁻¹)
    (one_le_pow₀ (one_le_inv_iff₀.2 ⟨hC₀, hC₀1⟩)) (one_le_inv_iff₀.2 ⟨hC₀, hC₀1⟩)
  refine ⟨L, fun l hl a ha0 ha2 => ?_⟩
  have hf : (0 : ℝ) < l.factorial := by exact_mod_cast Nat.factorial_pos l
  have hu : (1 : ℝ) ≤ (l : ℝ) + 2 := by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  set u : ℝ := (l : ℝ) + 2 with hu_def
  set f : ℝ := (l.factorial : ℝ) with hf_def
  have hfac : (((l + 2).factorial : ℕ) : ℝ) ≤ f * u ^ 2 := by
    have : (l + 2).factorial = (l + 2) * ((l + 1) * l.factorial) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]
    rw [this]; push_cast
    rw [hf_def, hu_def]
    have h0 : (0 : ℝ) ≤ l.factorial := hf.le
    nlinarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  have hWpos : 0 < (((l + 2).factorial : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos _
  set Wz : ℝ := (((l + 2).factorial : ℕ) : ℝ) ^ a with hWz
  have hWzpos : 0 < Wz := Real.rpow_pos_of_pos hWpos a
  set s : ℝ := u ^ a with hs
  have hspos : 0 < s := Real.rpow_pos_of_pos (by linarith) a
  have hs1 : 1 ≤ s := Real.one_le_rpow hu ha0
  have hsu : s ≤ u ^ 2 := by
    calc s ≤ u ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hu ha2
      _ = u ^ 2 := by norm_cast
  have hWz1 : Wz ≤ f ^ a * s ^ 2 := by
    calc Wz ≤ (f * u ^ 2) ^ a := Real.rpow_le_rpow hWpos.le hfac ha0
      _ = f ^ a * (u ^ 2) ^ a := Real.mul_rpow hf.le (by positivity)
      _ = f ^ a * s ^ 2 := by
        congr 1
        rw [hs, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
          ← Real.rpow_mul (by linarith), mul_comm]
  have hfa : 0 < f ^ a := Real.rpow_pos_of_pos hf a
  have hX : Wz * s ^ 3 ≤ f ^ a * u ^ 10 := by
    calc Wz * s ^ 3 ≤ (f ^ a * s ^ 2) * s ^ 3 := by gcongr
      _ = f ^ a * s ^ 5 := by ring
      _ ≤ f ^ a * (u ^ 2) ^ 5 := by gcongr
      _ = f ^ a * u ^ 10 := by ring
  have hM := hL l hl
  have hfη : 0 < f ^ η := Real.rpow_pos_of_pos hf η
  have e1 : ((((l + 2).factorial : ℕ) : ℝ)) ^ (-a) = Wz⁻¹ := Real.rpow_neg hWpos.le a
  have e2 : u ^ (-a) = s⁻¹ := Real.rpow_neg (by linarith) a
  rw [e1, e2, Real.rpow_add hf]
  have hupos : 0 < u := by linarith
  have e3 : C₀ ^ (l + 1) * Wz⁻¹ * (C₀ * s⁻¹) ^ 3 * (f ^ a * f ^ η) =
      C₀ ^ (l + 4) * (f ^ a * f ^ η) / (Wz * s ^ 3) := by
    field_simp; ring
  rw [e3, le_div_iff₀ (by positivity)]
  have hM' : (C₀⁻¹) ^ 4 * C₀⁻¹ ^ l * u ^ 10 ≤ f ^ η := hM
  have e4 : C₀ ^ (l + 4) * ((C₀⁻¹) ^ 4 * C₀⁻¹ ^ l) = 1 := by
    have h4 : C₀⁻¹ ^ 4 * C₀⁻¹ ^ l = (C₀⁻¹) ^ (l + 4) := by rw [← pow_add, add_comm]
    rw [h4, ← mul_pow, mul_inv_cancel₀ hC₀.ne', one_pow]
  calc 1 * (Wz * s ^ 3) ≤ f ^ a * u ^ 10 := by linarith
    _ = (C₀ ^ (l + 4) * ((C₀⁻¹) ^ 4 * C₀⁻¹ ^ l)) * (f ^ a * u ^ 10) := by rw [e4]; ring
    _ = C₀ ^ (l + 4) * f ^ a * ((C₀⁻¹) ^ 4 * C₀⁻¹ ^ l * u ^ 10) := by ring
    _ ≤ C₀ ^ (l + 4) * f ^ a * f ^ η := by gcongr
    _ = _ := by ring

end LQGMetricKPZ.Internal
