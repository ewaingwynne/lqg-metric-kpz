import LQGMetricKPZ.Internal.CircleAvg.BandBounds

/-!
# Packet G1, step 6: the circle-average continuity modulus (GHM15 Lemma 3.13), a.s. form

`modulus_of_bandBounds` is the deterministic part: if in every band `k` the band field is
`β`-Hölder with constant `C0 ρ^k` on every block (`BlockOK`), with `ρ ≤ 2^(1/2-β)`, then for all
`z, z'` in `B_R(0)` and `ε, ε' ∈ (0,1]` with `ε/ε' ∈ [1/2, 2]`
`|H ε z - H ε' z'| ≤ 12 C0 (‖z-z'‖+|ε-ε'|)^β / √ε`.  Near pairs (rescaled distance `≤ 1/2`) use the
Hölder bound inside a block; far pairs use the bound on the values.
`circleAvg_modulus_ae` combines this with `ae_band_bounds` for `ρ = 2^((1/2-β)/2)` and `m` large.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory LQGMetric LQGMetric.DFGPS
open scoped NNReal ENNReal

namespace LQGMetricKPZ.Internal

variable {Ω : Type*} {H : ℝ → ℂ → Ω → ℝ}

/-- The point of the band field corresponding to radius `ε` and centre `z`, at band `k`. -/
def ptOf (k : ℕ) (ε : ℝ) (z : ℂ) : P3 := ((2 : ℝ) ^ k * ε, (2 : ℝ) ^ k * z.re, (2 : ℝ) ^ k * z.im)

lemma bandProc_ptOf (k : ℕ) {ε : ℝ} (hε : (1 / 4 : ℝ) ≤ (2 : ℝ) ^ k * ε) (z : ℂ) (ω : Ω) :
    bandProc H k (ptOf k ε z) ω = H ε z ω - H 1 0 ω := by
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have hR : bandR k (ptOf k ε z) = ε := by
    simp only [bandR, ptOf]
    rw [max_eq_left hε, ← mul_assoc, ← mul_pow]
    norm_num
  have hZ : bandZ k (ptOf k ε z) = z := by
    apply Complex.ext <;> simp only [bandZ, ptOf] <;>
      rw [← mul_assoc, ← mul_pow] <;> norm_num
  simp only [bandProc, hR, hZ]

lemma dist_ptOf_le (k : ℕ) (ε ε' : ℝ) (z z' : ℂ) :
    dist (ptOf k ε z) (ptOf k ε' z') ≤ (2 : ℝ) ^ k * (‖z - z'‖ + |ε - ε'|) := by
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have h1 : |(2 : ℝ) ^ k * ε - 2 ^ k * ε'| = 2 ^ k * |ε - ε'| := by
    rw [← mul_sub, abs_mul, abs_of_pos h2]
  have h3 : |(2 : ℝ) ^ k * z.re - 2 ^ k * z'.re| ≤ 2 ^ k * ‖z - z'‖ := by
    rw [← mul_sub, abs_mul, abs_of_pos h2]
    gcongr
    exact (Complex.abs_re_le_norm (z - z')).trans' (by simp)
  have h4 : |(2 : ℝ) ^ k * z.im - 2 ^ k * z'.im| ≤ 2 ^ k * ‖z - z'‖ := by
    rw [← mul_sub, abs_mul, abs_of_pos h2]
    gcongr
    exact (Complex.abs_im_le_norm (z - z')).trans' (by simp)
  simp only [ptOf, Prod.dist_eq, Real.dist_eq]
  refine max_le ?_ (max_le ?_ ?_)
  · rw [h1]; nlinarith [norm_nonneg (z - z')]
  · nlinarith [abs_nonneg (ε - ε')]
  · nlinarith [abs_nonneg (ε - ε')]

lemma exists_block (R : ℝ) (k : ℕ) {ε : ℝ} (hε1 : (1 / 4 : ℝ) ≤ (2 : ℝ) ^ k * ε)
    (hε2 : (2 : ℝ) ^ k * ε ≤ 2) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ∃ a b : ℤ, |a| ≤ NIdx R k ∧ |b| ≤ NIdx R k ∧ dist (ptOf k ε z) (cen a b) ≤ 1 := by
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have hx : |(2 : ℝ) ^ k * z.re| ≤ 2 ^ k * R := by
    rw [abs_mul, abs_of_pos h2]
    gcongr
    exact (Complex.abs_re_le_norm z).trans hz
  have hy : |(2 : ℝ) ^ k * z.im| ≤ 2 ^ k * R := by
    rw [abs_mul, abs_of_pos h2]
    gcongr
    exact (Complex.abs_im_le_norm z).trans hz
  have hce : (2 : ℝ) ^ k * R + 1 ≤ NIdx R k := by
    unfold NIdx; push_cast
    linarith [Nat.le_ceil ((2 : ℝ) ^ k * R)]
  have key : ∀ x : ℝ, |x| ≤ 2 ^ k * R → |⌊x⌋| ≤ NIdx R k ∧ |x - ⌊x⌋| ≤ 1 := by
    intro x hx'
    have hl := Int.floor_le x
    have hu := Int.lt_floor_add_one x
    have hxx := abs_le.1 hx'
    refine ⟨?_, ?_⟩
    · have : |(⌊x⌋ : ℝ)| ≤ NIdx R k := by
        rw [abs_le]; constructor <;> linarith
      exact_mod_cast this
    · rw [abs_le]; constructor <;> linarith
  obtain ⟨ha, ha'⟩ := key _ hx
  obtain ⟨hb, hb'⟩ := key _ hy
  refine ⟨⌊(2 : ℝ) ^ k * z.re⌋, ⌊(2 : ℝ) ^ k * z.im⌋, ha, hb, ?_⟩
  simp only [ptOf, cen, Prod.dist_eq, Real.dist_eq]
  refine max_le ?_ (max_le ha' hb')
  rw [abs_le]; constructor <;> linarith

lemma pow_le_rpow_of_le {ρ e : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ (2 : ℝ) ^ e) (k : ℕ) :
    ρ ^ k ≤ ((2 : ℝ) ^ k) ^ e := by
  calc ρ ^ k ≤ ((2 : ℝ) ^ e) ^ k := pow_le_pow_left₀ hρ0 hρ k
    _ = ((2 : ℝ) ^ k) ^ e := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num), mul_comm]

lemma rpow_half_le {u ε : ℝ} (hε : 0 < ε) (hu : u * ε ≤ 1) (hu0 : 0 ≤ u) :
    u ^ (1 / 2 : ℝ) ≤ 1 / Real.sqrt ε := by
  have : u ≤ 1 / ε := by rw [le_div_iff₀ hε]; exact hu
  calc u ^ (1 / 2 : ℝ) ≤ (1 / ε) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hu0 this (by norm_num)
    _ = 1 / Real.sqrt ε := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num), Real.sqrt_one]

/-- **Deterministic assembly.** From the band bounds with constant `C0 ρ^k` to the modulus of
continuity of the circle-average process. -/
theorem modulus_of_bandBounds {ω : Ω} {R : ℝ} {β ρ C0 : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ (2 : ℝ) ^ (1 / 2 - β)) (hC0 : 1 ≤ C0)
    (hband : ∀ (k : ℕ) (a b : ℤ), |a| ≤ NIdx R k → |b| ≤ NIdx R k →
      BlockOK H k β (cen a b) (C0 * ρ ^ k) ω) :
    ∀ z z' : ℂ, ‖z‖ ≤ R → ‖z'‖ ≤ R → ∀ ε ε' : ℝ, 0 < ε → ε ≤ 1 → 0 < ε' → ε' ≤ 1 →
      ε / ε' ∈ Set.Icc (1 / 2 : ℝ) 2 →
      |H ε z ω - H ε' z' ω| ≤ 12 * C0 * (‖z - z'‖ + |ε - ε'|) ^ β / Real.sqrt ε := by
  intro z z' hz hz' ε ε' hε hε1 hε' hε'1 hratio
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near (x := 1 / ε) (y := (2 : ℝ))
    (by rw [le_div_iff₀ hε]; linarith) (by norm_num)
  set u : ℝ := (2 : ℝ) ^ k with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u * ε ≤ 1 := by
    have := (le_div_iff₀ hε).1 hk1; exact this
  have hu2 : 1 < 2 * u * ε := by
    have := (div_lt_iff₀ hε).1 (by simpa [div_eq_mul_inv] using hk2 : 1 / ε < 2 ^ (k + 1))
    rw [pow_succ] at this; linarith
  obtain ⟨hr1, hr2⟩ := hratio
  have hε'2 : ε' ≤ 2 * ε := by
    rw [le_div_iff₀ hε'] at hr1; linarith
  have hε'3 : ε / 2 ≤ ε' := by
    rw [div_le_iff₀ hε'] at hr2; linarith
  have ht : (1 / 4 : ℝ) ≤ u * ε := by nlinarith
  have ht2 : u * ε ≤ 2 := by linarith
  have ht' : (1 / 4 : ℝ) ≤ u * ε' := by nlinarith
  have ht'2 : u * ε' ≤ 2 := by nlinarith
  obtain ⟨a, b, ha, hb, hd⟩ := exists_block R k ht ht2 hz
  obtain ⟨a', b', ha', hb', hd'⟩ := exists_block R k ht' ht'2 hz'
  have hΔ : H ε z ω - H ε' z' ω = bandProc H k (ptOf k ε z) ω - bandProc H k (ptOf k ε' z') ω := by
    rw [bandProc_ptOf k ht, bandProc_ptOf k ht']; ring
  set D : ℝ := ‖z - z'‖ + |ε - ε'| with hD
  have hD0 : 0 ≤ D := by positivity
  set L : ℝ := C0 * ρ ^ k with hL
  have hL0 : 0 ≤ L := by positivity
  have hρk : ρ ^ k ≤ u ^ (1 / 2 - β) := pow_le_rpow_of_le hρ0 hρ k
  have hLle : L ≤ C0 * u ^ (1 / 2 - β) := by
    rw [hL]; gcongr
  have hhalf : u ^ (1 / 2 : ℝ) ≤ 1 / Real.sqrt ε := rpow_half_le hε hu1 hu0.le
  have hsplit : u ^ (1 / 2 : ℝ) = u ^ β * u ^ (1 / 2 - β) := by
    rw [← Real.rpow_add hu0]; ring_nf
  have hsq : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  have hGle : C0 * u ^ (1 / 2 : ℝ) * D ^ β ≤ C0 * D ^ β / Real.sqrt ε := by
    calc C0 * u ^ (1 / 2 : ℝ) * D ^ β ≤ C0 * (1 / Real.sqrt ε) * D ^ β := by gcongr
      _ = C0 * D ^ β / Real.sqrt ε := by ring
  have hDpos : 0 ≤ D ^ β := Real.rpow_nonneg hD0 β
  have hfinal : ∀ x : ℝ, x ≤ 8 * (C0 * u ^ (1 / 2 : ℝ) * D ^ β) →
      x ≤ 12 * C0 * D ^ β / Real.sqrt ε := by
    intro x hx
    refine hx.trans ?_
    have : 8 * (C0 * u ^ (1 / 2 : ℝ) * D ^ β) ≤ 8 * (C0 * D ^ β / Real.sqrt ε) := by gcongr
    have h12 : 0 ≤ C0 * D ^ β / Real.sqrt ε := by positivity
    calc _ ≤ 8 * (C0 * D ^ β / Real.sqrt ε) := this
      _ ≤ 12 * C0 * D ^ β / Real.sqrt ε := by
        have : 12 * C0 * D ^ β / Real.sqrt ε = 12 * (C0 * D ^ β / Real.sqrt ε) := by ring
        rw [this]; linarith
  apply hfinal
  rw [hΔ]
  by_cases hnear : dist (ptOf k ε z) (ptOf k ε' z') ≤ 1 / 2
  · -- near case
    have hmem : ptOf k ε' z' ∈ Metric.closedBall (cen a b) 2 := by
      rw [Metric.mem_closedBall]
      calc dist (ptOf k ε' z') (cen a b) ≤ dist (ptOf k ε' z') (ptOf k ε z) +
            dist (ptOf k ε z) (cen a b) := dist_triangle _ _ _
        _ ≤ 2 := by rw [dist_comm]; linarith
    have hmem0 : ptOf k ε z ∈ Metric.closedBall (cen a b) 2 := by
      rw [Metric.mem_closedBall]; linarith
    have h1 := (hband k a b ha hb).1 _ hmem0 _ hmem
    have h2 : dist (ptOf k ε z) (ptOf k ε' z') ^ β ≤ (u * D) ^ β :=
      Real.rpow_le_rpow dist_nonneg (dist_ptOf_le k ε ε' z z') hβ0.le
    have h3 : (u * D) ^ β = u ^ β * D ^ β := Real.mul_rpow hu0.le hD0
    calc _ ≤ L * dist (ptOf k ε z) (ptOf k ε' z') ^ β := h1
      _ ≤ L * (u ^ β * D ^ β) := by rw [← h3]; gcongr
      _ ≤ C0 * u ^ (1 / 2 - β) * (u ^ β * D ^ β) := by gcongr
      _ = 1 * (C0 * u ^ (1 / 2 : ℝ) * D ^ β) := by rw [hsplit]; ring
      _ ≤ 8 * (C0 * u ^ (1 / 2 : ℝ) * D ^ β) := by
        have : 0 ≤ C0 * u ^ (1 / 2 : ℝ) * D ^ β := by positivity
        linarith
  · -- far case
    push Not at hnear
    have hval : ∀ (a b : ℤ), |a| ≤ NIdx R k → |b| ≤ NIdx R k → ∀ s : P3, dist s (cen a b) ≤ 1 →
        |bandProc H k s ω| ≤ 2 * L := by
      intro a b ha hb s hs
      have hok := hband k a b ha hb
      have h1 := hok.1 s (Metric.mem_closedBall.2 (by linarith)) (cen a b)
        (Metric.mem_closedBall.2 (by simp))
      have h2 : dist s (cen a b) ^ β ≤ 1 := Real.rpow_le_one dist_nonneg hs hβ0.le
      have h3 : |bandProc H k s ω - bandProc H k (cen a b) ω| ≤ L := by
        refine h1.trans ?_
        calc L * dist s (cen a b) ^ β ≤ L * 1 := by gcongr
          _ = L := mul_one L
      have h4 := hok.2
      calc |bandProc H k s ω| = |(bandProc H k s ω - bandProc H k (cen a b) ω) +
            bandProc H k (cen a b) ω| := by ring_nf
        _ ≤ _ := abs_add_le _ _
        _ ≤ 2 * L := by linarith
    have hΔ4 : |bandProc H k (ptOf k ε z) ω - bandProc H k (ptOf k ε' z') ω| ≤ 4 * L := by
      calc _ ≤ |bandProc H k (ptOf k ε z) ω| + |bandProc H k (ptOf k ε' z') ω| := abs_sub _ _
        _ ≤ 2 * L + 2 * L := add_le_add (hval a b ha hb _ hd) (hval a' b' ha' hb' _ hd')
        _ = 4 * L := by ring
    have hDlow : 1 / (2 * u) ≤ D := by
      have := dist_ptOf_le k ε ε' z z'
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hDb : (1 / (2 * u)) ^ β ≤ D ^ β := Real.rpow_le_rpow (by positivity) hDlow hβ0.le
    have hprod : (1 / 2 : ℝ) ≤ u ^ β * D ^ β := by
      calc (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ β := by
            have := Real.rpow_le_rpow_of_exponent_ge (x := (1 / 2 : ℝ)) (by norm_num)
              (by norm_num) hβ1
            simpa using this
        _ = (u * (1 / (2 * u))) ^ β := by
            congr 1; field_simp
        _ = u ^ β * (1 / (2 * u)) ^ β := Real.mul_rpow hu0.le (by positivity)
        _ ≤ u ^ β * D ^ β := by gcongr
    have hw : 0 ≤ u ^ (1 / 2 - β) := Real.rpow_nonneg hu0.le _
    calc _ ≤ 4 * L := hΔ4
      _ ≤ 4 * (C0 * u ^ (1 / 2 - β)) := by linarith
      _ ≤ 4 * (C0 * u ^ (1 / 2 - β) * (2 * (u ^ β * D ^ β))) := by
          have : 0 ≤ C0 * u ^ (1 / 2 - β) := by positivity
          nlinarith
      _ = 8 * (C0 * u ^ (1 / 2 : ℝ) * D ^ β) := by rw [hsplit]; ring

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω} {h : Ω → DistC}

/-- **Circle-average continuity modulus, almost sure form** (GHM15 Lemma 3.13, `ghm15:lem3.13`;
HMP10 Prop. 2.1). For a whole-plane GFF `h` and a jointly continuous version `H` of its circle
averages, almost surely there is a (random) constant `C` such that for all `z, z'` in the ball of
radius `R` and all `ε, ε' ∈ (0, 1]` with `ε/ε' ∈ [1/2, 2]`,
`|H ε z - H ε' z'| ≤ C (‖z - z'‖ + |ε - ε'|)^β / √ε`. -/
theorem circleAvg_modulus_ae (hh : IsWholePlaneGFF h P) (hH : IsCircleAvgVersion h P H)
    {R : ℝ} (hR : 0 < R) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 2) :
    ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ z z' : ℂ, ‖z‖ ≤ R → ‖z'‖ ≤ R → ∀ ε ε' : ℝ, 0 < ε → ε ≤ 1 → 0 < ε' →
      ε' ≤ 1 → ε / ε' ∈ Set.Icc (1 / 2 : ℝ) 2 →
      |H ε z ω - H ε' z' ω| ≤ C * (‖z - z'‖ + |ε - ε'|) ^ β / Real.sqrt ε := by
  set θ : ℝ := 1 / 2 - β with hθ
  have hθ0 : 0 < θ := by rw [hθ]; linarith
  set m : ℕ := ⌈4 / θ⌉₊ + 4 with hm
  have hmθ : 4 / θ ≤ m := by
    have := Nat.le_ceil (4 / θ); rw [hm]; push_cast; linarith
  have hm3 : 3 < m := by omega
  have hθm : 4 ≤ θ * m := by
    have := (div_le_iff₀ hθ0).1 hmθ; linarith
  set ρ : ℝ≥0 := ⟨(2 : ℝ) ^ (θ / 2), by positivity⟩ with hρdef
  have hρval : (ρ : ℝ) = (2 : ℝ) ^ (θ / 2) := rfl
  have hρ16 : (16 : ℝ) ≤ (ρ : ℝ) ^ (2 * m) := by
    rw [hρval, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ (θ / 2 * ((2 * m : ℕ) : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        push_cast; nlinarith
  have hρle : (ρ : ℝ) ≤ (2 : ℝ) ^ (1 / 2 - β) := by
    rw [hρval, ← hθ]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hβ' : 0 < Real.toNNReal β := Real.toNNReal_pos.2 hβ0
  have hβlt : ((Real.toNNReal β : ℝ≥0) : ℝ) < ((m : ℝ) - 3) / ((2 * m : ℕ) : ℝ) := by
    rw [Real.coe_toNNReal _ hβ0.le]
    have hmpos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
    rw [lt_div_iff₀ hmpos]
    push_cast
    have : (4 : ℝ) ≤ θ * m := hθm
    rw [hθ] at this
    nlinarith
  filter_upwards [ae_band_bounds hh hH hR.le hm3 hβ' hβlt hρ16] with ω ⟨C0, hC0, hband⟩
  refine ⟨12 * C0, ?_⟩
  have hb' : ∀ (k : ℕ) (a b : ℤ), |a| ≤ NIdx R k → |b| ≤ NIdx R k →
      BlockOK H k β (cen a b) (C0 * (ρ : ℝ) ^ k) ω := by
    intro k a b ha hb
    have := hband k a b ha hb
    rwa [Real.coe_toNNReal _ hβ0.le] at this
  exact modulus_of_bandBounds hβ0 (by linarith) ρ.coe_nonneg hρle hC0 hb'

end LQGMetricKPZ.Internal
