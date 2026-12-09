import LQGMetricKPZ.Internal.Thick.PerfKeys
import LQGMetricKPZ.Frozen.Defs.ThickPts

/-!
# Packet T3a: perfect points are thick points (GHM15 §4, HMP Lemma 3.2; gap G-A8)

`perfectPts_subset_thick`: for a closed set `A`, every `α` and **every** path `ω`, for a version `H`
continuous in the sense of `DFGPS.IsCircleAvgVersion.cont`,
`perfectPts H α A ω ⊆ A ∩ thickPts (fun ε z => H ε z ω) α`.

Proof.  On `E^n(z)` the increments telescope: for `1 ≤ m ≤ n` and `ε ∈ [ε_{m+1}, ε_m]`,
`|H ε z - H 1 z - α log ε⁻¹| ≤ Σ_{j ≤ m} √log(j+1) = o(log m!)`.  A perfect point `x` is a limit of
centres `z_i ∈ 𝒟*_{n_i}` with `n_i → ∞` (S3 finding P7: only `z_i → x` is used), and for fixed
`ε` the map `z ↦ H ε z ω` is continuous, so the estimate passes to `x`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Topology Set Metric

namespace LQGMetricKPZ.Internal

variable {Ω : Type*}

/-- `Σ_{j=1}^m √log(j+1)`, the accumulated tolerance of the events `E_1, …, E_m`. -/
def perfSum (m : ℕ) : ℝ := ∑ j ∈ Finset.range m, Real.sqrt (Real.log ((j : ℝ) + 2))

lemma perfSum_succ (m : ℕ) :
    perfSum (m + 1) = perfSum m + Real.sqrt (Real.log ((m : ℝ) + 2)) := by
  unfold perfSum; rw [Finset.sum_range_succ]

lemma perfSum_zero : perfSum 0 = 0 := by simp [perfSum]

lemma log_perfEps_inv (m : ℕ) :
    Real.log (perfEps m)⁻¹ = ∑ j ∈ Finset.range m, Real.log ((j : ℝ) + 1) := by
  induction m with
  | zero => simp [perfEps]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih, ← perfEps_log_diff m]; ring

lemma perfEps_inv_eq (m : ℕ) : (perfEps m)⁻¹ = (m.factorial : ℝ) := by
  unfold perfEps; rw [inv_inv]

lemma perfEps_one : perfEps 1 = 1 := by simp [perfEps]

lemma perfEps_le_inv {n : ℕ} (hn : 1 ≤ n) : perfEps n ≤ 1 / (n : ℝ) := by
  have h1 : (n : ℝ) ≤ n.factorial := by exact_mod_cast Nat.self_le_factorial n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold perfEps
  rw [one_div]
  exact inv_anti₀ hn' h1

lemma exists_perfEps_lt {r : ℝ} (hr : 0 < r) : ∃ M : ℕ, 1 ≤ M ∧ perfEps M < r := by
  refine ⟨⌈1 / r⌉₊ + 1, by omega, ?_⟩
  refine lt_of_le_of_lt (perfEps_le_inv (by omega)) ?_
  have : 1 / r < ((⌈1 / r⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast; linarith [Nat.le_ceil (1 / r)]
  exact (one_div_lt (by positivity) hr).2 this


/-- one term of the sum is eventually at most `(γ/2)` times the corresponding term of `log m!` -/
lemma sqrt_log_le {γ : ℝ} (hγ : 0 < γ) {j : ℕ} (hj1 : 1 ≤ j)
    (hj : 8 / γ ^ 2 ≤ Real.log ((j : ℝ) + 1)) :
    Real.sqrt (Real.log ((j : ℝ) + 2)) ≤ γ / 2 * Real.log ((j : ℝ) + 1) := by
  set b := Real.log ((j : ℝ) + 1) with hb
  have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have h1 : Real.log ((j : ℝ) + 2) ≤ 2 * b := by
    rw [hb, ← Real.log_rpow (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    norm_num
    nlinarith
  have hb0 : 0 ≤ b := le_trans (by positivity) hj
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, h1.trans ?_⟩
  have hg2 : 0 < γ ^ 2 := by positivity
  have : 8 ≤ γ ^ 2 * b := by rwa [div_le_iff₀ hg2, mul_comm] at hj
  nlinarith [mul_nonneg hb0 hb0]

/-- `Σ_{j ≤ m} √log(j+1) = o(log m!)` -/
lemma perfSum_le_eventually {γ : ℝ} (hγ : 0 < γ) :
    ∃ M : ℕ, ∀ m ≥ M, perfSum m ≤ γ * Real.log (perfEps m)⁻¹ := by
  obtain ⟨J, hJ1, hJ⟩ : ∃ J : ℕ, 1 ≤ J ∧ ∀ j ≥ J, 8 / γ ^ 2 ≤ Real.log ((j : ℝ) + 1) := by
    obtain ⟨J, hJ⟩ := (tendsto_atTop.1 (Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)) (8 / γ ^ 2)).exists_forall_of_atTop
    exact ⟨max J 1, le_max_right _ _, fun j hj => hJ j ((le_max_left _ _).trans hj)⟩
  set SJ := perfSum J with hSJ
  have hlogfac : ∀ m : ℕ, 1 ≤ m → Real.log (m : ℝ) ≤ Real.log (perfEps m)⁻¹ := by
    intro m hm
    rw [perfEps_inv_eq]
    exact Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast Nat.self_le_factorial m)
  obtain ⟨M₁, hM₁⟩ : ∃ M₁ : ℕ, ∀ m ≥ M₁, 2 * SJ / γ ≤ Real.log (m : ℝ) := by
    obtain ⟨M₁, h⟩ := (tendsto_atTop.1 (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      (2 * SJ / γ)).exists_forall_of_atTop
    exact ⟨M₁, fun m hm => h m hm⟩
  refine ⟨max (max J M₁) 1, fun m hm => ?_⟩
  have hmJ : J ≤ m := (le_max_left _ _).trans ((le_max_left _ _).trans hm)
  have hmM : M₁ ≤ m := (le_max_right _ _).trans ((le_max_left _ _).trans hm)
  have hm1 : 1 ≤ m := (le_max_right _ _).trans hm
  have hsplit : perfSum m = SJ + ∑ j ∈ Finset.Ico J m, Real.sqrt (Real.log ((j : ℝ) + 2)) := by
    rw [hSJ]; unfold perfSum
    rw [Finset.sum_range_add_sum_Ico _ hmJ]
  have htail : ∑ j ∈ Finset.Ico J m, Real.sqrt (Real.log ((j : ℝ) + 2)) ≤
      γ / 2 * Real.log (perfEps m)⁻¹ := by
    calc ∑ j ∈ Finset.Ico J m, Real.sqrt (Real.log ((j : ℝ) + 2))
        ≤ ∑ j ∈ Finset.Ico J m, γ / 2 * Real.log ((j : ℝ) + 1) :=
          Finset.sum_le_sum fun j hj =>
            sqrt_log_le hγ (hJ1.trans (Finset.mem_Ico.1 hj).1) (hJ j (Finset.mem_Ico.1 hj).1)
      _ = γ / 2 * ∑ j ∈ Finset.Ico J m, Real.log ((j : ℝ) + 1) := by rw [Finset.mul_sum]
      _ ≤ γ / 2 * ∑ j ∈ Finset.range m, Real.log ((j : ℝ) + 1) := by
          gcongr
          · intro j _ _
            exact Real.log_nonneg (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
          · intro j hj
            exact Finset.mem_range.2 (Finset.mem_Ico.1 hj).2
      _ = _ := by rw [log_perfEps_inv]
  have hSJle : SJ ≤ γ / 2 * Real.log (perfEps m)⁻¹ := by
    have h := (hM₁ m hmM).trans (hlogfac m hm1)
    rw [div_le_iff₀ hγ] at h
    nlinarith
  rw [hsplit]; linarith

/-- the telescoped tolerance on the event `E^n(z)` -/
lemma perfEn_bound {H : ℝ → ℂ → Ω → ℝ} {α : ℝ} {n : ℕ} {z : ℂ} {ω : Ω}
    (hω : ω ∈ perfEn H α n z) {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) {ε : ℝ}
    (hε : ε ∈ Icc (perfEps (m + 1)) (perfEps m)) :
    |H ε z ω - H 1 z ω - α * Real.log ε⁻¹| ≤ perfSum m := by
  have hE : ∀ j, 1 ≤ j → j ≤ n → ω ∈ perfE H α z j := by
    intro j hj1 hjn
    have := hω.2
    simp only [mem_iInter, Finset.mem_Icc] at this
    exact this j ⟨hj1, hjn⟩
  have hT : ∀ k : ℕ, k ≤ n →
      |H (perfEps (k + 1)) z ω - H 1 z ω - α * Real.log (perfEps (k + 1))⁻¹| ≤ perfSum k := by
    intro k
    induction k with
    | zero => intro _; simp [perfEps_one, perfSum_zero]
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have h1 := hE (k + 1) (by omega) hk (perfEps (k + 1 + 1))
        ⟨le_rfl, perfEps_antitone (Nat.le_succ _)⟩
      have e : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
      have hd := perfEps_log_diff (k + 1)
      rw [e] at hd
      replace h1 := h1.trans_eq (by rw [hd])
      rw [perfSum_succ]
      calc _ = |(H (perfEps (k + 1 + 1)) z ω - H (perfEps (k + 1)) z ω -
              α * (Real.log (perfEps (k + 1 + 1))⁻¹ - Real.log (perfEps (k + 1))⁻¹)) +
              (H (perfEps (k + 1)) z ω - H 1 z ω - α * Real.log (perfEps (k + 1))⁻¹)| := by
            congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h1 := hE (k + 1) hm1 hmn ε hε
  have e : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
  have hd := perfEps_log_diff (k + 1)
  rw [e] at hd
  replace h1 := h1.trans_eq (by rw [hd])
  have h2 := hT k (by omega)
  rw [perfSum_succ]
  calc _ = |(H ε z ω - H (perfEps (k + 1)) z ω -
          α * (Real.log ε⁻¹ - Real.log (perfEps (k + 1))⁻¹)) +
          (H (perfEps (k + 1)) z ω - H 1 z ω - α * Real.log (perfEps (k + 1))⁻¹)| := by
        congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

section Approx

variable {H : ℝ → ℂ → Ω → ℝ} {α : ℝ} {A : Set ℂ} {ω : Ω}

lemma norm_sub_le_of_mem_perfSqC {n : ℕ} {z x : ℂ} (hx : x ∈ perfSqC n z) :
    ‖x - z‖ ≤ perfEps n := by
  obtain ⟨h1, h2⟩ := hx
  have := Complex.norm_le_abs_re_add_abs_im (x - z)
  simp only [Complex.sub_re, Complex.sub_im] at this
  linarith

/-- a perfect point is a limit of centres of the squares of the events `E^n(z)`, `n → ∞` -/
lemma perfectPts_approx {x : ℂ} (hx : x ∈ perfectPts H α A ω) (M : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ n ≥ M, ∃ z ∈ perfDstar H α A n ω, ‖x - z‖ < r ∧ perfEps n < r := by
  obtain ⟨K₀, hK₀, hK₀r⟩ := exists_perfEps_lt (half_pos hr)
  set k := max (max M 1) K₀ with hk
  have hxk : x ∈ closure (⋃ n ∈ Ici k, ⋃ z ∈ perfDstar H α A n ω, perfSqC n z) := by
    have := mem_iInter₂.1 hx k (show k ∈ Ici 1 from ?_)
    · exact this
    · exact le_trans (le_max_right M 1) (le_max_left _ _)
  rw [Metric.mem_closure_iff] at hxk
  obtain ⟨y, hy, hxy⟩ := hxk (r / 2) (half_pos hr)
  simp only [mem_iUnion, mem_Ici] at hy
  obtain ⟨n, hn, z, hz, hyz⟩ := hy
  have hεn : perfEps n < r / 2 :=
    lt_of_le_of_lt (perfEps_antitone (hn.trans' (le_max_right _ _) : K₀ ≤ n)) hK₀r
  refine ⟨n, (hn.trans' ((le_max_left _ _).trans (le_max_left _ _))), z, hz, ?_, by linarith⟩
  have := norm_sub_le_of_mem_perfSqC hyz
  rw [dist_eq_norm] at hxy
  calc ‖x - z‖ = ‖(x - y) + (y - z)‖ := by ring_nf
    _ ≤ ‖x - y‖ + ‖y - z‖ := norm_add_le _ _
    _ < r := by linarith

end Approx

lemma perfEps_exists_scale {ε : ℝ} (hε : 0 < ε) {M : ℕ} (hεM : ε ≤ perfEps M) :
    ∃ m ≥ M, ε ∈ Icc (perfEps (m + 1)) (perfEps m) := by
  classical
  have hex : ∃ m : ℕ, perfEps m < ε := by
    obtain ⟨M', -, hM'⟩ := exists_perfEps_lt hε
    exact ⟨M', hM'⟩
  set m' := Nat.find hex with hm'
  have hspec : perfEps m' < ε := Nat.find_spec hex
  have hMm' : M < m' := by
    by_contra hcon
    have := perfEps_antitone (not_lt.1 hcon)
    linarith
  obtain ⟨m, hm⟩ : ∃ m, m' = m + 1 := ⟨m' - 1, by omega⟩
  refine ⟨m, by omega, ?_, ?_⟩
  · rw [← hm]; exact hspec.le
  · have := Nat.find_min hex (show m < m' by omega)
    exact (not_lt.1 this)

/-- **Perfect points are thick points** (HMP Lemma 3.2, G-A8, pathwise for every `ω`):
for a closed `A`, `𝒫^α(H, A)(ω) ⊆ A ∩ T^α_{H(·,·,ω)}`.  Only the joint continuity of `H` in
`(ε, z)` on `(0,∞) × ℂ` for this fixed `ω` is used. -/
theorem perfectPts_subset_thick {H : ℝ → ℂ → Ω → ℝ} (α : ℝ) {A : Set ℂ} (hA : IsClosed A) (ω : Ω)
    (hcont : ContinuousOn (fun p : ℝ × ℂ => H p.1 p.2 ω) (Ioi 0 ×ˢ univ)) :
    perfectPts H α A ω ⊆ A ∩ thickPts (fun ε z => H ε z ω) α := by
  intro x hx
  have hcz : ∀ ε : ℝ, 0 < ε → ContinuousAt (fun z : ℂ => H ε z ω) x := by
    intro ε hε
    have hc : ContinuousOn (fun z : ℂ => H ε z ω) univ :=
      hcont.comp (continuousOn_const.prodMk continuousOn_id) (fun z _ => ⟨hε, mem_univ _⟩)
    exact hc.continuousAt univ_mem
  refine ⟨?_, ?_⟩
  · rw [← hA.closure_eq, Metric.mem_closure_iff]
    intro r hr
    obtain ⟨M, -, hM⟩ := exists_perfEps_lt (half_pos hr)
    obtain ⟨n, hn, z, hz, hxz, -⟩ := perfectPts_approx hx M (half_pos hr)
    obtain ⟨-, a, ha, haA⟩ : z ∈ perfGrid n ∧ ∃ a, a ∈ perfSqC n z ∧ a ∈ A := by
      obtain ⟨hz1, a, ha⟩ := hz.1
      exact ⟨hz1, a, ha.1, ha.2⟩
    refine ⟨a, haA, ?_⟩
    have h1 := norm_sub_le_of_mem_perfSqC ha
    have h2 : perfEps n ≤ perfEps M := perfEps_antitone hn
    rw [dist_eq_norm]
    calc ‖x - a‖ = ‖(x - z) - (a - z)‖ := by ring_nf
      _ ≤ ‖x - z‖ + ‖a - z‖ := norm_sub_le _ _
      _ < r := by linarith
  · -- the telescoped bound at `x`
    have hkey : ∀ m : ℕ, 1 ≤ m → ∀ ε ∈ Icc (perfEps (m + 1)) (perfEps m),
        |H ε x ω - H 1 x ω - α * Real.log ε⁻¹| ≤ perfSum m := by
      intro m hm ε hε
      have hεpos : 0 < ε := lt_of_lt_of_le (perfEps_pos _) hε.1
      refine le_of_forall_pos_le_add fun γ hγ => ?_
      obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuousAt_iff.1 (hcz ε hεpos) (γ / 2) (half_pos hγ)
      obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.continuousAt_iff.1 (hcz 1 one_pos) (γ / 2) (half_pos hγ)
      obtain ⟨n, hn, z, hz, hxz, -⟩ := perfectPts_approx hx m (lt_min hδ₁ hδ₂)
      have hzx : dist z x < min δ₁ δ₂ := by rw [dist_comm, dist_eq_norm]; exact hxz
      have e1 := h₁ (hzx.trans_le (min_le_left _ _))
      have e2 := h₂ (hzx.trans_le (min_le_right _ _))
      rw [Real.dist_eq] at e1 e2
      have hb := perfEn_bound hz.2 hm hn hε
      have habs1 := (abs_lt.1 e1)
      have habs2 := (abs_lt.1 e2)
      have habs := abs_le.1 hb
      rw [abs_le]
      constructor <;> nlinarith [habs.1, habs.2, habs1.1, habs1.2, habs2.1, habs2.2]
    show Tendsto (fun ε => H ε x ω / Real.log ε⁻¹) (𝓝[>] 0) (𝓝 α)
    rw [Metric.tendsto_nhds]
    intro γ hγ
    obtain ⟨M₁, hM₁⟩ := perfSum_le_eventually (half_pos hγ)
    obtain ⟨M₂, hM₂⟩ : ∃ M₂ : ℕ, 1 ≤ M₂ ∧ ∀ m ≥ M₂,
        2 * |H 1 x ω| / γ + 1 ≤ Real.log (perfEps m)⁻¹ := by
      obtain ⟨M₂, h⟩ := (tendsto_atTop.1 (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
        (2 * |H 1 x ω| / γ + 1)).exists_forall_of_atTop
      refine ⟨max M₂ 1, le_max_right _ _, fun m hm => (h m ((le_max_left _ _).trans hm)).trans ?_⟩
      rw [perfEps_inv_eq]
      have hm1 : 1 ≤ m := (le_max_right _ _).trans hm
      exact Real.log_le_log (by exact_mod_cast hm1) (by exact_mod_cast Nat.self_le_factorial m)
    set M := max M₁ M₂ with hM
    have hmem : Ioo 0 (perfEps M) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (perfEps_pos M)
    filter_upwards [hmem] with ε hε
    obtain ⟨m, hmM, hεm⟩ := perfEps_exists_scale hε.1 hε.2.le
    have hm1 : 1 ≤ m := hM₂.1.trans ((le_max_right _ _).trans hmM)
    have hkey' := hkey m hm1 ε hεm
    have hsum := hM₁ m ((le_max_left _ _).trans hmM)
    have htm := hM₂.2 m ((le_max_right _ _).trans hmM)
    set L := Real.log ε⁻¹ with hL
    set tm := Real.log (perfEps m)⁻¹ with htm_def
    have hLt : tm ≤ L := by
      refine Real.log_le_log (inv_pos.2 (perfEps_pos m)) ?_
      exact inv_anti₀ hε.1 hεm.2
    have hH1 : 0 ≤ 2 * |H 1 x ω| / γ := by positivity
    have htpos : 0 < tm := by linarith
    have hLpos : 0 < L := lt_of_lt_of_le htpos hLt
    have h2 : |H 1 x ω| < γ / 2 * tm := by
      have : 2 * |H 1 x ω| / γ < tm := by linarith
      rw [div_lt_iff₀ hγ] at this
      nlinarith
    have hbound : |H ε x ω - α * L| ≤ |H 1 x ω| + perfSum m := by
      have : H ε x ω - α * L = (H ε x ω - H 1 x ω - α * L) + H 1 x ω := by ring
      rw [this]
      exact (abs_add_le _ _).trans (by linarith)
    rw [Real.dist_eq]
    have e : H ε x ω / L - α = (H ε x ω - α * L) / L := by field_simp
    rw [e, abs_div, abs_of_pos hLpos, div_lt_iff₀ hLpos]
    have : γ / 2 * tm ≤ γ / 2 * L := by gcongr
    nlinarith

/-- the closed unit square `[0,1]²` -/
def perfUnitSq : Set ℂ := {x | 0 ≤ x.re ∧ x.re ≤ 1 ∧ 0 ≤ x.im ∧ x.im ≤ 1}

lemma isClosed_perfUnitSq : IsClosed perfUnitSq := by
  unfold perfUnitSq
  have h1 : IsClosed {x : ℂ | 0 ≤ x.re} := isClosed_le continuous_const Complex.continuous_re
  have h2 : IsClosed {x : ℂ | x.re ≤ 1} := isClosed_le Complex.continuous_re continuous_const
  have h3 : IsClosed {x : ℂ | 0 ≤ x.im} := isClosed_le continuous_const Complex.continuous_im
  have h4 : IsClosed {x : ℂ | x.im ≤ 1} := isClosed_le Complex.continuous_im continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

lemma perfEps_mul_factorial (n : ℕ) : perfEps n * (n.factorial : ℝ) = 1 := by
  unfold perfEps
  have : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp

/-- the closed squares of grid centres lie in `[0,1]²` -/
lemma perfSqC_subset_unit {n : ℕ} {z : ℂ} (hz : z ∈ perfGrid n) : perfSqC n z ⊆ perfUnitSq := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hz
  have he := perfEps_pos n
  have hn := perfEps_mul_factorial n
  have ha' : (a : ℝ) + 1 ≤ n.factorial := by exact_mod_cast ha
  have hb' : (b : ℝ) + 1 ≤ n.factorial := by exact_mod_cast hb
  rintro x ⟨h1, h2⟩
  simp only at h1 h2
  rw [abs_le] at h1 h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
  · nlinarith
  · nlinarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
  · nlinarith

/-- perfect points lie in the closed unit square -/
theorem perfectPts_subset_unit (H : ℝ → ℂ → Ω → ℝ) (α : ℝ) (A : Set ℂ) (ω : Ω) :
    perfectPts H α A ω ⊆ perfUnitSq := by
  intro x hx
  have h1 := mem_iInter₂.1 hx 1 (mem_Ici.2 le_rfl)
  refine closure_minimal ?_ isClosed_perfUnitSq h1
  intro y hy
  simp only [mem_iUnion] at hy
  obtain ⟨n, -, z, hz, hyz⟩ := hy
  exact perfSqC_subset_unit hz.1.1 hyz

end LQGMetricKPZ.Internal
