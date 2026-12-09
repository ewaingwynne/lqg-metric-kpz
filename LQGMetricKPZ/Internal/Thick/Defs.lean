import LQGMetric.Papers.DFGPS.L2_3Tail
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Packet T1: perfect points (GHM15 §4, `ghm15:def-perfect`)

For a version `H` of the circle averages, `α ∈ ℝ`, scales `ε_n = 1/n!`:

* `perfE H α z j` is the event `E_{z,j}` (sup over `ε ∈ [ε_{j+1}, ε_j]` of the drifted increment
  at most `√(log (j+1))`), `perfF H z j` is `F_{z,j}`, and `perfEn H α n z = F_{z,n+1} ∩ ⋂_{j ≤ n} E_{z,j}`.
* squares `S_n(z)`: closed (`perfSqC`, used for `𝒫`) and half-open (`perfSqH`, a partition, used
  for the measures `ν_n`, S3 finding P4); grid centres `perfGrid n` of `[0,1]²`; `perfD`, `perfDstar`;
  perfect points `perfectPts`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set

namespace LQGMetricKPZ.Internal

variable {Ω : Type*}

/-- the scale `ε_n = 1/n!` -/
def perfEps (n : ℕ) : ℝ := ((n.factorial : ℝ))⁻¹

lemma perfEps_pos (n : ℕ) : 0 < perfEps n := by unfold perfEps; positivity

lemma perfEps_succ (n : ℕ) : perfEps (n + 1) = perfEps n / (n + 1) := by
  unfold perfEps; rw [Nat.factorial_succ]; push_cast; field_simp

lemma perfEps_inv_succ (j : ℕ) : (perfEps (j + 1))⁻¹ = ((j : ℝ) + 1) * (perfEps j)⁻¹ := by
  rw [perfEps_succ]; field_simp

/-- `log ε_{j+1}⁻¹ - log ε_j⁻¹ = log (j+1)` -/
lemma perfEps_log_diff (j : ℕ) :
    Real.log (perfEps (j + 1))⁻¹ - Real.log (perfEps j)⁻¹ = Real.log ((j : ℝ) + 1) := by
  rw [perfEps_inv_succ, Real.log_mul (by positivity) (inv_ne_zero (perfEps_pos j).ne')]
  ring

/-- the event `E_{z,j}` -/
def perfE (H : ℝ → ℂ → Ω → ℝ) (α : ℝ) (z : ℂ) (j : ℕ) : Set Ω :=
  {ω | ∀ ε ∈ Icc (perfEps (j + 1)) (perfEps j),
    |H ε z ω - H (perfEps j) z ω - α * (Real.log ε⁻¹ - Real.log (perfEps j)⁻¹)| ≤
      Real.sqrt (Real.log (perfEps (j + 1))⁻¹ - Real.log (perfEps j)⁻¹)}

/-- the event `F_{z,j}` -/
def perfF (H : ℝ → ℂ → Ω → ℝ) (z : ℂ) (j : ℕ) : Set Ω :=
  {ω | ∀ ε ∈ Ioc 0 (perfEps j),
    |H ε z ω - H (perfEps j) z ω| ≤ Real.log ε⁻¹ - Real.log (perfEps j)⁻¹ + 1}

/-- the event `E^n(z) = F_{z,n+1} ∩ ⋂_{1 ≤ j ≤ n} E_{z,j}` -/
def perfEn (H : ℝ → ℂ → Ω → ℝ) (α : ℝ) (n : ℕ) (z : ℂ) : Set Ω :=
  perfF H z (n + 1) ∩ ⋂ j ∈ Finset.Icc 1 n, perfE H α z j

/-- closed square `S_n(z)` of side `ε_n` centred at `z` (used for the perfect points) -/
def perfSqC (n : ℕ) (z : ℂ) : Set ℂ :=
  {x | |x.re - z.re| ≤ perfEps n / 2 ∧ |x.im - z.im| ≤ perfEps n / 2}

/-- half-open square of side `ε_n` centred at `z`: the squares of the grid partition `[0,1)²`
(used for the measures `ν_n`, S3 finding P4) -/
def perfSqH (n : ℕ) (z : ℂ) : Set ℂ :=
  {x | z.re - perfEps n / 2 ≤ x.re ∧ x.re < z.re + perfEps n / 2 ∧
    z.im - perfEps n / 2 ≤ x.im ∧ x.im < z.im + perfEps n / 2}

/-- centres of the `ε_n⁻²` squares of side `ε_n` tiling `[0,1]²` -/
def perfGrid (n : ℕ) : Set ℂ :=
  {z | ∃ a b : ℕ, a < n.factorial ∧ b < n.factorial ∧
    z = ⟨((a : ℝ) + 1 / 2) * perfEps n, ((b : ℝ) + 1 / 2) * perfEps n⟩}

/-- `𝒟_n`: grid centres whose closed square meets `A` -/
def perfD (A : Set ℂ) (n : ℕ) : Set ℂ := {z ∈ perfGrid n | (perfSqC n z ∩ A).Nonempty}

/-- `𝒟_n^*`: those centres for which `E^n(z)` occurs -/
def perfDstar (H : ℝ → ℂ → Ω → ℝ) (α : ℝ) (A : Set ℂ) (n : ℕ) (ω : Ω) : Set ℂ :=
  {z ∈ perfD A n | ω ∈ perfEn H α n z}

/-- the `α`-perfect points `𝒫^α(h, A) = ⋂_k closure ⋃_{n ≥ k} ⋃_{z ∈ 𝒟_n^*} S_n(z)` -/
def perfectPts (H : ℝ → ℂ → Ω → ℝ) (α : ℝ) (A : Set ℂ) (ω : Ω) : Set ℂ :=
  ⋂ k ∈ Ici 1, closure (⋃ n ∈ Ici k, ⋃ z ∈ perfDstar H α A n ω, perfSqC n z)

lemma perfGrid_nonempty (n : ℕ) : (perfGrid n).Nonempty :=
  ⟨_, 0, 0, Nat.factorial_pos n, Nat.factorial_pos n, rfl⟩

end LQGMetricKPZ.Internal
