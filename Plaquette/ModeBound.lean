module

public import Plaquette.Draw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A majorant for every dual integer at once. Constants here are allowed to depend on the fixed torus and the fixed real current. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seed
open scoped Classical
open Matrix Finset Test Polymer Coarse
open Height hiding flat
variable {n j k : ℕ} {X Y : Label n} {o x y : Site n} {s h b p q r : ℝ}
    {I J : Flow n} {ψ φ : Face n} {m : Site n → ℤ}

open Coarse.Choices
variable {α β : Type} {a z : ℝ} {U : Finset ℤ} {T : ℝ → ℝ}
  {S : Set ℝ} {i : ℕ} {l : Bool} {π₀ : Picture n}

namespace Circuit
open Pool Coarse.Background Harmonic
variable {C : Circuit n α} {f g : α → ℝ} {σ : Equiv.Perm α} {ε : ℝ}

open Filter Topology
variable {u : ℕ → ℝ} {e : ℕ → ℕ} {w : Winding}

theorem bound_mode (ha : 0 < a) (I : Flow n) (φ : Face n) (A : Flow n) :
    ∃ F : (Site n → ℤ) → ℝ, Summable F ∧
      ∀ s, a ≤ s → ∀ m, ‖onScale s I φ A 0 m‖ ≤ F m := by
  let r := (2*Real.pi*a)^2/32
  have hr : 0 < r := by unfold r;positivity
  refine ⟨_,((Jacobi.decay_sum (Site n)).mul_left (Real.exp (∑ _ : Site n, 1/r))).mul_left
    (Real.exp (|edge A I|/a^2)),fun s hs m => ?_⟩
  rw [onScale,norm_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (close_le ..) (norm_nonneg _)) ?_
  rw [initial_decay]
  refine mul_le_mul (Real.exp_le_exp.mpr (le_trans
      (div_le_div_of_nonneg_right (le_abs_self _) (sq_nonneg _))
      (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by gcongr)))) ?_
    (Real.exp_pos _).le (Real.exp_pos _).le
  rw [Jacobi.decay,← Real.exp_add,Real.exp_le_exp,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have he : r ≤ (2*Real.pi*s)^2/32 := by unfold r;gcongr
  have hh := Jacobi.scalar_loss hr 0 (m x:ℝ)
  rw [add_zero,abs_zero,zero_add] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right he (sq_nonneg (m x:ℝ))]

theorem eventually_grid [Fintype α] [DecidableEq α] (he : Tendsto e atTop atTop)
    (m : α → ℤ) : ∀ᶠ j in atTop, m ∈ grid α (e j) := by
  simp only [mem_grid,eventually_all]
  intro x
  filter_upwards [he.eventually (eventually_ge_atTop (m x).natAbs)] with j hj
  exact (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.mpr hj)

theorem grid_limit [Fintype α] [DecidableEq α] (he : Tendsto e atTop atTop)
    {F : (α → ℤ) → ℝ} (hs : Summable F) {v : ℕ → (α → ℤ) → ℂ} {w : (α → ℤ) → ℂ}
    (h : ∀ j m, ‖v j m‖ ≤ F m) (ht : ∀ m, Tendsto (fun j => v j m) atTop (𝓝 (w m))) :
    Tendsto (fun j => ∑ m ∈ grid α (e j), v j m) atTop (𝓝 (∑' m, w m)) := by
  let y (j : ℕ) (m : α → ℤ) := if m ∈ grid α (e j) then v j m else 0
  have hy (j : ℕ) : (∑' m, y j m) = ∑ m ∈ grid α (e j), v j m := by
    rw [tsum_eq_sum (s:=grid α (e j)) (fun m hm => ite_eq_right hm)]
    exact sum_congr rfl fun m hm => ite_eq_left hm
  simp_rw [← hy]
  refine tendsto_tsum_of_dominated_convergence hs (fun m => (ht m).congr' ?_)
    (Eventually.of_forall fun j m => ?_)
  · exact (eventually_grid he m).mono (fun _ hm => (ite_eq_left hm).symm)
  unfold y
  split
  · exact h _ _
  rw [norm_zero];exact (norm_nonneg _).trans (h j m)

end Circuit

end Seed
end Plaquette
