module

public import Plaquette.RootCommon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The zero-current projection and grand trace have the same limiting pressure. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Track
open Cellar Wire Square Beads Harmonic
variable {n r m q : ℕ} {a b : Bool} {x y : Site n} {i j : Fin (r+1)}

variable {e f : Bond n} {p t : Leg n r} {u v : Point n r}

variable (hr : 2 ≤ r) {w : Freq (Leg n r)} {z : Current n}

open Matrix Tensor Plaquette.Lattice Crown
set_option synthInstance.maxSize 4096
variable (hm : 2*q+1 < m+1) (P : Tuning) {g lam U d μ : ℝ} {i₀ j₀ : Copy m}

variable {δ R₀ σ ε X₀ a₀ : ℝ} {P : Tuning}
  (hP : Regular P (Label m) (ShiftSet q) δ R₀ σ)
  (F : Point n r → ℕ → Copy m)

open Filter Topology Coarse.Choices Seed.Coat Veil
variable {c : ℕ} {γ β : ℝ} {l : Local.Levels} {l₀ : ℝ}

open Flux
variable {B : Provision c r m q} (h : Window P B σ)

namespace Tide
open Angular


open Cellar.Wire.Vapor
variable {s s' : ℝ}

variable {k : ℕ} {T v ρ x₀ y₀ : ℝ} {f : ℕ → Copy m}

def protectedLog (P : Tuning) (n r m q : ℕ) := Real.log (zero P n r m q) / (16*size n r m)
def projectCost (p : ℝ) := |Real.log (bottom p)| + |Real.log (top p)|

include h in
theorem project_error (hn : Large (expense P r m q) n r m) :
    |Real.log (zero P n r m q) - Real.log (weight P n r m q)| ≤
      projectCost (expense P r m q) := by
  have hv := (central h hn.error)
  have hl := Real.log_le_log (mul_pos (down _) (pos ..)) hv.1
  have hu := Real.log_le_log (valid_zero h hn) hv.2
  rw [Real.log_mul (down _).ne' (pos ..).ne'] at hl
  rw [Real.log_mul (up _).ne' (pos ..).ne'] at hu
  rw [abs_le,projectCost]
  constructor <;> linarith [abs_nonneg (Real.log (bottom (expense P r m q))),
    neg_le_abs (Real.log (bottom (expense P r m q))),
    abs_nonneg (Real.log (top (expense P r m q))),le_abs_self (Real.log (top (expense P r m q)))]

include h in
theorem protected_limit :
    Stem.Limit (fun n => protectedLog P n r m q) := by
  obtain ⟨f,_,hf⟩ := Crown.reserve (J:=Label m) (false,0) (enough_labels h.ok)
  let A (n : ℕ) := activity (n:=n) h.length B.population (fun _ => f) P
  have hb := Rain.reserve h
  have ha (n : ℕ) : Arbor.Costed (Track.width P c) (A n) :=
    (h.path_ready f hf (Stem.near_self (h.rate.trans (by linarith [h.rate.pos])))).cost h.rate hb
  obtain ⟨z,hz⟩ := Stem.pressure_limit (G:=A) h.rate
    (fun _ _ => Graft.square h.length B.population P f) ha
  refine ⟨(fee P r m q+z)/densityFactor r m,?_⟩
  refine ((hz.const_add _).div_const _).congr (fun n => ?_)
  rw [protectedLog,zero_bulk h n hf,Real.log_mul (common_pos h.length h.ok n).ne'
    ((ha n).bulk_pos h.rate).ne',scalar_fee h,size_eq,Arbor.pressure]
  have hp := Flux.side_pos n
  have he : 0 < densityFactor r m := by unfold densityFactor; have := pop_pos (Label m); positivity
  unfold A
  field_simp

end Tide
end Track
end Plaquette
