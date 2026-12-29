module

public import Plaquette.RiserThree
public import Plaquette.BankPot
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Spectral projections of the total electron count, with integer indices also outside the physical range. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Charge
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {ι κ J : Type} [Fintype κ] [DecidableEq κ]
  {A B C D X Y W H : CM κ} {K R a b t u v : ℝ} {s : Bool} {z : ℂ}

namespace Ladder
variable {P Q U : CM κ} [Fintype ι] {E : ι × Bool → CM κ}

variable [DecidableEq ι] {j k : ℤ}

def panel (ι : Type) [DecidableEq ι] (j : ℤ) : Op ι :=
  diagonal (fun i => if (i.card:ℤ) = j then 1 else 0)

def pane (ι : Type) [DecidableEq ι] (j : ℤ) : CM (Fock ι) := liftR (panel ι j)

theorem panel_symm (ι : Type) [DecidableEq ι] (j : ℤ) :
    (panel ι j)ᵀ = panel ι j := diagonal_transpose _

theorem panel_sq (ι : Type) [DecidableEq ι] [Fintype ι] (j : ℤ) :
    panel ι j * panel ι j = panel ι j := by
  rw [panel,diagonal_mul_diagonal]
  congr 1; funext i;split <;>simp

theorem panel_move {X : Op ι} (h : Shift (charge fun _ => 1) X (k:ℝ)) (j : ℤ) :
    X * panel ι j = panel ι (j+k) * X := by
  ext i l
  rw [panel,panel,mul_diagonal,diagonal_mul]
  by_cases he : X i l = 0
  · simp [he]
  have hc := h i l he
  simp [charge] at hc
  have hu : (i.card:ℤ) - (l.card:ℤ) = k := by exact_mod_cast hc
  simp only [show ((i.card:ℤ) = j+k) ↔ ((l.card:ℤ) = j) by omega]
  rw [mul_comm]

theorem pane_move {X : Op ι} (h : Shift (charge fun _ => 1) X (k:ℝ)) (j : ℤ) :
    liftR X * pane ι j = pane ι (j+k) * liftR X := by
  rw [pane,pane,← liftR_mul,← liftR_mul,panel_move h]

theorem pane_commute {X : Op ι} (h : Shift (charge fun _ => 1) X 0) (j : ℤ) :
    Commute (pane ι j) (liftR X) := by
  simpa [Commute,SemiconjBy] using (pane_move (k:=0) (X:=X) (by simpa using h) j).symm

theorem gate {H : CM (Fock ι)} (h : Commute (pane ι j) H) : Gate H (pane ι j) :=
  ⟨h,by rw [pane,real_adjoint,panel_symm],by rw [pane,← liftR_mul,panel_sq]⟩

end Ladder
end Charge
end Plaquette
