module

public import Plaquette.TwigFull
public import Plaquette.PlumHalf
public import Plaquette.WatchCount
public import Plaquette.DimerResult

/-! Uniqueness and exact electronic charge of the dimer ground state. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice Plum
open Mol.Cellar
namespace Dimer
open Crystal Mirror
set_option synthInstance.maxSize 4096

namespace Fold
open Surface
open Crystal (step)
variable {I : Type} [Fintype I] [DecidableEq I]
  {R : Subalgebra ℝ (Op I)} {n d : ℕ} {g : ℝ} {a : Fin n} {b : Cycle d}

open Surface.Phase

theorem conserve (S : Solid n) (g : ℝ) (d : ℕ) :
    Shift (numberHalf _) (actual S g d) 0 := by
  rw [complete]
  exact quiet_sub (Shift.sum fun _ _ => quiet_pocket _ _ _ _)
    (Shift.sum fun _ _ => Shift.sum fun _ _ => (quiet_bus _ _ _ _).smul _)

theorem ground_line (S : Solid n) (hg : 0 < g) (a : Fin n) (b : Cycle d)
    (hd : 0 < d) (he : Even d) : Plum.Half (actual S g d) := by
  have hp := board_push S g a b (fun _ : Unit => (1:ℝ)) hd he hg.le (fun _ => zero_le_one) ()
  rw [board_rate S g a b _ hg.le (fun _ => zero_le_one),one_smul,neg_one_smul,
    S.total hd,sub_eq_add_neg,← neg_smul] at hp
  exact Plum.ground (plan a b) (colors a d) (A := Fold.slab S g a b) (T := panelLink a)
    (r := fun i => g * channelRate S i.2.1 i.2.2.1) (a := -S.baseline d) hp.symm
    (sym_actual S g d) (conserve S g d)
    (fun _ => mul_pos hg (positive_rate S _ _)) (generates S hg a b)

theorem dimer_ground {U D μ t α r ξ ζ : ℝ} (hP : Range n U D μ t α r ξ ζ)
    (hg : 0 < g) (hd : 0 < d) (he : Even d) :
    Plum.Half (h n d U D μ t α r ξ ζ g) := by
  obtain ⟨S,hs,_⟩ := hP.realize
  rw [← hs]
  exact ground_line S hg ⟨0,lt_of_lt_of_le (by decide) S.lower⟩ (0 : Cycle d) hd he

end Fold
end Dimer
end Mol
end Plaquette
