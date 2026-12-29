module

public import Plaquette.DimerMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-! Spatial interchange that swaps the two molecular species and both diagonals. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

namespace Dimer
open Crystal Mirror
open Crystal (step)
set_option synthInstance.maxSize 4096
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n d : ℕ}


namespace Exchange
open Seven (orbital exchange)


def bit : Equiv.Perm Bool := ⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩
def swap (n d : ℕ) : Equiv.Perm (Index n d) := (Equiv.refl _).prodCongr bit
def modes (n d : ℕ) : Equiv.Perm (Sites n d) := (swap n d).prodCongr (orbital exchange)
def move (n d : ℕ) := Wedge.change (modes n d) order order

theorem at_mode (i : Index n d) (t : Bool) (a : Orb) :
    (move n d).push (modeOp t (i,a)) = modeOp t (swap n d i,orbital exchange a) := by
  cases t <;> simp only [move,modeOp,ite_true,Bool.false_eq_true,ite_false,Signed.push_transpose,
    Wedge.up _ order_injective order_injective] <;> rfl

theorem at_raw (i : Index n d) (X : Op Orb) :
    (move n d).push ((raw i).atSite X) =
      (raw (swap n d i)).atSite ((localChange false true).push X) := by
  let L := (move n d).push.comp (raw i).atSite
  let R := (raw (swap n d i)).atSite.comp (localChange false true).push
  have h (a t) : L (act1 t a) = R (act1 t a) := by
    simp only [L,R,AlgHom.comp_apply,raw_act,at_mode,changed_mode,
      show (phase false).val a = 1 from rfl,one_smul]
    rfl
  have he : L = R := fock_ext Fin.val (fun i => h i false) (fun i => h i true)
  exact DFunLike.congr_fun he X

theorem at_pair (x : Grid n d) (i : Bool) :
    (move n d).push (dPlus x i) = dPlus x (!i) := by
  rw [dPlus,at_raw,changed_pair]
  rfl

theorem shift_core (l : Levels) (p : ℝ) (i : Bool) :
    (localChange false true).push (core l.U l.d l.μ l.t l.α p i) =
      core l.U l.d l.μ l.t l.α p (!i) := by
  simp only [core,map_add,map_smul,changed_arms,changed_hub,changed_rep,changed_corners,
    changed_diagonals,changed_auxiliary]
  cases i <;> norm_num [Local.polarity]

theorem at_core (l : Levels) (x : Grid n d) (i : Bool) :
    (move n d).push ((raw (x,i)).atSite (core l.U l.d l.μ l.t l.α (paint x) i)) =
      (raw (x,!i)).atSite (core l.U l.d l.μ l.t l.α (paint x) (!i)) := by
  rw [at_raw,shift_core]
  rfl

theorem cores (l : Levels) (n d : ℕ) :
    (move n d).push (h0 n d l.U l.d l.μ l.t l.α) = h0 n d l.U l.d l.μ l.t l.α := by
  rw [h0,map_sum]
  apply Fintype.sum_equiv (swap n d)
  rintro ⟨x,i⟩
  exact at_core l x i

end Exchange

end Dimer
end Mol
end Plaquette
