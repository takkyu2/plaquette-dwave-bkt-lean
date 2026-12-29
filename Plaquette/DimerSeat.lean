module

public import Plaquette.DimerLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Complete 28-mode cells and their oriented representations in the electronic Fock algebra. -/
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


abbrev Sites (n d : ℕ) := Index n d × Orb
abbrev Box (n d : ℕ) := Fock (Sites n d)

def atMol (i : Index n d) : Orb ↪ Sites n d := ⟨fun a => (i,a),fun _ _ h => congrArg Prod.snd h⟩
def raw (i : Index n d) := install (atMol i) false
def sideAt (i : Index n d) := xor (negative i.1) i.2
def turnAt (i : Index n d) := localChange (negative i.1) (sideAt i)

def seat (i : Index n d) : Rep (Box n d) where
  side := sideAt i
  atSite := (raw i).atSite.comp (turnAt i).push
  tr := by intro X; simp only [AlgHom.comp_apply,Signed.push_transpose,Rep.tr]

theorem seated (i : Index n d) (X : Op Orb) :
    (seat i).atSite X = (raw i).atSite ((turnAt i).push X) := rfl

theorem seated_back (i : Index n d) (X : Op Orb) :
    ∃ Y, (seat i).atSite Y = (raw i).atSite X := by
  let r := turnAt i
  let Y : Op Orb := Matrix.of fun a b => r.phase a * r.phase b * X (r.perm a) (r.perm b)
  have he : r.conjugate Y = X := by
    apply r.ext
    intro a b
    rw [r.entry]
    change r.phase a * r.phase b * (r.phase a * r.phase b * _) = _
    rw [← mul_assoc,mul_mul_mul_comm,r.sq,r.sq,one_mul,one_mul]
  exact ⟨Y,congrArg (raw i).atSite he⟩

theorem raw_act (i : Index n d) (t : Bool) (a : Orb) :
    (raw i).atSite (act1 t a) = modeOp t (i,a) := install_act _ _ _ _

theorem seat_act (i : Index n d) (t : Bool) (a : Orb) :
    (seat i).atSite (act1 t a) =
      (phase (negative i.1)).val a • modeOp t (i,Seven.orbital (switch (sideAt i)) a) := by
  rw [seated,turnAt,changed_mode,map_smul,raw_act]

theorem apart_raw : Gem.Split (raw (n:=n) (d:=d)) := by
  intro i j h a b t u
  rw [raw_act,raw_act]
  exact anti_mode _ _ (fun e => h (congrArg Prod.fst e))

theorem apart_seat : Gem.Split (seat (n:=n) (d:=d)) := by
  intro i j h a b t u
  rw [seat_act,seat_act,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul]
  rw [anti_mode t u (show (i,Seven.orbital (switch (sideAt i)) a) ≠
    (j,Seven.orbital (switch (sideAt j)) b) from fun e => h (congrArg Prod.fst e))]
  rw [smul_neg,smul_neg,smul_comm]

theorem seat_number (i : Index n d) : (seat i).atSite numberOp = (raw i).atSite numberOp := by
  rw [seated,turnAt,changed_number]

theorem seat_pair (i : Index n d) : (seat i).atSite pairD = (raw i).atSite pairD := by
  rw [seated,turnAt,changed_pair]

theorem seat_field (i : Index n d) (j : Channel) (t : Bool) :
    (seat i).atSite (field (seat i) j t) = (raw i).atSite (arm j.1 j.2 t) := by
  rw [seated,turnAt,field,show (seat i).side = sideAt i from rfl,changed_arm]

theorem seat_h (i : Index n d) (U d μ t α : ℝ) :
    (seat i).atSite (Seven.h U d μ t α) =
      (raw i).atSite (core U d μ t α (paint i.1) i.2) := by
  rw [seated,turnAt,sideAt,changed_h,negative_eq]

end Dimer
end Mol
end Plaquette
