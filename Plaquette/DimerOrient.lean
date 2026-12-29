module

public import Plaquette.DimerFrame
public import Plaquette.MolInstall
public import Plaquette.MolGridH
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! The exact signed permutation from the (++) one-molecule coordinates to (p,σ). -/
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


open Seven (slot orbital orbital_slot convert convert_up convert_num signs exchange pole)
open Seven.Prism (orbitalAt)

def allOne : Signs Orb where
  val _ := 1
  sq _ := one_mul _

def phase (p : Bool) : Signs Orb := if p then signs else allOne
def switch (b : Bool) : Equiv.Perm (Fin 7) := if b then exchange else Equiv.refl _
def localChange (p b : Bool) :=
  (convert (phase p) (orbital (switch b))).chain (convert allOne (Equiv.refl Orb))

theorem changed_up (p b : Bool) (i : Orb) :
    (localChange p b).push (create Fin.val i) =
      (phase p).val i • create Fin.val (orbital (switch b) i) := by
  rw [localChange,Signed.push_chain,convert_up,map_smul,Signed.push_transpose,
    convert_up,Equiv.refl_apply,show allOne.val _ = 1 from rfl,one_smul,transpose_transpose]

theorem changed_mode (p b t : Bool) (i : Orb) :
    (localChange p b).push (act1 t i) =
      (phase p).val i • act1 t (orbital (switch b) i) := by
  cases t <;> simp only [act1,C,ite_true,Bool.false_eq_true,ite_false,Signed.push_transpose,
    changed_up,transpose_smul]

theorem changed_num (p b : Bool) (i : Orb) :
    (localChange p b).push (number i) = number (orbital (switch b) i) := by
  rw [localChange,Signed.push_chain,convert_num,map_sub,map_one,convert_num,Equiv.refl_apply,
    sub_sub_cancel]

theorem changed_link (p b : Bool) (i j : Fin 7) :
    (localChange p b).push (Seven.link i j).mat =
      ((if p then pole i else 1)*(if p then pole j else 1)) •
        (Seven.link (switch b i) (switch b j)).mat := by
  have hp (k : Fin 7) (t : Bool) : (phase p).val (slot k t) = if p then pole k else 1 := by
    cases p
    · rfl
    exact Seven.signs_eq k t
  simp only [Seven.link_eq,both,map_neg,map_add,Signed.push_transpose,map_sum,hop,
    map_mul,changed_up,orbital_slot,hp,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,← Finset.smul_sum,← smul_add,smul_neg]

theorem changed_rep (p b : Bool) :
    (localChange p b).push Seven.repulsion.mat = Seven.repulsion.mat := by
  rw [Seven.repulsion_eq,map_sum]
  apply Fintype.sum_equiv (switch b)
  intro i
  simp only [map_sub,map_add,map_smul,map_mul,changed_num,orbital_slot]

theorem changed_number (p b : Bool) :
    (localChange p b).push numberOp = numberOp := by
  rw [occ_sum,map_sum]
  apply Fintype.sum_equiv (switch b)
  intro i
  simp only [occ,map_add,changed_num,orbital_slot]

theorem switched_tip (b j v : Bool) : switch b (Seven.Prism.tip (orbitalAt b j) v) = Seven.Prism.tip j v := by
  cases b <;> cases j <;> cases v <;> decide

theorem changed_arm (p b j a t : Bool) :
    (localChange p b).push (arm (orbitalAt b j) a t) = arm j a t := by
  have hp (i v : Bool) : (phase p).val (slot (Seven.Prism.tip i v) a) = 1 := by
    cases p
    · rfl
    change signs.val _ = 1
    rw [Seven.signs_eq]
    cases i <;> cases v <;> rfl
  simp only [arm_eq,pinEnd,map_sub,changed_mode,orbital_slot,switched_tip,hp,one_smul]

theorem changed_pair (p b : Bool) : (localChange p b).push pairD = pairD := by
  have he (j a : Bool) :
      (localChange p b).push (Seven.Prism.F (orbitalAt b j) a) = Seven.Prism.F j a :=
    changed_arm p b j a false
  have hh (j a : Bool) : (localChange p b).push (Seven.Prism.F j a) =
      Seven.Prism.F (orbitalAt b j) a := by
    have hf := he (orbitalAt b j) a
    rwa [show orbitalAt b (orbitalAt b j) = j by cases b <;> simp [orbitalAt]] at hf
  simp only [pairD,Seven.Prism.odd_form,map_smul,map_add,map_mul,hh]
  cases b
  · rfl
  rw [add_comm]
  rfl

end Dimer
end Mol
end Plaquette
