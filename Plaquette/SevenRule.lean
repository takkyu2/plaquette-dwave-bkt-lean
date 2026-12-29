module

public import Plaquette.SevenWord
public import Plaquette.Estimate
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

/-! Creation matrices on the fourteen spin orbitals of the seven-site molecule, in two groups
ordered A₀,A₁,B₀,B₁,a,b,c. -/

@[expose] public section
noncomputable section

open Matrix Finset
namespace Plaquette
namespace Seven

open Sparse

structure Rule where
  mat : Op Orb
  row : Word → Rw
  correct : ∀ (x : Vec) (s : Word), readV (mat *ᵥ x) s = run (row s) (readV x)

def up (i : Orb) : Rule := ⟨create Fin.val i, minus i,read_create i⟩
def down (i : Orb) : Rule := ⟨(create Fin.val i)ᵀ, plus i, read_ann i⟩

def Rule.add (r t : Rule) : Rule where
  mat := r.mat + t.mat
  row s := r.row s ++ t.row s
  correct x s := by rw [add_mulVec, run_append, ← r.correct,← t.correct]; rfl

def Rule.mul (r t : Rule) : Rule where
  mat := r.mat * t.mat
  row s := subst (r.row s) t.row
  correct x s := by
    rw [← mulVec_mulVec, r.correct,run_subst]
    exact congrArg _ (funext (t.correct x))

def Rule.times (z : ℤ) (r : Rule) : Rule where
  mat := (z : ℝ) • r.mat
  row s := scale z (r.row s)
  correct x s := by rw [smul_mulVec, run_scale, ← r.correct]; rfl

theorem Rule.times_mat (z : ℤ) (r : Rule) : (Rule.times z r).mat = (z : ℝ) • r.mat := rfl

def slot (j : Fin 7) (b : Bool) : Orb :=
  if b then ⟨j.val+7,by omega⟩ else ⟨j.val,by omega⟩

theorem slot_injective : Function.Injective (Function.uncurry slot) := by
  intro ⟨i,b⟩ ⟨j,c⟩ h
  cases b <;> cases c <;> simp [slot,Fin.ext_iff] at * <;> omega

def transferAt (i j : Fin 7) (b : Bool) : Rule :=
  (up (slot j b)).mul (down (slot i b))

def transfer2 (i j : Fin 7) : Rule := (transferAt i j false).add (transferAt i j true)

def occAt (i : Fin 7) (b : Bool) : Rule := transferAt i i b

theorem occAt_num (i : Fin 7) (b : Bool) : (occAt i b).mat = number (slot i b) :=
  occupancy Fin.val _

theorem tr2_eq (i j : Fin 7) :
    (transfer2 i j).mat = ∑ b, hop Fin.val (slot j b) (slot i b) := by
  rw [Fintype.sum_bool,add_comm]
  rfl

theorem tr2_flip (i j : Fin 7) : (transfer2 i j).matᵀ = (transfer2 j i).mat := by
  simp only [tr2_eq,transpose_sum,hop,transpose_mul,transpose_transpose]


def link (i j : Fin 7) : Rule :=
  Rule.times (-1) ((transfer2 i j).add (transfer2 j i))

def arms := ((link 0 4).add (link 1 4)).add ((link 2 5).add (link 3 5))
def hub := ((link 0 6).add (link 1 6)).add ((link 2 6).add (link 3 6))
def diagonals := (link 0 1).add ((link 2 3).times (-1))

def repulsionAt (i : Fin 7) : Rule :=
  ((Rule.times 2 ((occAt i false).mul (occAt i true)))).add
    (Rule.times (-1) ((occAt i false).add (occAt i true)))

def allAt (R : Fin 7 → Rule) : Rule :=
  (((R 0).add (R 1)).add ((R 2).add (R 3))).add (((R 4).add (R 5)).add (R 6))
def repulsion := allAt repulsionAt

def nSite (i : Fin 7) : Rule := (occAt i false).add (occAt i true)
def corners := ((nSite 0).add (nSite 1)).add
    (Rule.times (-1) ((nSite 2).add (nSite 3)))
def auxiliary := (nSite 4).add (Rule.times (-1) (nSite 5))

def h (U d μ t α : ℝ) : Op Orb :=
  (U/2) • repulsion.mat + arms.mat + t • hub.mat +
  d • diagonals.mat + μ • corners.mat + α • auxiliary.mat

def center : Rule := (Rule.times 1000 ((repulsion.add arms).add hub)).add (Rule.times 517 diagonals)

theorem link_eq (i j : Fin 7) :
    (link i j).mat = -both (∑ b, hop Fin.val (slot j b) (slot i b)) := by
  rw [link,Rule.times_mat]
  simp only [Rule.add,both,← tr2_eq,tr2_flip]
  norm_num [add_comm]

theorem allAt_eq (r : Fin 7 → Rule) :
    (allAt r).mat = ∑ i, (r i).mat := by
  simp [allAt,Rule.add,Fin.sum_univ_succ,add_assoc]

theorem repulsion_eq : repulsion.mat =
    ∑ i, ((2 : ℝ) • (number (slot i false) * number (slot i true)) -
      (number (slot i false) + number (slot i true))) := by
  rw [repulsion,allAt_eq]
  simp [repulsionAt,Rule.add,Rule.times,Rule.mul,occAt_num,sub_eq_add_neg,two_smul,add_comm]

theorem center_eq : center.mat = (1000 : ℝ) • h 2 (517/1000) 0 1 0 := by
  simp only [center,Rule.add,Rule.times,h,Int.cast_ofNat]
  norm_num
  module

end Seven
end Plaquette
