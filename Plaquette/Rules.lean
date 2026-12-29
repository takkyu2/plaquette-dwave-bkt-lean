module

public import Plaquette.Occupation
public import Plaquette.Estimate
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! One repulsive square, using the same creation operators as the crystal.
A rule carries a verified sparse row evaluator for the purpose of kernel reduction. -/

@[expose] public section
noncomputable section

open Matrix Finset
namespace Plaquette
namespace Local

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

def Rule.four (f : Fin 4 → Rule) : Rule :=
  ((f 0).add (f 1)).add ((f 2).add (f 3))

theorem Rule.sum_four (f : Fin 4 → Rule) :
    (Rule.four f).mat = ∑ i, (f i).mat := by
  simp [Rule.four,Rule.add,Fin.sum_univ_succ,add_assoc]

def slot (j : Fin 4) (b : Bool) : Orb :=
  if b then ⟨j.val+4,by omega⟩ else ⟨j.val,by omega⟩

theorem slot_injective : Function.Injective (Function.uncurry slot) := by
  intro ⟨i,b⟩ ⟨j,c⟩ h
  cases b <;> cases c <;> simp [slot,Fin.ext_iff] at * <;> omega

def transferAt (i j : Fin 4) (b : Bool) : Rule :=
  (up (slot j b)).mul (down (slot i b))

def transfer2 (i j : Fin 4) : Rule := (transferAt i j false).add (transferAt i j true)

def unitEdges : Rule := Rule.times (-1) (Rule.four fun i =>
  (transfer2 i (i+1)).add (transfer2 (i+1) i))

def diagEdges : Rule := Rule.times (-1) (Rule.four fun i => transfer2 i (i+2))

def occAt (i : Fin 4) (b : Bool) : Rule := transferAt i i b

def doubles : Rule := Rule.four (fun i => (occAt i false).mul (occAt i true))
def electrons : Rule := Rule.four (fun i => (occAt i false).add (occAt i true))
def spinUp : Rule := Rule.four (fun i => (up (slot i false)).mul (down (slot i true)))
def spinDown : Rule := Rule.four (fun i => (up (slot i true)).mul (down (slot i false)))

def twoUp (i j : Fin 4) : Rule := (up (slot i false)).mul (up (slot j true))
def pair8 : Rule := Rule.four fun i =>
  Rule.times ((-1)^i.val) ((twoUp i (i+1)).add (twoUp (i+1) i))

def pairD : Op Orb := D Fin.val slot

theorem pairD_eq : pairD = (1/8 : ℝ) • pair8.mat := by
  rw [pair8,Rule.sum_four,pairD,D]
  simp [Rule.times,Rule.add,twoUp,Rule.mul,up,singlet]

theorem occAt_num (i : Fin 4) (b : Bool) : (occAt i b).mat = number (slot i b) :=
  occupancy Fin.val _

theorem doubles_eq : doubles.mat =
    ∑ i, number (slot i false) * number (slot i true) := by
  rw [doubles, Rule.sum_four]
  simp only [Rule.mul,occAt_num]

theorem electrons_eq : electrons.mat =
    ∑ i, (number (slot i false) + number (slot i true)) := by
  rw [electrons,Rule.sum_four]
  simp only [Rule.add,occAt_num]

theorem tr2_eq (i j : Fin 4) :
    (transfer2 i j).mat = ∑ b, hop Fin.val (slot j b) (slot i b) := by
  rw [Fintype.sum_bool,add_comm]
  rfl

theorem tr2_flip (i j : Fin 4) : (transfer2 i j).matᵀ = (transfer2 j i).mat := by
  simp only [tr2_eq,transpose_sum,hop,transpose_mul,transpose_transpose]

theorem unit_eq : unitEdges.mat = -∑ i, both (transfer2 i (i+1)).mat := by
  rw [unitEdges,Rule.times_mat,Rule.sum_four]
  simp [Rule.add,both,tr2_flip]

theorem diag_eq : diagEdges.mat = -(both (transfer2 0 2).mat + both (transfer2 1 3).mat) := by
  rw [diagEdges,Rule.times_mat,Rule.sum_four]
  simp [Fin.sum_univ_succ,both,tr2_flip]
  abel

def bare (U d : ℝ) : Op Orb := unitEdges.mat + d • diagEdges.mat + U • doubles.mat

def localH (U d μ : ℝ) : Op Orb := bare U d - μ • electrons.mat

theorem localH_symm (U d μ : ℝ) : (localH U d μ).IsSymm := by
  rw [localH,bare,unit_eq,diag_eq,doubles_eq,electrons_eq]
  exact IsSymm.sub (IsSymm.add (IsSymm.add
    (IsSymm.neg (symm_sum _ _ fun _ => both_symm _))
    ((IsSymm.add (both_symm _) (both_symm _)).neg.smul _))
    ((symm_sum _ _ fun _ => by
      simp [number,IsSymm,diagonal_mul_diagonal]).smul _))
    ((symm_sum _ _ fun _ => by simp [IsSymm,number]).smul _)

end Local
end Plaquette
