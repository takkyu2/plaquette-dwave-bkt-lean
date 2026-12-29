module

public import Plaquette.CrystalFold
public import Plaquette.Dirichlet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! The two interior Dirichlet forms and the contribution of the two faces. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crystal
open Surface
set_option synthInstance.maxSize 4096


variable {n d : ℕ}


variable (a : Fin n) (b : Cycle d)

def graft (l r : Half a d → ℝ) (x : Grid n d) :=
  let v := flat a d x
  Sum.elim (fun j => l (j,v.2)) (fun j => r (j,v.2)) ((cycleEq b).symm v.1)

theorem graft_left (l r : Half a d → ℝ) : graft a b l r ∘ cells a b false = l := by
  funext x
  change graft a b l r (cell a ((cycleEq b) (.inl x.1)) x.2) = _
  rw [graft,cell]
  simp only [Equiv.apply_symm_apply,Equiv.symm_apply_apply,Sum.elim_inl]

theorem graft_right (l r : Half a d → ℝ) : graft a b l r ∘ cells a b true = r := by
  funext x
  change graft a b l r (cell a ((cycleEq b) (.inr x.1)) x.2) = _
  rw [graft,cell]
  simp only [Equiv.apply_symm_apply,Equiv.symm_apply_apply,Sum.elim_inr]

def duplicate (f : Grid n d → ℝ) (s : Bool) :=
  graft a b (f ∘ cells a b s) (f ∘ cells a b s)

theorem duplicate_value (f : Grid n d → ℝ) (s : Bool) (x : Grid n d) :
    ∃ y, duplicate a b f s x = f y := by
  unfold duplicate graft
  dsimp only
  cases (cycleEq b).symm ((flat a d x).1) <;> exact ⟨_,rfl⟩

def axialPart (f h : Half a d → ℝ) :=
  ∑ j : Fin d, ∑ t, bondAt f h (j.castSucc,t) (j.succ,t)

def internalDir (f h : Half a d → ℝ) :=
  axialPart a f h + ∑ i : Trans a, ∑ j, ∑ t, bondAt f h (j,t) (j,step i t)

theorem internal_zero (f : Half a d → ℝ) : internalDir a f 0 = 0 := by
  simp [internalDir,axialPart,bondAt]

def jump (f : Grid n d → ℝ) (p : Bool × Crystal.Slice a d) :=
  f (cells a b false (Surface.rim d p)) - f (cells a b true (Surface.rim d p))

def axialAt (f h : Grid n d → ℝ) (z : Cycle d) :=
  ∑ t, bondAt f h (cell a z t) (step a (cell a z t))

theorem axial_split (f h : Grid n d → ℝ) :
    (∑ x, bondAt f h x (step a x)) =
      axialPart a (f ∘ cells a b false) (h ∘ cells a b false) +
      axialPart a (f ∘ cells a b true) (h ∘ cells a b true) +
        ∑ p, jump a b f p * jump a b h p := by
  rw [split_grid a b]
  change (∑ j, axialAt a f h (ahead b j)) + ∑ j, axialAt a f h (Crystal.back b j) = _
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_succ (f := fun j => axialAt a f h (Crystal.back b j))]
  have hr (j : Fin d) (t : Crystal.Slice a d) :
      bondAt f h (cell a (Crystal.back b j.succ) t) (cell a (Crystal.back b j.castSucc) t) =
        bondAt f h (cell a (Crystal.back b j.castSucc) t) (cell a (Crystal.back b j.succ) t) :=
    bond_rev _ _ _ _
  have hw (t : Crystal.Slice a d) : bondAt f h (cell a (Crystal.back b 0) t) (cell a b t) =
      bondAt f h (cell a b t) (cell a (Crystal.back b 0) t) := bond_rev _ _ _ _
  simp only [axialAt,along,next_ahead,next_back,middle,behind,hr,hw]
  simp only [axialPart,jump,cells,Surface.rim,bank,Fintype.sum_prod_type,Fintype.sum_bool,
    Bool.false_eq_true,ite_true,ite_false,in_front,bondAt,Function.comp_apply]
  abel

theorem split_dir (f h : Grid n d → ℝ) :
    dir f h =
      internalDir a (f ∘ cells a b false) (h ∘ cells a b false) +
      internalDir a (f ∘ cells a b true) (h ∘ cells a b true) +
        ∑ p, jump a b f p * jump a b h p := by
  rw [dir,split_axis a,axial_split a b]
  have hu (i : Trans a) : (∑ x, bondAt f h x (step i.val x)) =
      (∑ j, ∑ t, bondAt (f ∘ cells a b false) (h ∘ cells a b false) (j,t) (j,step i t)) +
        ∑ j, ∑ t, bondAt (f ∘ cells a b true) (h ∘ cells a b true) (j,t) (j,step i t) := by
    rw [split_grid a b]
    simp only [across]
    rfl
  simp only [hu,internalDir,Finset.sum_add_distrib]
  abel


end Crystal
end Plaquette
