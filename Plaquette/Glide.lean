module

public import Plaquette.Relocation
public import Plaquette.StarGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! One lattice step is a symmetry when combined with holes and an axis-dependent gauge. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Crystal
open Tensor Local Plaquette.Lattice Mirror
set_option synthInstance.maxSize 4096


variable {n d M : ℕ}


variable {A P E : Type} [Fintype A] [DecidableEq A] [Fintype P] [Fintype E]
  (a : Fin n)

def modulate (A : Type) (a : Fin n) (d : ℕ) : Signs (Modes n d A) :=
  ⟨fun p => symbol (a.val+1) p.1,fun _ => symbol_sq _ _⟩

def moved (A : Type) (a : Fin n) (d : ℕ) : Modes n d A ≃ Modes n d A :=
  (advance a d).prodCongr (.refl A)

omit [Fintype A] [DecidableEq A] in
theorem moved_at (x : Grid n d) (v : A) : moved A a d (x,v) = (step a x,v) := rfl

theorem sym_tone (x : Grid n d) : paint (step a x) = -paint x :=
  symbol_toggle _ a (fun j hj => by rw [step,ite_eq_right hj])
    (by rw [step,ite_eq_left rfl,tone_next]) a.isLt

theorem anti_sign (i : Fin n) (x : Grid n d) :
    -(symbol (a.val+1) (step i x) * symbol (a.val+1) x) * direction i x =
      direction i (step a x) := by
  rw [transverse]
  by_cases h : a.val < i.val
  · rw [symbol_independent _ i (fun j hj => by rw [step,ite_eq_right hj]) h,
      symbol_sq,neg_mul,one_mul,ite_eq_left h]
  · rw [symbol_toggle _ i (fun j hj => by rw [step,ite_eq_right hj])
      (by rw [step,ite_eq_left rfl,tone_next]) (by omega),neg_mul (symbol _ _),symbol_sq,neg_neg,one_mul,
      ite_eq_right h]

theorem step_switch (i : Fin n) (x : Grid n d) :
    step a (step i x) = step i (step a x) := by
  funext j
  simp only [step]
  split_ifs <;> rfl

variable (u : UnitCell A P E) (g : ℝ) (hu : ∀ j, (u.localEdge j).1 ≠ (u.localEdge j).2)

include hu in
theorem moved_home (x : Grid n d) :
    relocate (modulate A a d) (moved A a d) (home u x) = home u (step a x) := by
  have hh (j : E) : (x,(u.localEdge j).1) ≠ (x,(u.localEdge j).2) :=
    fun eq => hu j (congrArg Prod.snd eq)
  simp only [home,map_add,map_sum,relocate_hub,moved_at,map_smul,fun j =>
    relocate_corr (modulate A a d) (moved A a d) (hh j)]
  simp only [modulate,symbol_sq,sym_tone,
    neg_smul,one_smul,smul_neg,neg_mul]

theorem moved_near (i : Fin n) (x : Grid n d) :
    relocate (modulate A a d) (moved A a d) (near A g i x) = near A g i (step a x) := by
  rw [near,near,map_sum]
  refine sum_congr rfl fun v _ => ?_
  have hh : (step i x,v) ≠ (x,v) := fun eq => step_ne i x (congrArg Prod.fst eq)
  rw [map_smul,relocate_corr _ _ hh,smul_smul,moved_at,moved_at,step_switch]
  congr 1
  change g * direction i x * (-(symbol (a.val+1) (step i x) * symbol (a.val+1) x)) = _
  rw [mul_assoc,mul_comm (direction i x),anti_sign]

include hu in
theorem moved_plain (d : ℕ) :
    relocate (modulate A a d) (moved A a d) (plain u g n d) = plain u g n d := by
  have hh := Equiv.sum_comp (advance a d) (home u)
  have hl (i : Fin n) := Equiv.sum_comp (advance a d) (near A g i)
  simp only [plain,map_neg,map_add,map_sum,moved_home a u hu,moved_near]
  exact congrArg Neg.neg (congrArg₂ (· + ·) hh (sum_congr rfl fun i _ => hl i))

end Crystal
end Plaquette
