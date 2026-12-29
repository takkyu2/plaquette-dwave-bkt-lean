module

public import Plaquette.EnergyLaw
public import Plaquette.Crystal64
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Weak-bond incidence in the real crystal in dimensions up to three. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Crystal
open Tensor Local Plaquette.Lattice Mirror
set_option synthInstance.maxSize 4096


variable {n d M : ℕ}


abbrev Piece (n d M : ℕ) := Grid n d × Fin M
abbrev Strut (n d M : ℕ) := (Grid n d × Pair M) ⊕ (Fin n × Grid n d × Fin M)
abbrev Full (n d M : ℕ) := Modes n d (Tile M)

def start : Strut n d M → Piece n d M
  | .inl (x,k) => (x,k.val.1)
  | .inr (_,x,i) => (x,i)

def finish : Strut n d M → Piece n d M
  | .inl (x,k) => (x,k.val.2)
  | .inr (a,x,i) => (step a x,i)

def mark : Strut n d M → ℝ
  | .inl (x,_) => paint x
  | .inr (a,x,_) => direction a x

theorem mark_sq (e : Strut n d M) : mark e * mark e = 1 := by
  rcases e with ⟨x,k⟩|⟨a,x,i⟩ <;> exact symbol_sq _ _

theorem strut_ne (e : Strut n d M) : start e ≠ finish e := by
  rcases e with ⟨x,k⟩|⟨a,x,i⟩
  · exact fun h => k.property.ne (congrArg Prod.snd h)
  · exact fun h => step_ne a x (congrArg Prod.fst h.symm)

theorem axis_injective (x : Grid n d) : Function.Injective (fun a => step a x) := by
  intro a b he
  by_contra h
  have ht := congrFun he a
  simp only [step,ite_eq_right h,ite_true] at ht
  exact next_ne _ ht

theorem no_two (hd : 0 < d) (a b : Fin n) (x : Grid n d) : step b (step a x) ≠ x := by
  intro he
  have ht := congrFun he a
  simp only [step,ite_true] at ht
  by_cases h : a = b
  · rw [ite_eq_left h,add_assoc] at ht
    have hf : ((2:ℕ) : Cycle d) = 0 := by
      rw [Nat.cast_ofNat,← one_add_one_eq_two]
      exact add_left_cancel (ht.trans (add_zero _).symm)
    have hh := congrArg ZMod.val hf
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega),ZMod.val_zero] at hh
    contradiction
  · rw [ite_eq_right h] at ht
    exact next_ne _ ht

theorem strut_inj {e f : Strut n d M} (hl : start e = start f) (hr : finish e = finish f) : e = f := by
  rcases e with ⟨x,k⟩|⟨a,x,i⟩ <;> rcases f with ⟨y,j⟩|⟨b,y,t⟩ <;>
    simp only [start,finish,Prod.mk.injEq] at hl hr
  · have hk : k = j := Subtype.ext (Prod.ext hl.2 hr.2)
    rw [hk,hl.1]
  · exact False.elim (k.property.ne (hl.2.trans hr.2.symm))
  · exact False.elim (j.property.ne (hl.2.symm.trans hr.2))
  · obtain ⟨rfl,rfl⟩ := hl
    rw [axis_injective x hr.1]

theorem strut_ne_rev (hd : 0 < d) {e f : Strut n d M} (hl : start e = finish f)
    (hr : finish e = start f) : False := by
  rcases e with ⟨x,k⟩|⟨a,x,i⟩ <;> rcases f with ⟨y,j⟩|⟨b,y,t⟩ <;>
    simp only [start,finish,Prod.mk.injEq] at hl hr
  · have hk := k.property
    rw [hl.2,hr.2] at hk
    exact (not_lt_of_ge j.property.le) hk
  · exact k.property.ne (hl.2.trans hr.2.symm)
  · exact j.property.ne (hr.2.symm.trans hl.2)
  · exact no_two hd a b x (by rw [hr.1,← hl.1])

theorem strut_simple (hd : 0 < d) {e f : Strut n d M}
    (h : ({start e,finish e} : Finset _) = {start f,finish f}) : e = f := by
  have hl : start e = start f ∨ start e = finish f := by
    have : start e ∈ ({start f,finish f} : Finset _) := h ▸ mem_insert_self _ _
    simpa using this
  have hr : finish e = start f ∨ finish e = finish f := by
    have : finish e ∈ ({start f,finish f} : Finset _) := by rw [← h]; simp
    simpa using this
  rcases hl with hl|hl <;> rcases hr with hr|hr
  · exact False.elim (strut_ne e (hl.trans hr.symm))
  · exact strut_inj hl hr
  · exact False.elim (strut_ne_rev hd hl hr)
  · exact False.elim (strut_ne e (hl.trans hr.symm))

def previous (a : Fin n) (x : Grid n d) (j : Fin n) := if j = a then x j - 1 else x j
theorem previous_step (a : Fin n) (x : Grid n d) : previous a (step a x) = x := by
  funext j; by_cases h : j = a <;> simp [step,previous,h]

theorem step_previous (a : Fin n) (x : Grid n d) : step a (previous a x) = x := by
  funext j; by_cases h : j = a <;> simp [step,previous,h]

def advance (a : Fin n) (d : ℕ) : Grid n d ≃ Grid n d :=
  ⟨step a,previous a,previous_step a,step_previous a⟩

def neighbor (u : Piece n d M) : Fin M ⊕ (Fin n × Bool) → Piece n d M
  | .inl i => (u.1,i)
  | .inr (a,false) => (step a u.1,u.2)
  | .inr (a,true) => (previous a u.1,u.2)

end Crystal
end Plaquette
