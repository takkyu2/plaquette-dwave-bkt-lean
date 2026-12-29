module

public import Plaquette.GemTotal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Geometry of the weak bonds in the two-molecule crystal, including every ordered choice of the two molecular species. -/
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
set_option synthInstance.maxSize 4096
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n d : ℕ}

abbrev Index (n d : ℕ) := Grid n d × Bool
abbrev Link (n d : ℕ) := Grid n d ⊕ (Fin n × Grid n d × Bool × Bool)
def src : Link n d → Index n d
  | .inl x => (x,false)
  | .inr (_,x,a,_) => (x,a)
def dst : Link n d → Index n d
  | .inl x => (x,true)
  | .inr (a,x,_,j) => (Crystal.step a x,j)
def coefficient (r : ℝ) : Link n d → ℝ
  | .inl x => r * paint x
  | .inr (a,x,_,_) => direction a x

theorem distinct (e : Link n d) : src e ≠ dst e := by
  rcases e with x|⟨a,x,i,j⟩
  · simp [src,dst]
  · exact fun h => step_ne a x (congrArg Prod.fst h.symm)

theorem inj {e f : Link n d} (hl : src e = src f) (hr : dst e = dst f) : e = f := by
  rcases e with x|⟨a,x,i,j⟩ <;> rcases f with y|⟨b,y,t,u⟩ <;>
    simp only [src,dst,Prod.mk.injEq] at hl hr
  · rw [hl.1]
  · exact False.elim (step_ne b y (hr.1.symm.trans hl.1))
  · exact False.elim (step_ne a x (hr.1.trans hl.1.symm))
  · obtain ⟨rfl,rfl⟩ := hl
    rw [axis_injective x hr.1,hr.2]

theorem no_rev (hd : 0 < d) {e f : Link n d} (hl : src e = dst f)
    (hr : dst e = src f) : False := by
  rcases e with x|⟨a,x,i,j⟩ <;> rcases f with y|⟨b,y,t,u⟩ <;>
    simp only [src,dst,Prod.mk.injEq] at hl hr
  · exact Bool.false_ne_true hl.2
  · exact step_ne b y (hl.1.symm.trans hr.1)
  · exact step_ne a x (hr.1.trans hl.1.symm)
  · exact no_two hd a b x (by rw [hr.1,← hl.1])

theorem simple (hd : 0 < d) {e f : Link n d}
    (h : ({src e,dst e} : Finset _) = {src f,dst f}) : e = f := by
  have hl : src e = src f ∨ src e = dst f := by
    have : src e ∈ ({src f,dst f} : Finset _) := h ▸ mem_insert_self _ _
    simpa using this
  have hr : dst e = src f ∨ dst e = dst f := by
    have : dst e ∈ ({src f,dst f} : Finset _) := by rw [← h]; simp
    simpa using this
  rcases hl with hl|hl <;> rcases hr with hr|hr
  · exact False.elim (distinct e (hl.trans hr.symm))
  · exact inj hl hr
  · exact False.elim (no_rev hd hl hr)
  · exact False.elim (distinct e (hl.trans hr.symm))

def along (z : Index n d) : Bool ⊕ (Fin n × Bool × Bool) → Index n d
  | .inl i => (z.1,i)
  | .inr (a,false,j) => (Crystal.step a z.1,j)
  | .inr (a,true,j) => (previous a z.1,j)

theorem degree (hd : 0 < d) (h : n ≤ 3) (z : Index n d) :
    (univ.filter fun e => z = src e ∨ z = dst e).card ≤ 70 := by
  let code (e : Link n d) : Finset (Index n d) := {src e,dst e}
  let candidates (i : Bool ⊕ (Fin n × Bool × Bool)) := ({z,along z i} : Finset (Index n d))
  have hi : Function.Injective code := fun _ _ => simple hd
  rw [← card_image_of_injective _ hi]
  have hs : (univ.filter fun e => z = src e ∨ z = dst e).image code ⊆
      univ.image candidates := by
    intro s hs
    obtain ⟨e,he,rfl⟩ := mem_image.mp hs
    rcases mem_filter.mp he with ⟨_,h'⟩
    rcases e with x|⟨a,x,i,j⟩ <;> rcases h' with rfl|rfl
    · exact mem_image.mpr ⟨.inl true,mem_univ _,rfl⟩
    · exact mem_image.mpr ⟨.inl false,mem_univ _,Finset.pair_comm _ _⟩
    · exact mem_image.mpr ⟨.inr (a,false,j),mem_univ _,rfl⟩
    · refine mem_image.mpr ⟨.inr (a,true,i),mem_univ _,?_⟩
      simp only [candidates,along,src,dst,previous_step,code]
      exact Finset.pair_comm _ _
  refine (card_le_card hs).trans (card_image_le.trans ?_)
  simp
  omega

end Dimer
end Mol
end Plaquette
