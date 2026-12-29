module

public import Plaquette.PrismRay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! The two independent permutations used to label the local matrix elements,
spin reversal and reflection in the B diagonal. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seven
open Tensor Matrix
namespace Prism

def node (i : Fin 7) (b : Bool) := create Fin.val (slot i b)

def flipA := Equiv.swap (0 : Fin 7) 1
def seats : (Fin 7 × Bool) ≃ Orb := Equiv.ofBijective (Function.uncurry slot)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨slot_injective,by simp⟩)
def seatsPerm (e : Equiv.Perm (Fin 7)) (f : Equiv.Perm Bool) :=
  (seats.symm.trans (e.prodCongr f)).trans seats
def seatChange (e : Equiv.Perm (Fin 7)) (f : Equiv.Perm Bool) :=
  Wedge.change (seatsPerm e f) Fin.val Fin.val

def reflectA := seatChange flipA (Equiv.refl _)
def spin := seatChange (Equiv.refl _) (Equiv.swap false true)

variable (e : Equiv.Perm (Fin 7)) (f : Equiv.Perm Bool)

theorem slotChange (i : Fin 7) (b : Bool) : seatsPerm e f (slot i b) = slot (e i) (f b) := by
  change seats ((e.prodCongr f) (seats.symm (seats (i,b)))) = _
  rw [Equiv.symm_apply_apply];rfl

theorem change_node (i : Fin 7) (b : Bool) :
    (seatChange e f).push (node i b) = node (e i) (f b) := by
  rw [seatChange,node,node,Wedge.up _ Fin.val_injective Fin.val_injective,slotChange]

theorem change_number (i : Fin 7) (b : Bool) :
    (seatChange e f).push (number (slot i b)) = number (slot (e i) (f b)) := by
  rw [← occupancy Fin.val,← occupancy Fin.val,map_mul,Signed.push_transpose]
  change (seatChange e f).push (node i b) * ((seatChange e f).push (node i b))ᵀ = _
  rw [change_node];rfl

theorem change_link (i j : Fin 7) :
    (seatChange e f).push (link i j).mat = (link (e i) (e j)).mat := by
  have g : (seatChange e f).push (∑ b, node j b * (node i b)ᵀ) =
      ∑ b, node (e j) b * (node (e i) b)ᵀ := by
    simp only [map_sum,map_mul,Signed.push_transpose,change_node]
    exact Equiv.sum_comp f (fun b => node (e j) b * (node (e i) b)ᵀ)
  rw [link_eq,link_eq,both,both,map_neg,map_add,Signed.push_transpose]
  change -((seatChange e f).push (∑ b, node j b * (node i b)ᵀ) +
    ((seatChange e f).push (∑ b, node j b * (node i b)ᵀ))ᵀ) = _
  rw [g];rfl

theorem change_site (i : Fin 7) :
    (seatChange e f).push (nSite i).mat = (nSite (e i)).mat := by
  rw [nSite_eq,nSite_eq,map_add,change_number,change_number]
  have g := Equiv.sum_comp f (fun b => number (slot (e i) b))
  rw [Fintype.sum_bool,Fintype.sum_bool,add_comm,add_comm (number (slot (e i) true))] at g
  exact g

theorem change_count (b : Bool) : (seatChange e f).push (diagonal (nSpin b)) =
    diagonal (nSpin (f b)) := by
  rw [full,full,map_sum]
  simp only [change_number]
  exact Equiv.sum_comp e (fun i => number (slot i (f b)))

theorem change_total : (seatChange e f).push (diagonal total) = diagonal total := by
  have g : diagonal total = diagonal (nSpin false) + diagonal (nSpin true) := by
    rw [diagonal_add]
    exact congrArg diagonal (funext total_eq)
  rw [g,map_add,change_count,change_count]
  have u := Equiv.sum_comp f (fun b => diagonal (nSpin b))
  simp only [Fintype.sum_bool] at u
  rw [add_comm,add_comm (diagonal (nSpin false))]
  exact u

theorem change_rep : (seatChange e f).push repulsion.mat = repulsion.mat := by
  simp only [repulsion_eq,map_sum,map_sub,map_smul,map_mul,map_add,change_number]
  conv_rhs => rw [← Equiv.sum_comp e]
  refine sum_congr rfl fun i _ => ?_
  have q := change_site e f i
  rw [nSite_eq,nSite_eq,map_add,change_number,change_number] at q
  rw [q]
  have k := f.injective.ne (show false ≠ true by decide)
  cases h : f false <;> cases b : f true <;> simp [h,b] at k
  · rfl
  · simp only [number,diagonal_mul_diagonal]
    congr 3
    funext j;rw [mul_comm]

variable (U d μ t α : ℝ)
theorem spin_H : spin.push (h U d μ t α) = h U d μ t α := by
  simp only [spin,h,map_add,map_smul,change_rep,arms,hub,Rule.add,Rule.times,
    diagonals,corners,auxiliary,change_link,change_site,Equiv.refl_apply]

theorem reflect_H : reflectA.push (h U d μ t α) = h U d μ t α := by
  have e₀ : flipA 0 = 1 := by decide
  have e₁ : flipA 1 = 0 := by decide
  have e₂ : flipA 2 = 2 := by decide
  have e₃ : flipA 3 = 3 := by decide
  have e₄ : flipA 4 = 4 := by decide
  have e₅ : flipA 5 = 5 := by decide
  have e₆ : flipA 6 = 6 := by decide
  simp only [reflectA,h,map_add,map_smul,change_rep,arms,hub,Rule.add,Rule.times,
    diagonals,corners,auxiliary,change_link,change_site,e₀,e₁,e₂,e₃,e₄,e₅,e₆,tr_flip 1 0]
  rw [add_comm (link 1 4).mat,add_comm (link 1 6).mat,add_comm (nSite 1).mat]


end Prism

end Seven
end Plaquette
