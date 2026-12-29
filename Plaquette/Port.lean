module

public import Plaquette.Holes
import Mathlib.Tactic.Ring

/-! Joining two half-boxes in particle-hole coordinates. The final order
of the physical modes and the bijection to the lattice are arbitrary. -/
@[expose] public section
noncomputable section
open Matrix Finset
open scoped Kronecker
namespace Plaquette
namespace Mirror
open Wedge Tensor

variable {ι κ : Type} [Fintype ι]

def ordered (ι : Type) [Fintype ι] : ι ⊕ ι → ℕ
  | .inl i => order i
  | .inr i => Fintype.card ι + order i

theorem ord_lt (i : ι) : order i < Fintype.card ι := (Fintype.equivFin ι i).isLt

theorem ordered_inj : Function.Injective (ordered ι) := by
  have h := ord_lt (ι := ι)
  rintro (i | i) (j | j) he <;> simp only [ordered,add_right_inj] at he
  · exact congrArg _ (order_injective he)
  · exact False.elim ((h i).not_ge (he.symm ▸ Nat.le_add_right _ _))
  · exact False.elim ((h j).not_ge (he ▸ Nat.le_add_right _ _))
  · exact congrArg _ (order_injective he)

theorem ord_l (i : ι) (u v : Fock ι) :
    signAt (ordered ι) (.inl i) (u.disjSum v) = signAt order i u := by
  rw [sign_eq,sign_eq,prod_disjSum]
  have he (j : ι) : flip (Fintype.card ι + order j) (order i) = 1 :=
    ite_eq_right (by have := ord_lt i; omega)
  simp only [ordered,he,prod_const_one,mul_one]

theorem ord_r (i : ι) (u v : Fock ι) :
    signAt (ordered ι) (.inr i) (u.disjSum v) = (-1:ℝ)^u.card * signAt order i v := by
  rw [sign_eq,sign_eq,prod_disjSum]
  have he (j : ι) : flip (order j) (Fintype.card ι + order i) = -1 :=
    ite_eq_left (by have := ord_lt j; omega)
  have hf (j : ι) : flip (Fintype.card ι + order j) (Fintype.card ι + order i) =
      flip (order j) (order i) := by simp [Wedge.flip]
  simp only [ordered,he,hf,prod_const]

variable [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ⊕ ι ≃ κ) (r : Signs ι)

def swapHoles (ι : Type) [Fintype ι] [DecidableEq ι] : Fock ι ≃ Fock ι :=
  ⟨(·ᶜ),(·ᶜ),compl_compl,compl_compl⟩

def joinHoles (ι : Type) [Fintype ι] [DecidableEq ι] : Fock ι × Fock ι ≃ Fock (ι ⊕ ι) :=
  ((Equiv.refl _).prodCongr (swapHoles ι)).trans Finset.sumEquiv.symm.toEquiv

def port : Signed (Fock ι × Fock ι) (Fock κ) where
  perm := (joinHoles ι).trans (change e (ordered ι) order).perm
  phase := fun p => (change e (ordered ι) order).phase (joinHoles ι p) * (turn p.1 * shell r p.2)
  sq := by
    intro p
    rw [mul_mul_mul_comm,Signed.sq,mul_mul_mul_comm,turn_sq,shell_sq,one_mul,one_mul]

theorem port_up (i : ι ⊕ ι) (M : Sq (Fock ι × Fock ι))
    (h : ∀ s t u v, turn s * turn u * (shell r t * shell r v) * M (s,t) (u,v) =
      create (ordered ι) i (s.disjSum tᶜ) (u.disjSum vᶜ)) :
    (port e r).push M = create order (e i) := by
  rw [← up e ordered_inj order_injective]
  apply (port e r).ext
  rintro ⟨s,t⟩ ⟨u,v⟩
  let J := change e (ordered ι) order
  change (port e r).conjugate M _ _ = J.conjugate _
    (J.perm (s.disjSum tᶜ)) (J.perm (u.disjSum vᶜ))
  rw [Signed.entry,Signed.entry,← h]
  change (J.phase (s.disjSum tᶜ) * (turn s * shell r t)) *
    (J.phase (u.disjSum vᶜ) * (turn u * shell r v)) * _ = _
  ring

def lC (i : ι) := (create order i * parity ι) ⊗ₖ (1 : Op ι)
def rC (i : ι) := parity ι ⊗ₖ (r.val i • (create order i)ᵀ)

theorem left_up (i : ι) : (port e r).push (lC i) = create order (e (.inl i)) := by
  apply port_up
  intro s t u v
  have hi : insert (Sum.inl i) (u.disjSum vᶜ) = (insert i u).disjSum vᶜ := by
    ext j; cases j <;> simp
  rw [lC,kronecker_apply,Matrix.one_apply,mul_mul_mul_comm,turn_entry]
  by_cases h : t = v
  · subst t
    rw [shell_sq]
    simp [create,hi,disjSum_inj,ord_l]
  · have hv : tᶜ ≠ vᶜ := fun he => h (compl_injective he)
    simp [h,create,hi,disjSum_inj,hv]

theorem right_up (i : ι) : (port e r).push (rC r i) = create order (e (.inr i)) := by
  apply port_up
  intro s t u v
  have hi : insert (Sum.inr i) (u.disjSum vᶜ) = u.disjSum (insert i vᶜ) := by
    ext j; cases j <;> simp
  rw [rC,kronecker_apply,mul_mul_mul_comm,hole_entry,parity,diagonal_apply]
  by_cases h : s = u
  · subst s
    rw [turn_sq]
    simp [create,hi,disjSum_inj,ord_r]
  · simp [h,create,hi,disjSum_inj]

end Mirror
end Plaquette
