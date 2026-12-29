module

public import Plaquette.Wedge
import Mathlib.Tactic.Ring

/-! In the tensor representation ordered with all selected orbitals first,
outside creators carry the parity of the selected block. -/
@[expose] public section
noncomputable section
open Matrix Finset
open scoped Kronecker

namespace Plaquette
namespace Wedge
open Tensor
variable {a : ℕ} {γ ι : Type} [Fintype γ]

def front (a : ℕ) (γ : Type) [Fintype γ] : Fin a ⊕ γ → ℕ
  | .inl i => i.val
  | .inr j => a + order j

theorem front_inj : Function.Injective (front a γ) := by
  intro i j h
  cases i <;> cases j <;> simp only [front,add_right_inj] at h
  · exact congrArg _ (Fin.ext h)
  · omega
  · omega
  · exact congrArg _ (order_injective h)

def string (a : ℕ) : Op (Fin a) := diagonal fun s => (-1:ℝ)^s.card

theorem string_sq : string a * string a = 1 := by
  rw [string,diagonal_mul_diagonal]
  simp [← mul_pow]

theorem inl_sign (i : Fin a) (u : Fock (Fin a)) (v : Fock γ) :
    signAt (front a γ) (.inl i) (u.disjSum v) = signAt Fin.val i u := by
  rw [sign_eq,sign_eq,prod_disjSum]
  have he (j : γ) : flip (a + order j) i.val = 1 := ite_eq_right (by omega)
  simp only [front,he,prod_const_one,mul_one]

theorem inr_sign (j : γ) (u : Fock (Fin a)) (v : Fock γ) :
    signAt (front a γ) (.inr j) (u.disjSum v) =
      (-1:ℝ)^u.card * signAt order j v := by
  rw [sign_eq,sign_eq,prod_disjSum]
  have he (i : Fin a) : flip i.val (a + order j) = -1 := ite_eq_left (by omega)
  have hf (k : γ) : flip (a + order k) (a + order j) = flip (order k) (order j) := by
    simp [flip]
  simp only [front,he,hf,prod_const]

variable [DecidableEq γ]

omit [Fintype γ] in
theorem ins_l (i : Fin a) (u : Fock (Fin a)) (v : Fock γ) :
    insert (Sum.inl i) (u.disjSum v) = (insert i u).disjSum v := by
  ext j
  cases j <;> simp

omit [Fintype γ] in
theorem ins_r (i : γ) (u : Fock (Fin a)) (v : Fock γ) :
    insert (Sum.inr i) (u.disjSum v) = u.disjSum (insert i v) := by
  ext j
  cases j <;> simp

variable [Fintype ι] [DecidableEq ι] (e : Fin a ⊕ γ ≃ ι)

def assembled : Signed (Fock (Fin a ⊕ γ)) (Fock ι) :=
  change e (front a γ) order

def join : Signed (Fock (Fin a) × Fock γ) (Fock ι) where
  perm := Finset.sumEquiv.symm.toEquiv.trans (assembled e).perm
  phase := fun p => (assembled e).phase (p.1.disjSum p.2)
  sq := fun p => (assembled e).sq (p.1.disjSum p.2)

theorem join_up (i : Fin a ⊕ γ) (M : Sq (Fock (Fin a) × Fock γ))
    (h : ∀ s t u v, M (s,t) (u,v) =
      create (front a γ) i (s.disjSum t) (u.disjSum v)) :
    (join e).push M = create order (e i) := by
  rw [← up e front_inj order_injective]
  apply (join e).ext
  rintro ⟨s,t⟩ ⟨u,v⟩
  change (join e).conjugate M _ _ = (assembled e).conjugate _
    ((assembled e).perm (s.disjSum t)) ((assembled e).perm (u.disjSum v))
  rw [Signed.entry,Signed.entry,h]
  rfl

theorem left_up (i : Fin a) :
    (join e).push ((create Fin.val i) ⊗ₖ (1 : Op γ)) = create order (e (.inl i)) := by
  apply join_up
  intro s t u v
  rw [kronecker_apply,Matrix.one_apply]
  simp only [create,of_apply,inl_mem_disjSum,ins_l,disjSum_inj,inl_sign]
  split_ifs <;> simp_all

theorem right_up (i : γ) :
    (join e).push (string a ⊗ₖ create order i) = create order (e (.inr i)) := by
  apply join_up
  intro s t u v
  rw [kronecker_apply,string,diagonal_apply]
  simp only [create,of_apply,inr_mem_disjSum,ins_r,disjSum_inj,inr_sign]
  split_ifs <;> simp_all

end Wedge
end Plaquette
