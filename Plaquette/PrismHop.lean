module

public import Plaquette.PrismMirror
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Fermion parity for two seven-site Fock spaces. The pair hopping is obtained from the two orders of the single-electron hop. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seven
open Tensor Matrix
namespace Prism

def string : Op Orb := diagonal fun s => (-1:ℝ)^s.card

theorem parity_C (i : Orb) : string * create Fin.val i = -(create Fin.val i * string) := by
  ext s t
  rw [string,diagonal_mul,Matrix.neg_apply,mul_diagonal,create,of_apply]
  by_cases h : i ∉ t ∧ s = insert i t
  · rw [ite_eq_left h,h.2,card_insert_of_notMem h.1,pow_succ];ring
  · rw [ite_eq_right h,mul_zero,zero_mul,neg_zero]

theorem parity_F (j b : Bool) : string * F j b = -(F j b * string) := by
  rw [raise_eq,mul_sub,sub_mul,parity_C,parity_C]
  abel

theorem parity_D (j b : Bool) : string * (F j b)ᵀ = -((F j b)ᵀ * string) := by
  have e := congrArg Matrix.transpose (parity_F j b)
  have g : stringᵀ = string := diagonal_transpose _
  rw [transpose_mul,transpose_neg,transpose_mul,g] at e
  rw [e,neg_neg]

theorem string_at {z : Vec} {n : ℕ} (q : diagonal total *ᵥ z = (n:ℝ) • z) :
    string *ᵥ z = ((-1:ℝ)^n) • z := by
  funext i
  rw [string,mulVec_diagonal,Pi.smul_apply,smul_eq_mul]
  by_cases e : z i = 0
  · simp [e]
  have u := congrFun q i
  rw [mulVec_diagonal,Pi.smul_apply,smul_eq_mul,total] at u
  exact congrArg (fun b : ℕ => (-1:ℝ)^b * z i) (Nat.cast_injective (mul_right_cancel₀ e u))

/-- The hop between odd orbitals j and k. Each normalized orbital contributes 1/√2. -/
def hopPair (j k b : Bool) (X : Op Orb) :=
  (-1/2:ℝ) • (F j b * act string (F k b)ᵀ X + act string (F k b) ((F j b)ᵀ * X))

theorem hop_pair_sym (j k b : Bool) (X Y : Op Orb) :
    br (hopPair j k b X) Y = br X (hopPair j k b Y) := by
  have move (A X Y : Op Orb) : br (A * X) Y = br X (Aᵀ * Y) := by
    rw [br,br,transpose_mul,Matrix.mul_assoc]
  have l : stringᵀ = string := diagonal_transpose _
  rw [hopPair,hopPair,br_smul,smul_br,br_add,add_br,move,act_adj,act_adj,move,
    transpose_transpose,transpose_transpose,l,add_comm]

theorem hop_pair_even (j k b : Bool) (z v : Vec) (e : string *ᵥ z = z) :
    hopPair j k b (vecMulVec z v) =
    (1/2:ℝ) • vecMulVec ((F j b)ᵀ *ᵥ z) (F k b *ᵥ v) +
    (-1/2:ℝ) • vecMulVec (F j b *ᵥ z) ((F k b)ᵀ *ᵥ v) := by
  have l : string *ᵥ ((F j b)ᵀ *ᵥ z) = -((F j b)ᵀ *ᵥ z) := by
    rw [mulVec_mulVec,parity_D,neg_mulVec,←mulVec_mulVec,e]
  rw [hopPair,mul_vecMulVec,act_rank,act_rank,e,l,mul_vecMulVec,neg_vecMulVec]
  module

end Prism

end Seven
end Plaquette
