module

public import Plaquette.LoamPiece
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Inactive copies of an input label disappear from all higher terms. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test Matrix
open Height hiding flat
namespace Loam

variable {n j k d : ℕ} {X Y : Label n} {o x y : Site n} {P Q : Packet n}
  {s h b r M N ε δ t : ℝ} {I : Flow n} {φ ψ : Face n} {U : Test.Z n}
  {T : Tagged n → ℂ} {D : Background n} {G : Batch n} {v : State n}

variable {α : Type} {A B E : Finset α} {H : Contact α} {w u : α → ℂ} {K : ℕ}

variable {L Y' : α → Label n} {p q f g : α → Packet n} {F : Finset α}


variable [DecidableEq α] {a : α}

theorem inert (ha : w a = 0) (H : Contact α) (A : Finset α) :
    gas H w (insert a A) = gas H w A := by
  by_cases hx : a ∈ A
  · rw [insert_eq_of_mem hx]
  rw [gas_insert (Subset.refl _) hx,ha,zero_mul,add_zero]

theorem no_piece (ha : a ∈ A) (hw : w a = 0) (H : Contact α) (B : Finset α) :
    piece H w B A = 0 := by
  have hh (V : Finset α) : gas H w (insert a V \ B) = gas H w (V \ B) := by
    by_cases h : a ∈ B
    · rw [show insert a V \ B = V \ B by ext y; simp; grind]
    rw [show insert a V \ B = insert a (V \ B) by ext y; simp; grind,inert hw]
  unfold piece
  rw [← insert_erase ha,mob_insert _ (notMem_erase _ _),sub_eq_zero]
  refine mob_congr fun V _ => ?_
  rw [quotGas,quotGas,inert hw,hh]

theorem no_survivor (ha : a ∈ A) (hp : p a = 0) (hf : f a = 0)
    (j k : ℕ) (L : α → Label n) : survivors j k L p f A = 0 := by
  unfold survivors renew
  by_cases hs : a ∈ solo (mid k L) A
  · rw [prod_eq_zero hs hf,zero_mul]
  have hr : a ∈ rest (mid k L) A := mem_sdiff.mpr ⟨ha,hs⟩
  simp only [input,heatSet,term,prod_eq_zero hr hp,ite_self,map_zero,mul_zero]

theorem no_high (ha : a ∈ A) (hp : p a = 0) (hf : f a = 0) (hw : w a = 0)
    (j k : ℕ) (L : α → Label n) (F : Finset α) :
    higher (mid k L) F w (survivors j k L p f) A = 0 := by
  unfold higher fuse
  refine sum_eq_zero fun U _ => sum_eq_zero fun V _ => ?_
  split
  · rename_i h
    dsimp only
    rw [← h] at ha
    rcases mem_union.mp ha with hv|hv
    · simp only [no_survivor hv hp hf,smul_zero,ite_self]
    simp only [no_piece hv hw,zero_smul,ite_self]
  rfl

end Loam
end Coarse
end Plaquette
