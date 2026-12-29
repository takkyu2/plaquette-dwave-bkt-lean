module

public import Plaquette.Amplify
import Mathlib.Tactic.Linarith

/-! Crossing one end of a plaquette flips its parity. This is an exact
selection rule for one-electron hopping in the assembled crystal. -/
@[expose] public section
noncomputable section
open Matrix Finset
open scoped Kronecker
namespace Plaquette
open Tensor
namespace Local

variable {ι : Type} [Fintype ι] [DecidableEq ι] (v : Orb ↪ ι)

theorem parity_outside {i : ι} (hi : i ∉ Set.range v) :
    Commute (Wedge.embed v parity) (create order i) := by
  rw [Commute,SemiconjBy,Wedge.outside v ⟨i,hi⟩,Wedge.embed,AlgHom.comp_apply]
  change (Wedge.join (Wedge.splitModes v)).push (Wedge.string 8 ⊗ₖ 1) * _ =
    _ * (Wedge.join (Wedge.splitModes v)).push (Wedge.string 8 ⊗ₖ 1)
  rw [← map_mul,← map_mul,← mul_kronecker_mul,← mul_kronecker_mul,one_mul,mul_one]

theorem flip_out (j : Orb) {i : ι} (hi : i ∉ Set.range v) :
    Wedge.embed v parity * hop order i (v j) =
      -(hop order i (v j) * Wedge.embed v parity) := by
  have hu := congrArg (Wedge.embed v) (parity_D j)
  rw [map_mul,map_neg,map_mul,Wedge.trans,C,Wedge.create_eq] at hu
  rw [hop,← mul_assoc,(parity_outside v hi).eq,mul_assoc,hu,mul_neg,mul_assoc]

theorem high_hit (l : Levels) (j : Orb) {i : ι} (hi : i ∉ Set.range v) :
    Wedge.embed v (low l) * hop order i (v j) * Wedge.embed v (low l) = 0 := by
  let Q := Wedge.embed v (low l)
  let E := Wedge.embed v parity
  let V := hop order i (v j)
  have h₁ : Q * E = Q := by unfold Q E; rw [← map_mul,even_low]
  have h₂ : E * Q = Q := by unfold Q E; rw [← map_mul,low_even]
  have h₃ : E * V = -(V * E) := flip_out v j hi
  have he : Q * V * Q = -(Q * V * Q) := by
    calc
      _ = Q * E * V * Q := by rw [h₁]
      _ = _ := by rw [mul_assoc Q E,h₃,mul_neg,neg_mul,mul_assoc,mul_assoc,h₂,mul_assoc]
  change Q * V * Q = 0
  ext s t
  have ht := congrFun (congrFun he s) t
  rw [Matrix.neg_apply] at ht
  rw [Matrix.zero_apply]
  linarith

end Local
end Plaquette
