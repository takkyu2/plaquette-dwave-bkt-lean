module

public import Plaquette.TwoStage
public import Plaquette.RemoveMark
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! At even degree the twisted weight gives an ordinary Euclidean inner product, with the explicit left-hand sign. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker


variable {C α : Type} [Fintype C] [DecidableEq C]

variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [DecidableEq ι]


def startPair (κ ι : Type) [DecidableEq κ] [DecidableEq ι] : PairTable κ ι :=
  fun s t => if s = ∅ ∧ t = ∅ then 1 else 0

variable (a : Slice C κ α) (P : Sq κ) (o : ι → ℕ) (A B : ι → α → Sq κ)

theorem Slice.kernel_nil : a.kernel P o A B [] = startPair (κ × κ) ι := by
  funext s t
  change ∑ h : Unit, joined P (a.history o A [] h) (a.history o B [] h) s t = _
  by_cases hs : s = ∅ <;> by_cases ht : t = ∅ <;>
    simp [joined,history,screw,hs,ht,startPair,turn]

theorem Slice.gram_trace (hp : P*P=1) (l : List α) (s t : Fock ι) (he : Even (s.card+t.card)) :
    (a.kernel P o A B l s t).trace =
      turn s * (a.vector o A l s ⬝ᵥ a.vector o B l t) := by
  have hh : (P ⊗ₖ (1:Sq κ))^(s.card+t.card) = 1 := by
    obtain ⟨k,hk⟩ := he
    rw [hk,← two_mul,pow_mul,pow_two,edge_sq hp,one_pow]
  simp only [kernel,joined,screw,hh,mul_one,trace_sum,trace_smul,trace_kronecker,smul_eq_mul,
    vector,dotProduct,Finset.mul_sum]

end Surface
end Plaquette
