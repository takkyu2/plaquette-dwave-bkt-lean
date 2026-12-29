module

public import Plaquette.GroveSides
public import Plaquette.JoinScreen
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Reindexing full sets of elementary pairs by their two half-box coordinates. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Matrix Tensor Mirror Filter Topology
open scoped Kronecker Matrix.Norms.Operator
namespace Grove
set_option synthInstance.maxSize 4096

variable {I J : Type} [Fintype I] [Fintype J] {p : Bool → I → J}

theorem divide_sum (hp : Divides p) (f : J → ℝ) :
    ∑ i, f (Function.uncurry p i) = ∑ j, f j := by
  rw [hp,Fintype.sum_prod_type,Fintype.sum_bool,sum_add_distrib,add_comm]
  rfl

theorem covers (hp : Divides p) : Function.Bijective (Function.uncurry p) := by
  classical
  have hh : Fintype.card (Bool × I) = Fintype.card J := by
    have hu := divide_sum hp (fun _ => 1)
    simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at hu
    exact_mod_cast hu
  apply (Fintype.bijective_iff_surjective_and_card _).2
  refine ⟨?_,hh⟩
  intro j
  by_contra! hn
  have he := divide_sum hp (fun x => if x = j then 1 else 0)
  simp [hn] at he

def halves (hp : Divides p) : Bool × I ≃ J :=
  Equiv.ofBijective _ (covers hp)

theorem gather_sum {R : Type} [AddCommMonoid R] [DecidableEq I]
    (hp : Divides p) (f : Fock J → R) :
    ∑ s, f s = ∑ s : Fock I, ∑ t : Fock I, f ((collect s t).map (halves hp).toEmbedding) := by
  rw [← Equiv.sum_comp (gather.trans (halves hp).finsetCongr) f,Fintype.sum_prod_type]
  rfl

end Grove
end Surface
end Plaquette
