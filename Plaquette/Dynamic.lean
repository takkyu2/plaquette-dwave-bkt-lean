module

public import Plaquette.Vicinity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module

/-! Cancellation of all first-order couplings from the ground sector.
The second derivative per bond has a volume-independent bound. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


namespace Net
variable {κ I E : Type} [Fintype κ] [DecidableEq κ] [DecidableEq I]
    [Fintype E] (G : Net κ I E)


def hopping := ∑ e, G.T e
def paid := ∑ e, G.O e
def remainder := ∑ e, G.R e
def gain := ∑ e, G.W e
def second := ∑ e, G.V e

theorem rem_eq : G.remainder = G.hopping - G.paid := by
  rw [remainder,hopping,paid,← sum_sub_distrib]; rfl

theorem second_eq : G.second = lie G.rotation (G.hopping - (1/2:ℝ) • G.paid) := by
  rw [second,hopping,paid,smul_sum,← sum_sub_distrib,lie_last]
  rfl

variable [Fintype I]
def initial := ∑ i, (G.site i).H
def ham (g : ℝ) := G.initial + g • G.hopping
def reserve (g : ℝ) := G.initial + g • G.remainder

theorem initial_sym : G.initial.IsSymm := by
  rw [IsSymm,initial,transpose_sum]
  exact sum_congr rfl fun i _ => (G.site i).H_sym.eq

theorem ham_sym (g : ℝ) : (G.ham g).IsSymm := by
  apply G.initial_sym.add
  apply IsSymm.smul
  rw [IsSymm,hopping,transpose_sum]
  exact sum_congr rfl fun e _ => (G.T_sym e).eq

theorem lone_comm (e : E) :
    lie (G.S e) G.initial = -G.O e := by
  rw [← G.S_eq,initial,lie_last]
  have he : ∑ i ∈ G.ends e, lie (G.S e) (G.site i).H = lie (G.S e) (G.A e) := by
    rw [ends,sum_pair (G.diff e),← lie_add]; rfl
  rw [← he]
  exact (sum_subset (subset_univ _) fun i _ hi => lie_eq_zero
    ((G.on_S e) i hi exactH).symm).symm

theorem cancel : lie G.rotation G.initial = -G.paid := by
  rw [rotation,lie_first,paid,← sum_neg_distrib]
  exact sum_congr rfl fun e _ => G.lone_comm e

omit [Fintype I] in
theorem bulk_norm [DecidableEq E] {B : E → Sq κ}
    (hon : ∀ e, G.On (G.ends e) (B e)) (hb : ∀ e, ‖B e‖ ≤ 48) :
    ‖lie G.rotation (lie G.rotation (∑ e, B e))‖ ≤ (Fintype.card E : ℝ)*2000000000000 := by
  rw [lie_last,lie_last]
  apply sum_norm
  intro e
  have he := (hon e).accel
  rw [G.ends_card] at he
  push_cast at he
  linarith only [hb e,he]

end Net
end Lattice
end Plaquette
