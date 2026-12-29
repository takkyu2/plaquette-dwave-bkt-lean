module

public import Plaquette.GroveShuffle
public import Plaquette.GroveElement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Every fixed list of electronic pairs has the same spatial reflection representation. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Matrix Tensor Mirror Filter Topology
open scoped Kronecker Matrix.Norms.Operator
namespace Grove
set_option synthInstance.maxSize 4096

variable {I J κ C α : Type} [DecidableEq I] [DecidableEq J]
    [Fintype κ] [DecidableEq κ] [Fintype C] [DecidableEq C]
    {o : I → ℕ} {p : J → ℕ}

variable [Fintype I] [Fintype J]

theorem slab_map (e : I ↪ J) (a : Slice C κ α) (l : List α)
    (D : J → Duo κ α) (s : Fock I) (n : ℕ) :
    slab a l D (s.map e) n = slab a l (D ∘ e) s n :=
  slab_eq_aux e a l _ _ s n order_injective order_injective (fun _ _ => rfl)

theorem paired_limit [Nonempty κ] {a : Slice C κ α} {P : Sq κ} {D : I → Duo κ α}
    (hg : Graded a P) (hd : ∀ i, OddD P (D i)) (p : I → Bool) (l : List α) (s : Fock I) :
    Tendsto (fun n => (-1:ℝ)^(leftTags p s).card *
      (slab a l D (leftTags p s) n ⬝ᵥ slab a l D (rightTags p s) n)) atTop
      (𝓝 (moment a.rate l (fun i => onSide P (p i) (D i)) s)) := by
  have ha : ∀ i u, Grade P (duo D i u) (-1) := fun i => hd _ _
  have he : Even ((both (leftTags p s)).card + (both (rightTags p s)).card) := by
    simp only [card_both,← mul_add]
    exact even_two_mul _
  have hf : duo (fun i => onSide P (p i) (D i)) = sources P (side p) (duo D) (duo D) := rfl
  rw [moment,packet,hf,merge_trace _ _ _ _ (rank_inj order_injective),
    pair_shuffle order_injective,one_mul,left_both,right_both]
  have hh := a.trace_limit P (rank order) (duo D) (duo D) hg ha l _ _ he
  rw [pair_turn] at hh
  exact hh

end Grove
end Surface
end Plaquette
