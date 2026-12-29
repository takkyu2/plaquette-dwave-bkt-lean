module

public import Plaquette.GroveEstimate
public import Plaquette.GroveStep
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Gaussian domination at a single cut of the finite time mesh. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Matrix Tensor Mirror Filter Topology
open scoped Kronecker Matrix.Norms.L2Operator
namespace Grove
set_option synthInstance.maxSize 4096

variable {I J κ C α : Type} [DecidableEq I] [DecidableEq J]
    [Fintype κ] [DecidableEq κ] [Fintype C] [DecidableEq C]

variable [Fintype I] [Fintype J] {τ : Type} [Fintype τ] [DecidableEq τ]

variable {H : α → Sq τ} {F : J → Duo τ α} {a : Slice C κ α} {P : Sq κ}
    {D : I → Duo κ α} {p : Bool → I → J}

theorem paths_inhabited (C : Type) (l : List α) : Nonempty (Paths C l) := by
  induction l with
  | nil => exact ⟨()⟩
  | cons _ _ ih => obtain ⟨h⟩ := ih; exact ⟨(∅,h)⟩

theorem bound (u v h : I → ℂ) {l : List α} {j : J → I} {f : J → Bool → Signal C α}
    {d : ℝ} (hs : Signals l f d) (hf : ∀ i, Coupled a (f i) (D (j i)))
    (w : J → ℂ) (hw : ∑ i, atom (j i) (w i) = h) {n : ℕ} (hn : 0 < n) :
    ‖source a l D (u+h) n ⬝ᵥ star (source a l D (v-h) n)‖^2 ≤
      Real.exp (6 * ∑ i, ‖w i‖^2*d^2) *
      ‖source a l D u n ⬝ᵥ star (source a l D u n)‖ *
      ‖source a l D v n ⬝ᵥ star (source a l D v n)‖ := by
  classical
  let _ : Nonempty (Paths C (subdivide n l)) := paths_inhabited C _
  let G := fun i => w i • liftR (pairOp l n (f i))
  let g := fun s : Fock J => ∑ i ∈ s, atom (j i) (w i)
  let x := fun s => source a l D (u + g s) n
  let y := fun s => source a l D (v - g s) n
  have hx : ∀ i s, i ∉ s → x (insert i s) = (1 + G i) *ᵥ x s := by
    intro i s hi
    dsimp only [x,g]
    rw [Finset.sum_insert hi,add_comm (atom _ _),← add_assoc,source_atom _ _ (hf i)]
  have hy : ∀ i s, i ∉ s → y (insert i s) = (1 - G i) *ᵥ y s := by
    intro i s hi
    dsimp only [y,g]
    rw [Finset.sum_insert hi,add_comm (atom _ _),← sub_sub,sub_eq_add_neg _ (atom _ _),
      show -atom (j i) (w i) = atom (j i) (-w i) from by funext z; by_cases hz : z = j i <;> simp [atom,hz],
      source_atom _ _ (hf i),neg_smul,← sub_eq_add_neg]
  have hh := chain_bound (A:=G) (fun i k _ => dye _ _ (commute_pair ..))
    (fun i k he => by
      dsimp only [G]
      rw [conjTranspose_smul,liftR_star]
      exact dye _ _ (two_pass hs hn he)) hx hy (signals_cost hs hn w)
  simpa only [x,y,g,hw,sum_empty,add_zero,sub_zero] using hh

end Grove
end Surface
end Plaquette
