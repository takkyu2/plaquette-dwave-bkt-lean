module

public import Plaquette.GroveSplit
public import Plaquette.GroveSides
public import Plaquette.JoinScreen
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single reflection identity for arbitrary electronic sources. -/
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

variable [Fintype I] [Fintype J] {τ : Type} [Fintype τ] [DecidableEq τ]

def model (P : Sq κ) (D : I → Duo κ α) (z : Bool × I) := onSide P z.1 (D z.2)

structure Frame (H : α → Sq τ) (F : J → Duo τ α) (a : Slice C κ α) (P : Sq κ)
    (D : I → Duo κ α) (p : Bool → I → J) : Prop where
  split : Divides p
  graded : Graded a P
  odd : ∀ i, OddD P (D i)
  move : ∃ M : Sq (κ × κ) →ₐ[ℝ] Sq τ, (∀ X, (M X).trace = X.trace) ∧
    (∀ u, H u = M (a.rate u)) ∧
    ∀ b i, ∃ r : Bool → ℝ, r false * r true = 1 ∧ ∀ q u,
      F (p b i) q u = r q • M (onSide P b (D i) q u)

variable {H : α → Sq τ} {F : J → Duo τ α} {a : Slice C κ α} {P : Sq κ}
    {D : I → Duo κ α} {p : Bool → I → J}

omit [DecidableEq J] [DecidableEq C] in
theorem Frame.transfer [Nonempty κ] [Nonempty τ] (hf : Frame H F a P D p)
    (l : List α) (s : Fock (Bool × I)) :
    moment H l (F ∘ Function.uncurry p) s = moment a.rate l (model P D) s := by
  obtain ⟨M,ht,hu,hp⟩ := hf.move
  choose r hr hv using hp
  let f := fun i : (Bool × I) × Bool => r i.1.1 i.1.2 i.2
  have hq := route_jets M f (rank order) (F:=duo (model P D))
    (G:=duo (F ∘ Function.uncurry p)) hu (fun j => hv _ _ _) l
  have he := congrArg (fun X => (X (both s)).trace) hq
  rw [route_eq,trace_smul,ht,pack_prod,prod_eq_one (fun i _ => hr i.1 i.2),one_smul] at he
  exact he.symm

omit [DecidableEq J] in
theorem Frame.limit [Nonempty κ] [Nonempty τ] (hf : Frame H F a P D p)
    (l : List α) (s t : Fock I) :
    Tendsto (fun n => (-1:ℝ)^s.card * (slab a l D s n ⬝ᵥ slab a l D t n)) atTop
      (𝓝 (moment H l (F ∘ Function.uncurry p) (collect s t))) := by
  rw [hf.transfer]
  have hh := paired_limit (D:=D ∘ Prod.snd) hf.graded (fun i => hf.odd i.2)
    Prod.fst l (collect s t)
  simp only [left_collect,right_collect,card_map,slab_map] at hh
  exact hh

end Grove
end Surface
end Plaquette
