module

public import Plaquette.GroveOrder
public import Plaquette.GroveHistory
public import Plaquette.GrovePull
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Electronic pair insertions on arbitrary finite sets of labels. -/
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

def duo (D : I → Duo κ α) (i : I × Bool) := D i.1 i.2

variable [Fintype I] [Fintype J]

def packet (H : α → Sq κ) (l : List α) (D : I → Duo κ α) (s : Fock I) :=
  jets H (rank order) (duo D) l (both s)

def moment (H : α → Sq κ) (l : List α) (D : I → Duo κ α) (s : Fock I) :=
  (packet H l D s).trace

def slab (a : Slice C κ α) (l : List α) (D : I → Duo κ α) (s : Fock I) (n : ℕ) :=
  a.coefficient (rank order) (duo D) l (both s) n

theorem packet_map [Nonempty κ] (e : I ↪ J) (H : α → Sq κ) (l : List α)
    (D : J → Duo κ α) (s : Fock I) :
    packet H l D (s.map e) = packet H l (D ∘ e) s := by
  have he := congrFun (pull_jets (pairEmb e) (rank_inj order_injective)
    (rank_inj order_injective) H (duo D) l) (both s)
  rw [pull_eq,show rank order ∘ (pairEmb e) = rank (order ∘ e) from rfl,
    both_sign order_injective (order_injective.comp e.injective),one_smul,both_map] at he
  exact he

omit [Fintype I] [Fintype J] in
theorem slab_eq_aux (e : I ↪ J) (a : Slice C κ α) (l : List α)
    (D : I → Duo κ α) (E : J → Duo κ α) (s : Fock I) (n : ℕ)
    (ho : Function.Injective o) (hp : Function.Injective p)
    (h : ∀ i ∈ s, E (e i) = D i) :
    a.coefficient (rank p) (duo E) l (both (s.map e)) n =
    a.coefficient (rank o) (duo D) l (both s) n := by
  have he := swap_vec (pairEmb e) (markScale (duo D) (dt n)) (markScale (duo E) (dt n))
    (a.dilute (dt n)) (rank_inj ho) (rank_inj hp) (subdivide n l) (both s) (by
      rintro ⟨i,b⟩ hi
      have hh := h i (mem_product.mp hi).1
      change (fun u => dt n • E (e i) b u) = _
      rw [hh]
      rfl)
  rw [show rank p ∘ (pairEmb e) = rank (p ∘ e) from rfl,both_sign ho (hp.comp e.injective),
    one_smul,both_map] at he
  exact he

end Grove
end Surface
end Plaquette
