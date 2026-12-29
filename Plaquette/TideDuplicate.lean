module

public import Plaquette.TideSwap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! The top matrix of an arbitrary list with a repeated odd insertion is zero. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Matrix Tensor Mirror Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator
namespace Tide
set_option synthInstance.maxSize 4096

variable {I J κ α γ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype κ] [DecidableEq κ]

open Grove
variable {H : α → Sq κ} {l : List α} {F : I → Duo κ α}

variable [Nonempty κ]

theorem duplicate (H : α → Sq κ) {o : I → ℕ} (ho : Function.Injective o)
    {A : I → α → Sq κ} {i j : I} (h : i ≠ j) (ha : A i = A j) (l : List α) :
    jets H o A l univ = 0 := by
  let e := (Equiv.swap i j).toEmbedding
  let s := (univ.erase i).erase j
  have hs : insert i (insert j s) = univ := by
    rw [show s = (univ.erase i).erase j from rfl,insert_erase (by simp [Ne.symm h]),
      insert_erase (mem_univ _)]
  have hw := swap_order h ho (s:=s) (by simp [s]) (by simp [s])
  rw [hs] at hw
  have hu : univ.map e = univ := by
    ext y; simp [e]
  have hf : A ∘ e = A := by
    funext x
    by_cases hx : x = i
    · simp [hx,e,ha]
    by_cases hy : x = j
    · simp [hy,e,ha]
    simp [e,Equiv.swap_apply_of_ne_of_ne hx hy]
  have he := congrFun (pull_jets e ho ho H A l) univ
  rw [pull_eq,hu,hf,show Wedge.sign o (o ∘ e) univ = -1 from hw,neg_one_smul] at he
  ext u v
  have h' := congrFun (congrFun he u) v
  rw [Matrix.neg_apply] at h'
  rw [Matrix.zero_apply]; linarith only [h']

theorem repeated (H : α → Sq κ) {F : I → Duo κ α} {i j : I}
    (h : i ≠ j) (hf : F i = F j) (l : List α) : packet H l F univ = 0 := by
  have hb : Grove.both (univ : Fock I) = univ := by ext; simp [Grove.both]
  rw [packet,hb]
  exact duplicate H (rank_inj order_injective) (i:=(i,false)) (j:=(j,false))
    (by simp [h]) (by simp [Grove.duo,hf]) l

end Tide
end Surface
end Plaquette
