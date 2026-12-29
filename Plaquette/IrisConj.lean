module

public import Plaquette.IrisSpin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

/-! Signed relabelling lifts any orbital symmetry to the complete occupation space. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Iris
open Matrix
set_option synthInstance.maxSize 4096
variable {n r m q : ℕ}

variable {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
variable (p : P ≃ P)

def onMode (n : ℕ) : Mode n P ≃ Mode n P :=
  (Equiv.refl _).prodCongr (p.prodCongr (Equiv.refl _))

def induced (n : ℕ) : Op (Mode n P) →ₐ[ℝ] Op (Mode n P) :=
  (Wedge.change (onMode p n) order order).push

theorem tr (A : Op (Mode n P)) : induced p n Aᵀ = (induced p n A)ᵀ :=
  Signed.push_transpose _ _

theorem up (x : Site n) (j : P) (s : Bool) :
    induced p n (create order (x,j,s)) = create order (x,p j,s) :=
  Wedge.up (onMode p n) order_injective order_injective _

theorem count (x : Site n) (j : P) (s : Bool) :
    induced p n (number (x,j,s)) = number (x,p j,s) := by
  rw [← occupancy order,← occupancy order,map_mul,tr,up]

def act (p : P ≃ P) (l : Link P) : Link P := (p l.1,p l.2.1,l.2.2)
def rev (l : Link P) : Link P := (l.2.1,l.1,l.2.2)

theorem flip_move (x y : Site n) (l : Link P) : (move x y l)ᵀ = move y x (rev l) := by
  simp only [move,rev,hop,transpose_smul,transpose_sum,transpose_mul,transpose_transpose]

theorem move_act (x y : Site n) (l : Link P) :
    induced p n (move x y l) = move x y (act p l) := by
  simp only [move,act,hop,map_smul,map_sum,map_mul,tr,up]

theorem both_act (A : Op (Mode n P)) :
    induced p n (both A) = both (induced p n A) := by rw [both,map_add,tr,both]

theorem move_rev (x : Site n) (l : Link P) : both (move x x (rev l)) = both (move x x l) := by
  rw [← flip_move,both,transpose_transpose,add_comm,both]

theorem rawPair (x : Site n) (v : Fin 4 → P) :
    induced p n (pair v x) = pair (p ∘ v) x := by
  simp only [pair,D,singlet,Function.comp_apply,map_smul,map_sum,map_add,map_mul,up]

variable {v : Copy m → Fin 4 → P} {b : Bool} {u : Copy m ≃ Copy m}

theorem onPair (he : ∀ i j, p (v i j) = v (u i) (action b j)) (x : Site n) (i : Copy m) :
    induced p n (pair (v i) x) = parity b • pair (v (u i)) x := by
  rw [rawPair,show p ∘ v i = fun j => v (u i) (action b j) from funext (he i)]
  exact d_character b (fun j s => (x,v (u i) j,s))

theorem onMean (he : ∀ i j, p (v i j) = v (u i) (action b j)) (x : Site n) :
    induced p n (avgPair v x) = parity b • avgPair v x := by
  rw [avgPair,map_smul,map_sum]
  simp only [onPair p he,← Finset.smul_sum]
  rw [Equiv.sum_comp u (fun i => pair (v i) x),smul_comm]

end Iris
end Plaquette
