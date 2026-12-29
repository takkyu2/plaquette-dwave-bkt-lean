module

public import Plaquette.CAR
public import Plaquette.Model
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Algebra.BigOperators.Fin

/-! Spin and spatial character of the microscopic operator. -/

@[expose] public section
noncomputable section
open Matrix Finset

namespace Plaquette

variable {ι : Type} [Fintype ι] [DecidableEq ι] (o : ι → ℕ)

theorem singlet_symm (v w : Bool → ι) : singlet o v w = singlet o w v := by
  rw [singlet, singlet, add_comm]

theorem D_edges (u : Fin 4 → Bool → ι) :
    D o u = (1/8 : ℝ) • (singlet o (u 0) (u 1) - singlet o (u 1) (u 2) +
      singlet o (u 2) (u 3) - singlet o (u 3) (u 0)) := by
  rw [D, Fin.sum_univ_four, show (3:Fin 4)+1=0 from rfl,
    show (1:Fin 4)+1=2 from rfl, show (2:Fin 4)+1=3 from rfl]
  norm_num [sub_eq_add_neg]

theorem D_quarter (u : Fin 4 → Bool → ι) :
    D o (fun i => u (i+1)) = -D o u := by
  rw [D_edges, D_edges, show (3:Fin 4)+1=0 from rfl,
    show (1:Fin 4)+1=2 from rfl, show (2:Fin 4)+1=3 from rfl, zero_add]
  module

theorem D_axis (u : Fin 4 → Bool → ι) :
    D o (fun i => u (1-i)) = D o u := by
  rw [D_edges, D_edges, sub_zero, sub_self, show (1:Fin 4)-2=3 from rfl,
    show (1:Fin 4)-3=2 from rfl, singlet_symm o (u 1) (u 0),
    singlet_symm o (u 0) (u 3), singlet_symm o (u 3) (u 2), singlet_symm o (u 2) (u 1)]
  module

variable {X : Type} [Fintype X]

def spinFlip (v : X → Bool → ι) (b : Bool) : Op ι :=
  ∑ x : X, hop o (v x b) (v x (!b))

theorem flip_bracket (ho : Function.Injective o) {v : X → Bool → ι}
    (hv : ∀ x y s t, v x s = v y t → x = y ∧ s = t) (b s : Bool) (x : X) :
    spinFlip o v b * create o (v x s) - create o (v x s) * spinFlip o v b =
      if (!b) = s then create o (v x b) else 0 := by
  simp only [spinFlip, Finset.sum_mul, Finset.mul_sum, ← sum_sub_distrib, hop_bracket o ho]
  rw [sum_eq_single_of_mem x (mem_univ _)]
  · have h : v x (!b) = v x s ↔ (!b) = s :=
      ⟨fun e => (hv _ _ _ _ e).2, fun e => by rw [e]⟩
    simp only [h]
  · intro y _ h
    exact ite_eq_right (fun he => h (hv _ _ _ _ he).1)

theorem singlet_spin (ho : Function.Injective o) {v : X → Bool → ι}
    (hv : ∀ x y s t, v x s = v y t → x = y ∧ s = t) (b : Bool) (x y : X) :
    Commute (spinFlip o v b) (singlet o (v x) (v y)) := by
  let T := spinFlip o v b
  have step (a d : Op ι) : T * (a*d) - (a*d)*T =
      (T*a - a*T)*d + a*(T*d - d*T) := by noncomm_ring
  have h : T * singlet o (v x) (v y) - singlet o (v x) (v y) * T = 0 := by
    rw [singlet, mul_add, add_mul, add_sub_add_comm, step, step]
    unfold T
    cases b <;> simp [flip_bracket o ho hv, car_pp o ho]
  exact sub_eq_zero.mp h

theorem D_spin (ho : Function.Injective o) {v : X → Bool → ι}
    (hv : ∀ x y s t, v x s = v y t → x = y ∧ s = t) (b : Bool) (u : Fin 4 → X) :
    Commute (spinFlip o v b) (D o (fun i => v (u i))) := by
  unfold D
  apply Commute.smul_right
  apply Commute.sum_right
  intro i _
  exact (singlet_spin o ho hv b _ _).smul_right _

end Plaquette
