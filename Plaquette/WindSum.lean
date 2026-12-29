module

public import Plaquette.WallCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! Fourier transform of the exact finite crossing expansion, including the two signs of charge. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker Matrix.Norms.Operator
open NormedSpace Filter Topology


variable {C α : Type} [Fintype C] [DecidableEq C]


namespace Phase
variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [DecidableEq ι]


variable (a : Slice C κ α) (w : C → ℝ)

def atom (u : α) : Mirror.Field κ :=
  wave (a.stay u) 0 + ∑ i, wave (a.pass u i) (w i)

omit [Fintype κ] [DecidableEq κ] in
theorem atom_eq (u : α) :
    ∑ c, wave (a.step u c) (charge w c) = atom a w u := by
  have he (c : Fock C) : wave (a.step u c) (charge w c) =
      (if c = ∅ then wave (a.stay u) 0 else 0) +
      ∑ i, if c = {i} then wave (a.pass u i) (w i) else 0 := by
    by_cases hn : c = ∅
    · subst c; simp [Slice.step_nil,charge]
    have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
    by_cases ht : c.card = 1
    · obtain ⟨i,rfl⟩ := card_eq_one.mp ht; simp [Slice.step_one,charge]
    have hh (i : C) : c ≠ {i} := by rintro rfl; simp at ht
    rw [a.step_extra _ _ (by omega)]
    funext x
    simp [hh,hn,wave]
    right; ext; simp
  simp only [he,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  rw [sum_comm]
  simp [atom]

def word (l : List α) : Mirror.Field κ := (l.map (atom a w)).prod

theorem path_field (o : ι → ℕ) (A : ι → α → Sq κ) (l : List α) :
    word a w l = ∑ h, wave (a.history o A l h ∅) (count w l h) := by
  induction l with
  | nil =>
    change word a w [] = ∑ h : Unit, wave (a.history o A [] h ∅) (count w [] h)
    funext x
    simp [word,Slice.history,count,unphased]
  | cons u l ih =>
    change atom a w u * word a w l =
      ∑ h : Fock C × Paths C l, wave (a.history o A (u::l) h ∅) (count w (u::l) h)
    rw [← atom_eq,ih,Fintype.sum_prod_type,Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact sum_congr rfl fun h _ => by rw [Waves.product,history_empty,count]

theorem path_read (o : ι → ℕ) (A : ι → α → Sq κ) (l : List α) (θ : ℝ) :
    read (word a w l) θ =
      (a.vector o A l ∅) ⬝ᵥ (cs θ (count w l)*a.vector o A l ∅) := by
  rw [path_field a w o A,Mirror.read,Finset.sum_apply,trace_sum,Complex.re_sum,dotProduct]
  refine sum_congr rfl fun h _ => ?_
  rw [show ((wave (a.history o A l h ∅) (count w l h) θ).trace).re = _ from read_wave _ _ _,Pi.mul_apply,cs,Slice.vector,mul_comm θ]
  ring

theorem phase_vacuum (l : List α) (n : ℕ) (θ : ℝ) :
    a.vacuum l n ⬝ᵥ (cs θ (count w (subdivide n l))*a.vacuum l n) =
      read (word (a.dilute (dt n)) w (subdivide n l)) θ :=
  (path_read _ _ Fin.val (markScale (four (0:Duo κ α) 0) (dt n)) _ θ).symm

end Phase

end Surface
end Plaquette
