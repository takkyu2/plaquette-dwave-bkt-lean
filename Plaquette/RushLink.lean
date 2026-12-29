module

public import Plaquette.RushScale
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Both spins on a fixed link, uniformly in all Peierls phases. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Charge
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {ι κ J : Type} [Fintype κ] [DecidableEq κ]
  {A B C D X Y W H : CM κ} {K R a b t u v : ℝ} {s : Bool} {z : ℂ}

variable [Fintype ι] [DecidableEq ι] [Fintype J] {P I E : Type} [Fintype P] [DecidableEq P]
  {n : ℕ} {f g : J → ι}

def linkRate (l : Link P) := |l.2.2| * (6+6)
def invert (l : Link P) : Link P := (l.2.1,l.1,l.2.2)

theorem move_conj (x y : Site n) (l : Link P) :
    (move x y l)ᵀ = move y x (invert l) := by
  simp only [move,transpose_smul,transpose_sum,hop_conj,invert]

theorem row (l : Link P) {u v : Site n → Site n}
    (hu : Function.Injective u) (hv : Function.Injective v) {w : Site n → ℂ}
    (hw : ∀ x, ‖w x‖ ≤ 1) :
    Load basic (∑ x, w x • liftR (move (u x) (v x) l)) (linkRate l) := by
  have hl (s : Bool) := hop_load (cover l.2.1 s hv) (cover l.1 s hu) hw
  have ht (x : Site n) :
      w x • liftR (move (u x) (v x) l) =
        (↑(-l.2.2):ℂ) • ∑ s : Bool, w x • liftR (hop order (v x,l.2.1,s) (u x,l.1,s)) := by
    rw [move,lift_scale,liftR_sum,smul_comm (w x),Finset.smul_sum]
  simp_rw [ht]
  rw [← Finset.smul_sum,sum_comm,Fintype.sum_bool,linkRate,← abs_neg l.2.2]
  exact ((hl true).add (hl false)).real _

theorem load_both (l : Link P) :
    Load basic (∑ x : Site n, liftR (both (move x x l))) (linkRate l + linkRate l) := by
  have ht (q : Link P) := row (n:=n) q Function.injective_id Function.injective_id
    (w:=fun _ => 1) (by simp)
  simp only [one_smul,id_eq] at ht
  simp only [both,liftR_add,move_conj,Finset.sum_add_distrib]
  exact (ht l).add (ht (invert l))

end Charge
end Plaquette
