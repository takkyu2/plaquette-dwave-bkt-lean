module

public import Plaquette.RushLink
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Sum over a fixed cell's labels only after bounding its entire lattice of translates. -/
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

variable [Fintype I] [Fintype E] (c : Cell P I E) (β : ℝ) (w : Bond n → ℝ)

def innerRate :=
  (∑ p, localRate c.U (c.potential p)) + ∑ i, (linkRate (c.inner i) + linkRate (c.inner i))
def outerRate := ∑ e, ∑ i, (linkRate (c.outer e i) + linkRate (c.outer e i))

omit [Fintype E] in
theorem at_cells (n : ℕ) :
    Load basic (∑ x : Site n, liftR (onsite c x)) (innerRate c) := by
  simp only [onsite,liftR_add,liftR_sum,Finset.sum_add_distrib]
  rw [innerRate]
  rw [sum_comm,sum_comm (s:=univ) (t:=univ) (f:=fun x : Site n => fun i : I =>
    liftR (both (move x x (c.inner i))))]
  exact (load_sum fun p _ => repulsion p _ _).add (load_sum fun i _ => load_both (c.inner i))

omit [Fintype I] in
theorem edge_cost (a : Bool) :
    Load basic (∑ x : Site n, (phase (w (x,a)) • liftR (transfer c (x,a)) +
        phase (-w (x,a)) • liftR (transfer c (x,a))ᵀ))
      (∑ i, (linkRate (c.outer a i) + linkRate (c.outer a i))) := by
  have hi : Function.Injective (fun x : Site n => tip (x,a)) := fun _ _ he => add_right_cancel he
  simp only [transfer,transpose_sum,move_conj,liftR_sum,Finset.smul_sum,
    ← Finset.sum_add_distrib]
  rw [sum_comm]
  refine load_sum fun i _ => ?_
  rw [Finset.sum_add_distrib]
  exact (row (c.outer a i) Function.injective_id hi (w:=fun x => phase (w (x,a)))
    (fun _ => (phase_norm _).le)).add
      (row (invert (c.outer a i)) hi Function.injective_id (w:=fun x => phase (-w (x,a)))
        (fun _ => (phase_norm _).le))

omit [Fintype I] in
theorem at_links :
    Load basic (∑ e, (phase (w e) • liftR (transfer c e) +
        phase (-w e) • liftR (transfer c e)ᵀ)) (outerRate c) := by
  rw [Fintype.sum_prod_type,sum_comm]
  exact load_sum fun a _ => edge_cost c w a

end Charge
end Plaquette
