module

public import Plaquette.ReserveStrip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! The Gibbs cost of spending the reserve at any prescribed set of cells. Hopping signs and all other cells are left in the thermal state. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Odd
open scoped symmDiff

open Tensor Square Net
set_option synthInstance.maxSize 4096
variable {n r m q : ℕ} {l : Local.Levels} {U d g lam μ β : ℝ}

theorem reserve_local (v : Site n) (z : Face r m) (l : Local.Levels) (U d : ℝ)
    {X : Finset (Site n)} (hv : v ∈ X) (A : Op Local.Orb) :
    Commute (reserve r m l U d X - seat l U d v z)
      (Local.ambient (place v z) (doubled n r m) A) := by
  rw [reserve,← add_sum_erase _ _ hv,add_comm (paycell r m l U d v),add_sub_assoc,paycell,
    ← add_sum_erase _ _ (mem_univ z),add_sub_cancel_left]
  refine Commute.add_left (Commute.sum_left _ _ _ fun u hu => Commute.sum_left _ _ _ fun w _ =>
    seat_away (fun he => (mem_erase.mp hu).1 (congrArg Prod.fst he)) _ _ _ _) ?_
  exact Commute.sum_left _ _ _ fun w hw =>
    seat_away (fun he => (mem_erase.mp hw).1 (congrArg Prod.snd he)) _ _ _ _

variable {V : Bond n → Sq (Labels n r m)} {H : Sq (Labels n r m)}
    [Nonempty (Labels n r m)]

theorem reserve_cost (h : Local.Matches l U d) (hβ : 0 ≤ β)
    (hv : ∀ e, Across (doubled n r m) e (V e) (outerBudget m q g lam))
    (hH : H = center (doubled n r m) q U d g lam μ + ∑ e, V e) (hs : H.IsSymm)
    (X : Finset (Site n)) :
    let E := reserve r m l U d X
    let b := contact r m q g lam (Local.mu l.X l.Y - μ)
    β * Gibbs.avg ((-β) • (H-E)) E ≤ X.card *
      (Fintype.card (Face r m) * debit β b) := by
  intro E b
  have he : E.IsSymm := reserve_sym _ _ _ _ _ _
  have ht (v : Site n) (hx : v ∈ X) (z : Face r m) :
      β * Gibbs.avg ((-β) • (H-E)) (seat l U d v z) ≤ debit β b := by
    refine retain_cost (place v z) (doubled n r m) h (hs.sub he) hβ (exposed_bound hv v z)
      (contact_nonneg _ _ _ _ _ _) ?_
    intro A
    have hu := (exposed_away hv v z A (l:=l) (U:=U) (d:=d) (μ:=μ)).sub_left
      (reserve_local v z l U d hx A)
    rw [hH]
    unfold E
    convert hu using 1
    unfold seat retain
    module
  change β * Gibbs.avg _ (∑ v ∈ X, ∑ z : Face r m, seat l U d v z) ≤ _
  rw [map_sum,Finset.mul_sum]
  refine le_trans (b:=∑ _ ∈ X, (Fintype.card (Face r m) * debit β b)) ?_
    (le_of_eq (by rw [sum_const,nsmul_eq_mul]))
  refine sum_le_sum fun v hx => ?_
  rw [map_sum,Finset.mul_sum]
  exact (sum_le_sum (s:=univ) fun z _ => ht v hx z).trans_eq (by
    rw [sum_const,card_univ,nsmul_eq_mul])

end Odd
end Plaquette
