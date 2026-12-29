module

public import Plaquette.MolReserveStrip
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Subtracting half of the bare energy at a prescribed set of cells. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Matrix Tensor NormedSpace
namespace Seam
open Plaquette.Odd Net
open scoped symmDiff Matrix.Norms.Operator

open Mol.Track
open Molecule (Atom Inside)
set_option synthInstance.maxSize 4096
variable {n r m : ℕ} {l : Levels} {U d g μ β τ b γ : ℝ}

variable {C : Board (Labels n r m) n} {b₀ : ℝ}

structure Physical (C : Board (Labels n r m) n) (l : Levels) (U d b₀ : ℝ) : Prop where
  parity : C.p = pbit
  pos : 0 ≤ b₀
  travel : ∀ e, Bound (C.v e) b₀
  exposure : ∀ (s : Finset (Bond n)) (v : Site n) (z : Face r m),
    ∃ W : Sq (Labels n r m), Bound W b₀ ∧
      ∀ A, Commute (C.base s - (2:ℝ) • seat l U d v z - W) ((localRep v z).atSite A)

theorem reserve_local (v : Site n) (z : Face r m) (l : Mol.Levels) (U d : ℝ)
    {X : Finset (Site n)} (hv : v ∈ X) (A : Op Mol.Orb) :
    Commute (reserve r m l U d X - seat l U d v z)
      ((localRep v z).atSite A) := by
  rw [reserve,← add_sum_erase _ _ hv,add_comm (paycell r m l U d v),add_sub_assoc,paycell,
    ← add_sum_erase _ _ (mem_univ z),add_sub_cancel_left]
  refine Commute.add_left (Commute.sum_left _ _ _ fun u hu => Commute.sum_left _ _ _ fun w _ =>
    seat_away (fun he => (mem_erase.mp hu).1 (congrArg Prod.fst he)) _ _ _ _) ?_
  exact Commute.sum_left _ _ _ fun w hw =>
    seat_away (fun he => (mem_erase.mp hw).1 (congrArg Prod.snd he)) _ _ _ _


variable [Nonempty (Labels n r m)]
namespace Physical

theorem reserve_cost (h : Physical C l U d b₀) (hl : Matches l U d) (hβ : 0 ≤ β)
    (s : Finset (Bond n)) (X : Finset (Site n)) :
    let E := reserve r m l U d X
    β * Gibbs.avg ((-β) • (C.base s-E)) E ≤ X.card *
      (Fintype.card (Face r m) * debit β b₀) := by
  intro E
  have he : E.IsSymm := reserve_sym _ _ _ _ _ _
  have ht (v : Site n) (hx : v ∈ X) (z : Face r m) :
      β * Gibbs.avg ((-β) • (C.base s-E)) (seat l U d v z) ≤ debit β b₀ := by
    obtain ⟨W,hw,hc⟩ := h.exposure s v z
    refine retain_cost (localRep v z) hl ((C.base_symm s).sub he) hβ hw h.pos ?_
    intro A
    have hu := (hc A).sub_left (reserve_local v z l U d hx A)
    unfold E
    convert hu using 1
    unfold seat
    module
  change β * Gibbs.avg _ (∑ v ∈ X, ∑ z : Face r m, seat l U d v z) ≤ _
  rw [map_sum,Finset.mul_sum]
  refine le_trans (b:=∑ _ ∈ X, (Fintype.card (Face r m) * debit β b₀)) ?_
    (le_of_eq (by rw [sum_const,nsmul_eq_mul]))
  refine sum_le_sum fun v hx => ?_
  rw [map_sum,Finset.mul_sum]
  exact (sum_le_sum (s:=univ) fun z _ => ht v hx z).trans_eq (by
    rw [sum_const,card_univ,nsmul_eq_mul])

end Physical

end Seam
end Mol
end Plaquette
