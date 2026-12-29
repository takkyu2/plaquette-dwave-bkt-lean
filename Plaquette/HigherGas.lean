module

public import Plaquette.GasExact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! On a nonempty connected set the only linear term is the unmodified singleton of the residual factor. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Polymer
open scoped Classical

variable {α : Type} {G : Contact α} {A B D E U V : Finset α} {x y : α}
variable [DecidableEq α] {R : Type} [CommRing R] [Algebra ℂ R]
    {f : Finset α → R} {u : α → R} {w : α → ℂ}


def higher (G : Contact α) (D : Finset α) (w : α → ℂ) (f : Finset α → R) :=
  fuse (fun A B => if 2 ≤ A.card+B.card then piece G w (fringe G D A) B • f A else 0)

theorem dressed_large (G : Contact α) (D : Finset α) (w : α → ℂ) (f : Finset α → R)
    (he : 2 ≤ A.card) : dressed G D w f A = higher G D w f A := by
  refine sum_congr rfl fun U _ => sum_congr rfl fun V _ => ?_
  dsimp only
  by_cases h : U∪V=A
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left (show 2 ≤ U.card+V.card by
      rw [← h] at he; exact he.trans (card_union_le ..))]
  rw [ite_eq_right h,ite_eq_right h]

omit [Algebra ℂ R] in
theorem one_renew (G : Contact α) (he : f ∅ = 1) (u : α → R) (x : α) :
    renew G f u {x} = u x := by
  have hf : Fits G {x} := by simp [Fits]
  rw [hf.renew he u,prod_singleton]

theorem dressed_split (h : gas G w {x} ≠ 0) (D : Finset α) (f : Finset α → R) :
    dressed G D w f {x} = f {x} + higher G D w f {x} := by
  have hu : piece G w (fringe G D ∅) {x} = 0 := by
    have he : fringe G D ∅ = ∅ := by ext; simp
    rw [he,piece,show ({x}:Finset α) = insert x ∅ from rfl,mob_insert _ (notMem_empty x),mob_empty,mob_empty,
      quotGas,quotGas,sdiff_empty,sdiff_empty,show insert x (∅:Finset α) = {x} from rfl,div_self h,gas_empty,div_one,sub_self]
  simp only [dressed,higher,fuse,show ({x}:Finset α) = insert x ∅ from rfl,
    sum_powerset_insert (notMem_empty x)]
  simp [hu,add_comm]

end Polymer
end Plaquette
