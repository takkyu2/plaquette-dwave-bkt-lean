module

public import Plaquette.CanopyJoin
public import Plaquette.CanopyPrice
public import Plaquette.CanopyDominate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Single-cut bound in terms of the Dirichlet cost of the copied potentials. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
open Surface Mirror Tensor
namespace Canopy
set_option synthInstance.maxSize 4096

variable {n d : ℕ} {B : Type} [Fintype B]

variable {T : Type} [Fintype T] [DecidableEq T] {r : T → T} {c : Bool → T → ℂ}
variable {τ α : Type} [Fintype τ] [DecidableEq τ] [Nonempty τ]
    {H : α → Sq τ} {l : List α} {F : Grid n d × T → Duo τ α}
    {D : ℝ} {a : Fin n} {b : Cycle d}


structure Cut (H : α → Sq τ) (l : List α) (F : Grid n d × T → Duo τ α)
    (r : T → T) (D : ℝ) (a : Fin n) (b : Cycle d) where
  K : Type
  C : Type
  [fk : Fintype K]
  [dk : DecidableEq K]
  [nk : Nonempty K]
  [fc : Fintype C]
  [dc : DecidableEq C]
  A : Surface.Slice C K α
  P : Sq K
  B : Half a d × T → Duo K α
  G : Edge a d × T → Bool → Signal C α
  frame : Grove.Frame H F A P B (routed a b r)
  orth : Signals l G D
  sends : ∀ i, Coupled A (G i) (B (hit a i))

attribute [instance] Cut.fk Cut.dk Cut.nk Cut.fc Cut.dc

theorem Cut.reflect (W : Cut H l F r D a b) (hc : Twin r c) (v : Part → ℝ) (f : Field Part n d) :
    ‖Grove.series H l F (value v f c)‖^2 ≤ Real.exp (2*(3*price c D)*gap a b f) *
      ‖Grove.series H l F (value v (copy a b f false) c)‖ *
      ‖Grove.series H l F (value v (copy a b f true) c)‖ := by
  have he := W.frame.across W.orth W.sends (w := cross a b f c) rfl
    (hc.joined a b v f) (hc.copied a b v f false) (hc.copied a b v f true)
  refine he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr ?_) (norm_nonneg _)) (norm_nonneg _))
  linarith only [cross_sum a b f c D]

end Canopy
end Crystal
end Plaquette
