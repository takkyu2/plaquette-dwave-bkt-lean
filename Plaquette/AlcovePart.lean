module

public import Plaquette.AlcoveLinks
public import Plaquette.AlcoveTight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing

/-! Local data for the Gibbs estimate at the exact isolated chemical crossing. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

open Matrix Tensor NormedSpace Local Cellar.Duo Square
namespace Alcove
set_option synthInstance.maxSize 4096
variable {τ : Type} [Fintype τ] [DecidableEq τ] {n r m q : ℕ}
    {l : Levels} {U d β g lam b : ℝ} {j k : ℤ}
    {f : Amplify (Space n r m) τ} {V : Bond n → Sq τ} {Y : Sq τ}

def crossAt (l : Levels) := Local.mu l.X l.Y

theorem assemble (h : Matches l U d) (hb : Mild β (contact r m q g lam 0))
    (hv : ∀ e, Across f e (V e) (outerBudget m q g lam))
    (hn : ∀ x z e, Neutral (place x z) f l (V e))
    (hy : Y = center f q U d g lam (crossAt l) + ∑ e, V e) :
    Crystal f l U d β (contact r m q g lam 0) Y := by
  refine ⟨h,hb,contact_nonneg ..,?_⟩
  intro x z
  let W := exposed f q g lam (crossAt l) l V x z
  have hw := exposed_bound (μ:=crossAt l) (l:=l) hv x z
  rw [crossAt,sub_self] at hw
  refine ⟨W,hw,?_,?_⟩
  · rw [hy];exact exposed_away hv x z
  unfold W
  rw [exposed,chemical,crossAt,sub_self,zero_smul,map_zero,zero_add]
  exact (inner f l x z q g lam).add (Neutral.sum (fun e _ => hn x z e))

end Alcove
end Plaquette
