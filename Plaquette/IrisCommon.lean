module

public import Plaquette.IrisSeven
public import Plaquette.IrisFour
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Pair correlations on equal molecular labels are invariant under changing the label. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Iris
open Matrix NormedSpace Filter Topology
set_option synthInstance.maxSize 4096
variable {n r m q : ℕ} {β : ℝ}

namespace Sevenfold
open Molecule

theorem equal (r m : ℕ) (U d μ t α g C ν β : ℝ) :
    EqualDiagonal (model r m U d μ t α g C ν) (corner r) β := by
  intro n x y i j
  obtain ⟨b,w,rfl⟩ := hit i j
  have hm (k : Copy m) :
      let G := model r m U d μ t α g C ν
      let v := corner (m:=m) r
      corr G none β (v k) (v k) x y = corr G none β
        (v (relabel false w k)) (v (relabel false w k)) x y := by
    refine diagonal_move (perm_fixed r m U d μ t α g C ν w) ?_
    intro z
    exact rawPair _ _ _
  cases b
  · exact hm i
  refine Eq.trans ?_ (hm (swapCopy m i))
  refine diagonal_move (fixed r m U d μ t α g C ν false) ?_
  intro z
  have he (a : Copy m) (l : Fin 4) :
      rotate r m false (corner r a l) = corner r (swapCopy m a) (action false l) := rfl
  rw [onPair _ (v:=corner r) (u:=swapCopy m) (b:=false) he]
  exact one_smul ℝ _

end Sevenfold

end Iris
end Plaquette
