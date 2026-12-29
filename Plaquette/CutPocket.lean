module

public import Plaquette.CutPlace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-! The two molecular cores and the entire intra-cell hop on both sides of the cut. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

namespace Dimer
open Crystal Mirror
open Crystal (step)
set_option synthInstance.maxSize 4096
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n d : ℕ}


namespace Fold
open Surface
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable (S : Solid n) (g : ℝ)


def pocket (v : Station ι) (p : ℝ) :=
  (∑ i, atCore (v i) S.l p i) - (g*(S.r*p)) • conduit (v false) (v true) S.ξ

def localPart (x : Grid n d) := pocket S g (stage x) (paint x)

variable (a : Fin n) (b : Cycle d)
def here (x : Half a d) := pocket S g (desk a x) (paint (cells a b false x))

theorem pocket_grade (v : Station ι) (p : ℝ) : Grade (Mirror.parity ι) (pocket S g v p) 1 :=
  grade_sub (Grade.sum fun _ _ => grade_core _ _ _ _) ((conduit_grade ..).scale _)

theorem here_left (x : Half a d) :
    sendL a b (here S g a b x) = localPart S g (cells a b false x) := by
  simp only [sendL,here,pocket,localPart,map_sub,map_sum,map_smul,core_left,conduit_left,land_desk]

theorem here_right (x : Half a d) :
    sendR a b (here S g a b x) = localPart S g (cells a b true x) := by
  have hr (i : Bool) (k l : Orb) :
      (colors a d).val (desk a x i k) = (colors a d).val (desk a x i l) := rfl
  have he (i : Bool) := core_right (plan a b) (colors a d) _ (hr i)
  have hc : paint (cells a b true x) = -paint (cells a b false x) := color_flip a b _ _
  simp only [sendR,here,pocket,localPart,map_sub,map_sum,map_smul,
    he,
    conduit_right (plan a b) (colors a d) (common a x false) (common a x true)
      (isolated a x),land_desk,hc,tint_sq,mul_neg,one_smul,smul_neg,neg_smul]

end Fold


end Dimer
end Mol
end Plaquette
