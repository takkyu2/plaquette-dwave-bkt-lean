module

public import Plaquette.PetalPort
public import Plaquette.PetalSite
public import Plaquette.SpecDimer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

/-! Swap both species on internal and external tunnelling links. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Iris
open Matrix
set_option synthInstance.maxSize 4096
variable {n r m q : ℕ}

namespace Solid
variable {d N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Twin
open Spec.Dimer
open Spec.Crystal (Grid)
open scoped Plaquette.Seven
variable (b : Bool) (u : Index n d) (x : Grid n d)

theorem direct_tunnel (v : Index n d) (ξ : ℝ) :
    Mol.Dimer.tunnel u v ξ = tunnel u v ξ := by
  simp only [Mol.Dimer.tunnel,Mol.Dimer.crossing,Mol.Dimer.Direct.port_at]
  rfl

theorem through_cell (ξ : ℝ) : tunnel (x,true) (x,false) ξ = tunnel (x,false) (x,true) ξ := by
  rw [← direct_tunnel,← direct_tunnel]
  exact Mol.Dimer.tunnel_rev (by simp) ξ

def permute (n d : ℕ) : Equiv.Perm (Spec.Dimer.Link n d) :=
  (Equiv.refl _).sumCongr ((Equiv.refl _).prodCongr
    ((Equiv.refl _).prodCongr (exchange.prodCongr exchange)))

theorem link_at (r ξ ζ : ℝ) (e : Spec.Dimer.Link n d) :
    moveBy (across b n d) (Spec.Dimer.hop r ξ ζ e) =
      Spec.Dimer.hop r ξ ζ (permute n d e) := by
  rw [Spec.Dimer.hop,map_smul,map_smul,tunnel_at]
  rcases e with x|⟨a,x,i,j⟩
  · change (r*Spec.Crystal.paint x) • ((1:ℝ) • tunnel (x,true) (x,false) ξ) = _
    rw [through_cell]
    rfl
  cases i <;> cases j <;> rfl

theorem h_at (n d : ℕ) (U D μ t α r ξ ζ g : ℝ) :
    moveBy (across b n d) (h n d U D μ t α r ξ ζ g) = h n d U D μ t α r ξ ζ g := by
  rw [h,map_add,map_smul,map_sum,map_sum]
  refine congrArg₂ (· + ·) ?_ (congrArg (g • ·) ?_)
  · exact Fintype.sum_equiv (other n d) _ _ (fun u => core_at b u U D μ t α)
  exact Fintype.sum_equiv (permute n d) _ _ (fun e => link_at b r ξ ζ e)

end Twin
end Solid
end Iris
end Plaquette
