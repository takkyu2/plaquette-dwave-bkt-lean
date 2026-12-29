module

public import Plaquette.SpecOrbital
public import Plaquette.SailResult
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Entrywise identification of the complete two-molecule Hamiltonian, pair observable and seam. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
namespace Dimer
namespace Direct
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Plaquette.Lattice Crystal
open Seven (slot)
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {n d : ℕ}
variable (u : Index n d)

theorem port_at (k : Port) (q : Bool) : port u k q = Spec.Dimer.port u k q := by
  cases k with
  | inl j =>
    rw [port,source,arm_eq,map_sub,raw_act,raw_act]
    rfl
  | inr a =>
    rw [port,source,raw_act]
    rfl

theorem dimer_hop (r ξ ζ : ℝ) (e : Link n d) :
    hop r ξ ζ e = Spec.Dimer.hop r ξ ζ e := by
  simp only [hop,tunnel,crossing,port_at]
  rfl

theorem direct_h (n d : ℕ) (U D μ t α r ξ ζ g : ℝ) :
    Spec.Dimer.h n d U D μ t α r ξ ζ g = h n d U D μ t α r ξ ζ g := by
  rw [h,h0]
  simp only [core_at,dimer_hop]
  rfl

theorem direct_pair (x : Grid n d) (i : Bool) : dPlus x i = Spec.Dimer.dPlus x i := by
  simp only [dPlus,pairD,Seven.pairD,Plaquette.D,singlet,map_smul,map_sum,map_add,map_mul,raw_create]
  rfl

theorem measure (σ : Option Bool) (x : Grid n d) :
    observable σ x = Spec.Dimer.observable σ x := by
  cases σ <;> simp only [observable,direct_pair] <;> rfl

theorem direct_corr (H : Op (Sites n d)) (β : ℝ) (σ : Option Bool) :
    Spec.Dimer.correlation H β σ = correlation H β σ := by
  funext x y
  rw [correlation,measure,measure]
  rfl

theorem direct_forward (a : Fin n) (x : Grid n d) (g ξ ζ : ℝ) :
    forward a x g ξ ζ = Spec.Dimer.forward a x g ξ ζ := by
  simp only [forward,port_at]
  rfl

theorem direct_z (H : Op (Sites n d)) (a : Fin n) (b : Crystal.Cycle d) (g ξ ζ β : ℝ) :
    Spec.Dimer.twistZ H a b g ξ ζ β = twistZ H a b g ξ ζ β := by
  funext θ
  simp only [twistZ,twisted,arrival,direct_forward]
  rfl

end Direct
end Dimer
end Mol
end Plaquette
