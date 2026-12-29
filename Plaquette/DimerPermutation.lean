module

public import Plaquette.DimerSwap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-! Symmetry of the two classes of links, including unequal species and the complement of P_f. -/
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


namespace Exchange
open Seven (orbital exchange)


def portPerm : Equiv.Perm Port :=
  (bit.prodCongr (Equiv.refl Bool)).sumCongr (orbital exchange)

theorem move_source (k : Port) (q : Bool) :
    (localChange false true).push (source k q) = source (portPerm k) q := by
  rcases k with ⟨j,u⟩|a
  · have h := changed_arm false true (!j) u q
    rw [show Seven.Prism.orbitalAt true (!j) = j by simp [Seven.Prism.orbitalAt]] at h
    exact h
  change (localChange false true).push (act1 q a) = _
  rw [changed_mode,show (phase false).val a = 1 from rfl,one_smul]
  rfl

theorem move_port (i : Index n d) (k : Port) (q : Bool) :
    (move n d).push (port i k q) = port (swap n d i) (portPerm k) q := by
  rw [port,at_raw,move_source]
  rfl

theorem move_tunnel (i j : Index n d) (ξ : ℝ) :
    (move n d).push (tunnel i j ξ) = tunnel (swap n d i) (swap n d j) ξ := by
  rw [tunnel,map_sum,tunnel]
  apply Fintype.sum_equiv portPerm
  intro k
  have hw : weight ξ (portPerm k) = weight ξ k := by cases k <;> rfl
  simp only [hw,crossing,map_smul,map_sub,map_mul,move_port]

def edges (n d : ℕ) : Equiv.Perm (Link n d) :=
  (Equiv.refl _).sumCongr ((Equiv.refl _).prodCongr
    ((Equiv.refl _).prodCongr (bit.prodCongr bit)))

theorem move_hop (r ξ ζ : ℝ) (e : Link n d) :
    (move n d).push (hop r ξ ζ e) = hop r ξ ζ (edges n d e) := by
  rw [hop,map_smul,map_smul,move_tunnel]
  rcases e with x|⟨a,x,i,j⟩
  · change (r*paint x) • ((1:ℝ) • tunnel (x,true) (x,false) ξ) = _
    rw [tunnel_rev (i:=(x,false)) (j:=(x,true)) (by simp)]
    rfl
  cases i <;> cases j <;> rfl

theorem invariant (S : Solid n) (g : ℝ) (d : ℕ) :
    (move n d).push (S.physical d g) = S.physical d g := by
  rw [Solid.physical,h,map_add,cores,map_smul,map_sum]
  rw [← Equiv.sum_comp (edges n d) (hop S.r S.ξ S.ζ)]
  simp only [move_hop]

end Exchange

end Dimer
end Mol
end Plaquette
