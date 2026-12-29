module

public import Plaquette.Virial
public import Plaquette.Linked
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel

/-! Two derivatives of a simultaneous rotation of the two spins
on an internal edge. The y component includes i. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ]

set_option maxHeartbeats 600000 in
theorem same_algebra {A P Q X U Y V Z W : Sq κ} {p : ℝ} (hp : p*p = 1)
    (hP : lie A P = 0) (hQ : lie A Q = 0) (hX : lie A X = 0) (hU : lie A U = 0)
    (hY : lie A Y = (-p) • Z) (hV : lie A V = (-p) • W)
    (hZ : lie A Z = (-p) • Y) (hW : lie A W = (-p) • V) (c j z f : ℝ) :
    lie A (lie A (spinTerm c j z f P Q X U Y V Z W)) =
      (-2*(j+z)) • (Y*V + Z*W) - f • (Z*Q + P*W) := by
  have he (B : Sq κ) : (-p) • (-p) • B = B := by rw [smul_smul,neg_mul_neg,hp,one_smul]
  simp only [spinTerm,lie_add,lie_sub,lie_mul,lie_smul,hP,hQ,hX,hU,hY,hV,hZ,hW,
    zero_mul,mul_zero,zero_add,add_zero,smul_zero,zero_sub,neg_lie,
    Matrix.smul_mul,Matrix.mul_smul,smul_add,he]
  module

theorem spin_XY : lie rx ry = -rz := by
  rw [lie,rx_ry,ry_rx]
  module
theorem spin_XZ : lie rx rz = -ry := by
  rw [lie,rx_rz,rz_rx]
  module
theorem spin_XP : lie rx sieve = 0 := by rw [lie,rx_r,rx_l,sub_self]
theorem spin_XX : lie rx rx = 0 := sub_self _

namespace Net
variable {κ I E : Type} [Fintype κ] [DecidableEq κ] [DecidableEq I]
    [Fintype E] (G : Net κ I E)


variable {s : Finset I} {i : I}

theorem pole_action (hi : i ∈ s) (A : Op Orb) :
    lie (G.pole s) ((G.site i).atSite A) = polarity (G.odd i) • (G.site i).atSite (lie rx A) := by
  rw [pole,lie_first,sum_eq_single_of_mem i hi
    (fun j _ hj => lie_eq_zero (G.on_east j i (by simpa using hj.symm) _).symm),
    east,Rep.x,lie_scale,lie_map]

theorem pole_P (hi : i ∈ s) : lie (G.pole s) (G.site i).P = 0 := by
  rw [Rep.P,G.pole_action hi,spin_XP,map_zero,smul_zero]

theorem pole_east (hi : i ∈ s) : lie (G.pole s) (G.east i) = 0 := by
  rw [east,Rep.x,lie_smul,G.pole_action hi,spin_XX,map_zero,smul_zero,smul_zero]

theorem pole_north (hi : i ∈ s) :
    lie (G.pole s) (G.north i) = (-polarity (G.odd i)) • G.up i := by
  rw [north,Rep.y,G.pole_action hi,spin_XY,map_neg,smul_neg,neg_smul]
  rfl

theorem pole_up (hi : i ∈ s) :
    lie (G.pole s) (G.up i) = (-polarity (G.odd i)) • G.north i := by
  rw [up,Rep.z,G.pole_action hi,spin_XZ,map_neg,smul_neg,neg_smul]
  rfl

theorem spin_cost (e : E) (he : G.p e = G.q e) (hl : G.left e ∈ s) (hr : G.right e ∈ s) :
    G.cost s e =
      (-2*(jj+zz)) • (G.north (G.left e)*G.north (G.right e) + G.up (G.left e)*G.up (G.right e)) -
      ff • (G.up (G.left e)*(G.r e).P + (G.l e).P*G.up (G.right e)) := by
  rw [cost,G.W_same e he]
  apply same_algebra (force (G.p e)) (G.pole_P hl) (G.pole_P hr) (G.pole_east hl)
    (G.pole_east hr) (G.pole_north hl) _ (G.pole_up hl) _
  · rw [he]; exact G.pole_north hr
  · rw [he]; exact G.pole_up hr

end Net
end Lattice
end Plaquette
