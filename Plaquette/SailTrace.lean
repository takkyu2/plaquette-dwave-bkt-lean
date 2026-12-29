module

public import Plaquette.SailFold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! Return the twisted trace to the physical Fock space and remove the scalar energy displacement. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

namespace Dimer
open Crystal Mirror
open Crystal (step)
set_option synthInstance.maxSize 4096
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n d : ℕ}


namespace Fold
open Surface
open Crystal (step)
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Surface.Bins Mol.Optic Time
variable {N m : ℕ} {β δ g : ℝ} {I J : Type}


open Surface.Phase Filter Topology

open NormedSpace

variable (S : Solid n) (g : ℝ) (a : Fin n) (b : Cycle d)
def openSide := slab S g a b - (S.baseline d/2) • 1

theorem unshift (hd : 0 < d) (he : Even d) :
    sendL a b (openSide S g a b) + sendR a b (openSide S g a b) +
      (foldMap a b).push (fence S g a d) = -(S.physical d g) := by
  have hh := divide S g a b hd
  rw [S.total hd] at hh
  change -(S.physical d g - S.baseline d • (1:Op (Sites n d))) = _ at hh
  rw [neg_sub,sub_eq_add_neg] at hh
  simp only [openSide,map_sub,map_smul,map_one,push_fence S g a b he]
  rw [show -(S.physical d g) = (sendL a b (slab S g a b) + sendR a b (slab S g a b) +
      ∑ t, edge S g a b t) - S.baseline d • 1 by rw [← hh];abel]
  module

theorem phase_h (hd : 0 < d) (he : Even d) (x : ℝ) :
    (foldMap a b).pushC (twin (openSide S g a b) x + phased S a d g x) =
      -twisted (S.physical d g) a b g S.ξ S.ζ x := by
  have ht : (foldMap a b).pushC (twin (openSide S g a b) x) =
      liftR (sendL a b (openSide S g a b) + sendR a b (openSide S g a b)) :=
    twin_eq _ _ _ _
  rw [map_add,ht,send_phase S g a b he,← add_assoc,← liftR_add,unshift S g a b hd he,
    Crystal.liftR_neg,twisted]
  abel

theorem phase_Z (hd : 0 < d) (he : Even d) (β x : ℝ) :
    twistZ (S.physical d g) a b g S.ξ S.ζ β x =
      (Mirror.run (openSide S g a b) (phased S a d g) β x).trace := by
  rw [twistZ,← (foldMap a b).traceC (Mirror.run (openSide S g a b) (phased S a d g) β x),Mirror.run,
    Signed.pushC_exp,Signed.scale,phase_h S g a b hd he,neg_smul,smul_neg]

theorem trace_pos {H : Op (Sites n d)} (hH : H.IsSymm) (ξ ζ β x : ℝ) :
    0 < (twistZ H a b g ξ ζ β x).re := by
  have hs : (dbl ((-β) • twisted H a b g ξ ζ x)).IsSymm := by
    rw [IsSymm,dbl_star,conjTranspose_smul,star_trivial,twist_sym hH]
  have hp := exp_trace_pos hs
  rw [← dbl_exp,dbl_trace] at hp
  exact pos_of_mul_pos_right hp (by norm_num)

theorem trace_real {H : Op (Sites n d)} (hH : H.IsSymm) (ξ ζ β x : ℝ) :
    (twistZ H a b g ξ ζ β x).im = 0 := by
  have hs : ((-β) • twisted H a b g ξ ζ x).IsHermitian := by
    rw [IsHermitian,conjTranspose_smul,star_trivial,twist_sym hH]
  rw [twistZ,← Complex.conj_eq_iff_im,← Complex.star_def,← trace_conjTranspose,hs.exp.eq]

theorem trace_cost (hd : 0 < d) (he : Even d) (hg : 0 ≤ g) (hb : 0 < β)
    {x : ℝ} (hx : 0 < x) :
    let z := twistZ (S.physical d g) a b g S.ξ S.ζ β
    2*((z 0).re - (z x).re) ≤ β * (z 0).re * Mirror.response β z * x^2 := by
  have hw := waves S a d hg
  have hp (t : ℝ) : 0 < Mirror.read (Mirror.run (openSide S g a b) (phased S a d g) β) t := by
    rw [Mirror.read,← phase_Z S g a b hd he]
    exact trace_pos _ _ _ (S.physical_sym hd g) _ _ _ _
  obtain ⟨hu,hv⟩ := Mirror.smooth (openSide S g a b) hw β
  dsimp only
  rw [show twistZ (S.physical d g) a b g S.ξ S.ζ β =
    fun θ => (Mirror.run (openSide S g a b) (phased S a d g) β θ).trace from
      funext (phase_Z S g a b hd he β)]
  exact bend_floor (kernel_exp _ hw hb.le) hb hu hv hp hx

end Fold


end Dimer
end Mol
end Plaquette
