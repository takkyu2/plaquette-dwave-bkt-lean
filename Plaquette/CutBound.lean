module

public import Plaquette.CutEstimate
public import Plaquette.DimerTally
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! Spatial infrared domination for the molecular crystal, from reflection on both cuts. -/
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
open Crystal (step)
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Surface.Bins Mol.Optic Time
variable {N m : ℕ} {β δ g : ℝ} {I J : Type}


variable (S : Solid n) (hd : 0 < d) (he : Even d) (hg : 0 < g)
    (hm : Optic.Mesh m δ) (ht : 80*N ≤ β/Optic.unit m δ) (hN : 0 < N)
include he hg hm ht hN

theorem spatial : Dominated (Q S hd g β δ N m) (toll S.l m N δ S.ξ S.ζ g) := by
  let F (f : Grid n d → ℝ) :=
    Q S hd g β δ N m (lap f) - toll S.l m N δ S.ξ S.ζ g * dir f f
  have hc (v : ℝ) : F (fun _ => v) ≤ 0 := by
    have hz : lap (fun _ : Grid n d => v) = 0 := by funext x; simp [lap,dir,bondAt]
    simp [F,hz,Q,Time.formOf,dir,bondAt]
  have hf (f : Grid n d → ℝ) (a : Fin n) (b : Cycle d) :
      F f ≤ (F (duplicate a b f false) + F (duplicate a b f true))/2 := by
    have hh := cost S a b hd he hg hm ht hN (lap_copies a b f)
    unfold F
    rw [dir_average a b f]
    linarith only [hh]
  intro f
  exact sub_nonpos.mp (maximum_principle F hc hf f)

theorem spatial_rate (f : Grid n d → ℝ) :
    80*N*(Optic.unit m δ*(S.data hd).rate g)*Q S hd g β δ N m (lap f) ≤
      (1.001/4)*(2*n*dir f f) := by
  have hs := spatial S hd he hg hm ht hN f
  have hp := toll_price S.l hm hN hg S.complement S.off
  have hu := hm.upos
  have ha := (S.data hd).rate_pos hg
  refine (mul_le_mul_of_nonneg_left hs (by positivity :
    0 ≤ 80*N*(Optic.unit m δ*(S.data hd).rate g))).trans ?_
  have hh := mul_le_mul_of_nonneg_right hp (mul_nonneg (by positivity : (0:ℝ) ≤ 2*n)
    (dir_nonneg f))
  change 80*N*(Optic.unit m δ*((2*n*(rates S.l).J)*g^2)) *
    (toll S.l m N δ S.ξ S.ζ g * dir f f) ≤ _
  linarith only [hh]

end Fold


end Dimer
end Mol
end Plaquette
