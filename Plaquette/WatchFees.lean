module

public import Plaquette.WatchBeam
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! Commutator and absolute coefficient bounds for the two plane operators. -/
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


open Surface.Phase Filter Topology

open Crystal.Layer (flatWeight weight_total weight_pos weight_square)
variable (S : Solid n) (a : Fin n) (w : Window N m δ β)
include w
theorem vector_abs (d : ℕ) (c : Bool) :
    (∑ i, |vector S a d δ N m c i|) ≤ 4*(m:ℝ) := by
  have he : ∑ i, |seamWeight c (flatWeight a d) i| = 1 := by
    cases c <;> simp [Fintype.sum_prod_type,seamWeight,abs_of_nonneg (weight_pos _ _),weight_total]
  have hn := w.npos
  simp only [vector,Fintype.sum_prod_type (α₁:=Face a d),pencil,abs_mul,← Finset.mul_sum,
    ← Finset.sum_mul,he,one_mul]
  rw [Fintype.sum_prod_type]
  simp only [abs_div,abs_of_pos hn,← Finset.sum_div,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  rw [mul_div_cancel_left₀ _ hn.ne']
  exact slope_l1 S.l w.mesh

variable (h : Band n d g β)
include h
theorem vector_cost (c : Bool) :
    ∑ i, vector S a d δ N m c i ^ 2 * Optic.metric δ S.ξ S.ζ g ^ 2 ≤
      0.000011*(0.001*angle n d (β*g^2))^2 := by
  rw [vector,pencil_cost S.l w.many,Phase.seam_mass,weight_square,← div_eq_mul_inv,
    width_step S.lower]
  have hl : 1 ≤ Flow.length d := by unfold Flow.length;linarith only [Nat.cast_nonneg (α:=ℝ) d]
  have he : width n d ≤ width n d*Flow.length d := le_mul_of_one_le_right (width_pos n d).le hl
  refine (div_le_div_of_nonneg_right (toll_small S h w) ((width_pos n d).le.trans he)).trans
    ((div_le_div_of_nonneg_left h.sides (width_pos n d) he).trans ?_)
  rw [mul_pow,h.turn_sq]
  change spreadCost n d (β*g^2) ≤ _
  linarith only [h.posCost]

theorem fees {j : ℕ} (hj : 0 < j) :
    Charges (beam S a d g δ N m j false) (beam S a d g δ N m j true)
      (0.001*angle n d (β*g^2)) := by
  refine charges (feed_metric S a h.pos w.mesh.fine N m d) hj ?_
    (vector_cost S a w h false) (vector_cost S a w h true)
  intro i
  cases he : i.1.1 <;> simp [vector,pencil,seamWeight,he]

end Fold


end Dimer
end Mol
end Plaquette
