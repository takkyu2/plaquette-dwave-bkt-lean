module

public import Plaquette.WatchFramed
public import Plaquette.WatchLabel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! Eight individual electron tags give a fixed bound on the squared two-pair amplitude. -/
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

open Octet
variable (S : Solid n) (a : Fin n) (b : Cycle d)

variable (h : Band n d g β) (w : Window N m δ β)
include h w

theorem octet_price (i k : Label (Half a d) N m) :
    |(jets (panel S a b g β δ N m).rate Octet.rank
      (doubled (Mirror.parity (Strip a d)) (four (ink S.l δ (desk a) i) (ink S.l δ (desk a) k)))
        (circle N m) univ).trace| ≤ (4*(m:ℝ))^8 * Z S h.hd g β := by
  let H := (S.transfer h.hd).total g
  let F := doubled (Mirror.parity (Strip a d)) (four (ink S.l δ (desk a) i) (ink S.l δ (desk a) k))
  let G := fun r z => (foldMap a b).push (F r z)
  have hf (r : Octet.Eight) : TagBound H (G r) := by
    obtain ⟨s,r⟩ := r
    dsimp only [G,F]
    rw [Octet.labels]
    fin_cases r
    · exact side_tag S a b h.hd H s i false
    · exact side_tag S a b h.hd H s i true
    · exact side_tag S a b h.hd H s k false
    · exact side_tag S a b h.hd H s k true
  have he := route_jets (foldMap a b).push (fun _ => 1) (F := F) (G := G) Octet.rank
    (generator S a b h.hd h.even h.pos w.mesh w.le)
    (fun _ _ => (one_smul _ _).symm) (circle N m)
  have ht := tags_trace H w ((S.transfer h.hd).total_sym g) Octet.rank hf
  unfold H at ht
  rw [← he,route_eq,prod_const_one,one_smul,(foldMap a b).traceR] at ht
  norm_num [Eight] at ht
  exact ht

theorem two_rays :
    ∀ᶠ j in atTop, ∀ i k, size (twice S a b g β δ N m j i k) ≤
      (2*(4*(m:ℝ))^8) * Z S h.hd g β := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro k
  have hu := (le_abs_self _).trans (octet_price S a b h w i k)
  have hl := Octet.limit (a:=panel S a b g β δ N m) (board_grade ..)
    (ink_odd S.l δ (desk a) i) (ink_odd S.l δ (desk a) k) (circle N m)
  have hm := w.mesh.mpos
  have hz := Z_pos S h.hd g β
  exact (hl.eventually (gt_mem_nhds (hu.trans_lt
    (mul_lt_mul_of_pos_right (show (4*(m:ℝ))^8 < 2*(4*(m:ℝ))^8 by
      linarith only [show 0 < (4*(m:ℝ))^8 by positivity]) hz)))).mono
    fun _ ht => le_of_lt ht

end Fold


end Dimer
end Mol
end Plaquette
