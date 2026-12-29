module

public import Plaquette.CutMixture
public import Plaquette.CutDivide
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-! Reflection on the two boundary banks, with the staggered sign fixed by L = 4m+2. -/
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

variable (S : Solid n) (g : ℝ)


theorem push_packages (e : ι ⊕ ι ≃ κ) (r : Signs ι) (v : Station ι) {y : ℝ}
    (hr : ∀ i j, r.val (v i j) = y) (ξ ζ : ℝ) :
    (Mirror.port e r).push (∑ k, ∑ s, (weight ξ k * fraction ζ s) • package v s k) =
      y • bus (docking e false v) (docking e true v) ξ ζ := by
  rw [summed,bus]
  simp only [conduit,map_sum,map_smul,Finset.smul_sum,docking]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [arch_push e r _ _ (hr j)]
  module

abbrev Face (a : Fin n) (d : ℕ) := Bool × Crystal.Slice a d
abbrev Gate (a : Fin n) (d : ℕ) := Face a d × Port × Bool × Bool

variable (a : Fin n) (b : Cycle d)

theorem bank_tint (he : Even d) (t : Face a d) :
    tint a (Surface.rim d t) = Crystal.s a t.2 := by
  rcases t with ⟨u,t⟩
  cases u <;> simp [tint,Surface.rim,bank,he.neg_one_pow]

def connection (v : Station ι) := ∑ k, ∑ s,
  (weight S.ξ k * fraction S.ζ s) • package v s k

theorem push_face (he : Even d) (t : Face a d) :
    (foldMap a b).push (g • connection S (desk a (Surface.rim d t))) = edge S g a b t := by
  rw [foldMap,connection,map_smul,push_packages _ _ _ (common a _),bank_tint a he,
    docking_desk,docking_desk,smul_smul,edge]

def panelLink (i : Gate a d) :=
  merge (desk a (Surface.rim d i.1)) i.2.2.1 i.2.1 i.2.2.2

def channelRate (k : Port) (u : Bool) := weight S.ξ k * fraction S.ζ u

theorem rate_nn (k : Port) (u : Bool) : 0 ≤ channelRate S k u := by
  apply mul_nonneg
  · cases k
    · exact div_nonneg (sub_nonneg.mpr S.xi_one) (by norm_num)
    exact S.complement.1.le
  cases u
  · exact div_nonneg (by linarith only [S.zeta_one]) (by norm_num)
  exact div_nonneg S.off.1.le (by norm_num)

def fence (a : Fin n) (d : ℕ) :=
  ∑ i : Gate a d, (g * channelRate S i.2.1 i.2.2.1) • (panelLink a i ⊗ₖ panelLink a i)

theorem push_fence (he : Even d) :
    (foldMap a b).push (fence S g a d) = ∑ t, edge S g a b t := by
  simp only [fence,Fintype.sum_prod_type,map_sum]
  refine sum_congr rfl fun u _ => sum_congr rfl fun t _ => ?_
  rw [← push_face S g a b he]
  simp only [connection,channelRate,package,panelLink,mul_smul,Finset.smul_sum,map_sum]

end Fold


end Dimer
end Mol
end Plaquette
