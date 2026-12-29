module

public import Plaquette.DimerBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! The extensive eigenvalue is witnessed by equal weights on the two molecular d-wave forms. -/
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


open Crystal.Light (vol vol_pos)
namespace Density

theorem dPlus_eq (x : Grid n d) (i : Bool) :
    dPlus x i = D order (fun j b => ((x,i),Seven.cornerSlot j b)) := by
  simp only [dPlus,raw,pairD,Seven.pairD,D,singlet,map_smul,map_sum,map_add,map_mul,installed]
  rfl

theorem wave_cell (x : Grid n d) (i : Bool) :
    ∑ r : Fin 4 × Bool, coeff (x,i,r) • createTwo (bondIndex (x,i,r)) =
      (1/2:ℝ) • dPlus x i := by
  rw [dPlus_eq,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,coeff,createTwo,bondIndex,headD,tailD,Bool.false_eq_true,ite_true,
    ite_false,D,singlet,Finset.smul_sum]
  exact sum_congr rfl fun _ _ => by module

theorem wave_apply (n d : ℕ) :
    combine createTwo (wave n d) = ∑ x : Grid n d, observable none x := by
  rw [wave,sparse_combine,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type,Fintype.sum_bool,wave_cell,wave_cell,observable,smul_add,add_comm]

theorem large {μ : Sq (Box n d) →ₗ[ℝ] ℝ} (h : Law μ)
    (hs : 0.000105 * vol n d ^ 2 ≤ μ
      ((∑ x, observable none x) * (∑ y, observable none y)ᵀ)) :
    ∃ (ev : ℝ) (v : Basis n d → ℝ), 0.00168 * vol n d ≤ ev ∧
      v ⬝ᵥ v = 1 ∧ pairDensity μ createTwo *ᵥ v = ev • v := by
  refine large_mode (density_sym h createTwo) (wave n d)
    (by rw [wave_sq]; exact div_pos (vol_pos _ _) (by norm_num)) ?_
  rw [combine_form,wave_apply,wave_sq]
  exact le_trans (by exact le_of_eq (by ring)) hs

end Density

end Dimer
end Mol
end Plaquette
