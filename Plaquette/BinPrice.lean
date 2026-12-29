module

public import Plaquette.BinReading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-! Same-block estimate for the full four-label readout. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Matrix Tensor Mirror
open scoped Matrix.Norms.L2Operator
open Plaquette.Lattice Plaquette.Lattice.Time Mol.Optic
open NormedSpace Filter Topology
set_option synthInstance.maxSize 4096
variable {κ : Type} [Fintype κ] [DecidableEq κ]

namespace Bins
variable {N m : ℕ} {β δ : ℝ}

variable [Nonempty κ] {H : Sq κ}

theorem reading_contact (l : Mol.Levels) (hh : H.IsSymm) (hm : Mol.Optic.Mesh m δ)
    (ht : 80*N ≤ β/Mol.Optic.unit m δ) (u : Fin N) (A B : Field κ)
    (ha : ∀ q k b, ‖A q k b‖ ≤ 4) (hb : ∀ q k b, ‖B q k b‖ ≤ 4) :
    |reading l H β δ m u u A B| ≤ (4*(m:ℝ))^6 := by
  rw [reading]
  simp only [sum_div,mul_div_assoc]
  have hs (p q : Profile m) :=
    contact H hh hm ht u (vec l δ p.2.2) (vec l δ q.2.2) _ _
      (vec_small l _ _ _) (vec_small l _ _ _) (ha p.1 p.2.1) (hb q.1 q.2.1)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun p _ => (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (g:=fun q : Profile m => |slope l δ p*slope l δ q| *((m:ℝ)*4)^4) fun q _ => ?_)).trans ?_
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hs p q) (abs_nonneg _)
  simp only [abs_mul,← Finset.sum_mul,← Finset.mul_sum]
  have he := slope_l1 l hm
  have hp := sum_nonneg (s:=univ) (fun p _ => abs_nonneg (slope l (m:=m) δ p))
  exact (mul_le_mul_of_nonneg_right (mul_self_le_mul_self hp he) (by positivity : 0 ≤ ((m:ℝ)*4)^4)).trans
    (by exact le_of_eq (by ring))

end Bins
end Surface
end Plaquette
