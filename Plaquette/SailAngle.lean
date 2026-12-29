module

public import Plaquette.SailWord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-! Physical seam twist. A positive pair angle contributes half that angle to an electron crossing into layer b. -/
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


open NormedSpace
def forward (a : Fin n) (x : Grid n d) (g ξ ζ : ℝ) :=
  (g*direction a x) • ∑ i, ∑ j, (if i = j then 1 else 1-ζ) • ∑ k,
    weight ξ k • (Dimer.port (Crystal.step a x,i) k false * Dimer.port (x,j) k true)

def arrival (a : Fin n) (b : Cycle d) (g ξ ζ : ℝ) :=
  ∑ x : Grid n d, if x a+1 = b then forward a x g ξ ζ else 0

def insertion {κ : Type} (A : Sq κ) (θ : ℝ) : CM κ :=
  (Mirror.phase (1/2) θ-1) • liftR A + (Mirror.phase (-(1/2)) θ-1) • liftR Aᵀ

def twisted (H : Op (Sites n d)) (a : Fin n) (b : Cycle d) (g ξ ζ θ : ℝ) :=
  liftR H - insertion (arrival a b g ξ ζ) θ

def twistZ (H : Op (Sites n d)) (a : Fin n) (b : Cycle d) (g ξ ζ β θ : ℝ) :=
  (exp ((-β) • twisted H a b g ξ ζ θ)).trace

theorem forward_hop (a : Fin n) (x : Grid n d) (g ξ ζ r : ℝ) :
    g • (∑ i, ∑ j, hop r ξ ζ (.inr (a,x,i,j))) =
      -(forward a x g ξ ζ + (forward a x g ξ ζ)ᵀ) := by
  rw [sum_comm]
  simp only [forward,transpose_smul,transpose_sum,transpose_mul,port_tr,Bool.not_true,Bool.not_false,
    ← smul_add,← sum_add_distrib,hop,attenuation,coefficient,src,dst,tunnel,Dimer.crossing,Finset.smul_sum,
    smul_smul,← sum_neg_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  have he : (x,j) ≠ (Crystal.step a x,i) := fun h => step_ne a x (congrArg Prod.fst h.symm)
  rw [port_swap he k k true,show (if j=i then 1 else 1-ζ) = (if i=j then 1 else 1-ζ) by cases i <;> cases j <;> rfl]
  module

theorem arrival_eq (a : Fin n) (b : Cycle d) (g ξ ζ : ℝ) :
    arrival a b g ξ ζ = ∑ t, forward a (cell a (Crystal.back b 0) t) g ξ ζ := by
  rw [arrival,← Equiv.sum_comp (flat a d).symm,Fintype.sum_prod_type]
  have he (z : Cycle d) : z+1=b ↔ z=Crystal.back b 0 :=
    ⟨fun h => add_right_cancel (h.trans (behind b).symm),fun h => h.symm ▸ behind b⟩
  change (∑ z, ∑ t, if cell a z t a+1=b then forward a (cell a z t) g ξ ζ else 0) = _
  simp only [cell_ax,he]
  rw [sum_comm]
  simp

theorem twist_zero (H : Op (Sites n d)) (a : Fin n) (b : Cycle d) (g ξ ζ : ℝ) :
    twisted H a b g ξ ζ 0 = liftR H := by simp [twisted,insertion,phase_at_zero]

theorem twist_sym {H : Op (Sites n d)} (hH : H.IsSymm) (a : Fin n) (b : Cycle d) (g ξ ζ θ : ℝ) :
    (twisted H a b g ξ ζ θ)ᴴ = twisted H a b g ξ ζ θ := by
  simp only [twisted,conjTranspose_sub,liftR_star,hH.eq,insertion,conjTranspose_add,conjTranspose_smul,
    star_sub,star_one,phase_star,neg_neg,transpose_transpose,add_comm]


end Dimer
end Mol
end Plaquette
