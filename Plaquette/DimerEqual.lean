module

public import Plaquette.LightMass
public import Plaquette.DimerBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Identify the lazy-walk average of the bare transverse poles including the out-of-doublet correction. -/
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

namespace ArrayData
variable (A : ArrayData κ n d)


def east (x : Grid n d) :=
  (1/2:ℝ) • (A.net.east (x,false) + A.net.east (x,true))

theorem east_sym (x : Grid n d) : (A.east x)ᵀ = A.east x := by
  simp only [east,transpose_smul,transpose_add,A.net.east_tr]

theorem east_norm (x : Grid n d) : ‖A.east x‖ ≤ 1/2 := by
  rw [east,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  linarith only [norm_add_le (A.net.east (x,false)) (A.net.east (x,true)),
    A.net.east_norm (x,false),A.net.east_norm (x,true)]

def bare (μ : Sq κ →ₗ[ℝ] ℝ) (x y : Grid n d) := μ (A.east x * A.east y)

variable {K : Sq κ} (s : Commute K A.net.tally)

theorem bare_sym {μ : Sq κ →ₗ[ℝ] ℝ} (h : Law μ) (x y : Grid n d) :
    A.bare μ x y = A.bare μ y x := by
  simpa only [east_sym,bare] using h.swap (A.east x) (A.east y)

include s
theorem bare_b (x y : Grid n d) :
    A.bare (Gibbs.avg K) x y =
      Stellar.bVal (Gibbs.avg K) (A.pieces x) (A.pieces y) false := by
  simp only [bare,east,Matrix.smul_mul,Matrix.mul_smul,map_smul,smul_eq_mul,add_mul,mul_add,
    map_add,A.net.east_product s,Stellar.bVal,Stellar.joint,Bool.false_eq_true,ite_false]
  simp only [net,Fabric.face,pieces,Gem.pieces]
  ring

theorem bare_a (h : Law (Gibbs.avg K)) (x : Grid n d) :
    A.bare (Gibbs.avg K) x x =
      Stellar.aVal (Gibbs.avg K) (A.pieces x) -
        (Gibbs.avg K (A.net.exc (x,false)) + Gibbs.avg K (A.net.exc (x,true)))/16 := by
  have hs := h.swap (A.net.east (x,true)) (A.net.east (x,false))
  rw [A.net.east_tr,A.net.east_tr] at hs
  simp only [bare,east,Matrix.smul_mul,Matrix.mul_smul,add_mul,mul_add,map_add,
    A.net.east_sq,map_smul,smul_eq_mul,hs,A.net.east_product s,Stellar.aVal,Stellar.inside,
    Fabric.exc,map_sub,h.one]
  simp only [net,Fabric.face,pieces,Gem.pieces]
  ring

variable [NeZero n]
theorem bare_window (h : Law (Gibbs.avg K)) {u : ℝ} (hu : A.net.Cold (Gibbs.avg K) u) :
    ((A.price (Gibbs.avg K)).a + (A.price (Gibbs.avg K)).b)/2 -
      (u^2/16)*Light.vol n d ≤ Light.mass Light.window (Light.spectral (A.bare (Gibbs.avg K))) := by
  rw [Light.window_formula (A.bare_sym h)]
  have he (x : Grid n d) : Stellar.aVal (Gibbs.avg K) (A.pieces x) - u^2/8 ≤
      A.bare (Gibbs.avg K) x x := by
    rw [A.bare_a s h]
    linarith only [hu (x,false),hu (x,true)]
  have hh := sum_le_sum (s:=univ) fun x _ => he x
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ] at hh
  have ht (a : Fin n) (x : Grid n d) := A.bare_b s x (Crystal.step a x)
  simp only [price,Stellar.Compass.readings,Stellar.Compass.nearby,A.step_eq,
    Fintype.card_fin,ht,Light.vol]
  linarith only [hh]

end ArrayData

end Dimer
end Mol
end Plaquette
