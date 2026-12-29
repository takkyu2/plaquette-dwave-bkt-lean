module

public import Plaquette.FabricWard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! The diagonal and off-diagonal coefficients of the exchange cost in one arbitrary real field. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

namespace Fabric
variable {κ I E : Type} [Fintype κ] [DecidableEq κ] [DecidableEq I]
    [Fintype E] (G : Fabric κ I E)

variable [Fintype I] (p : I → ℝ)

theorem pole_action (i : I) (B : Sq Bool) :
    lie (G.pole p) ((G.face i).op B) = p i • (G.face i).op (lie Crown.flat B) := by
  rw [pole,patch,lie_one (f:=fun i => p i • G.east i) i ((G.face i).op B) (fun j hj =>
    (Duo.place_comm (G.outside hj) G.lvl Crown.flat B).smul_left _),lie_scale,east,lie,lie,
    map_sub,(G.face i).mul,(G.face i).mul]

theorem pole_east (i : I) : lie (G.pole p) (G.east i) = 0 := by
  rw [east,G.pole_action,lie,sub_self,map_zero,smul_zero]

theorem pole_north (i : I) : lie (G.pole p) (G.north i) = (-p i) • G.high i := by
  rw [north,G.pole_action,y_bracket,map_neg,smul_neg,neg_smul];rfl

theorem pole_high (i : I) : lie (G.pole p) (G.high i) = (-p i) • G.north i := by
  rw [high,G.pole_action,z_bracket,map_neg,smul_neg,neg_smul];rfl

omit [Fintype I] in
theorem weight_real (e : E) : G.W e =
    G.c e • G.P e +
    G.j e • (G.east (G.left e) * G.east (G.right e) - G.north (G.left e) * G.north (G.right e))
    - G.z e • (G.high (G.left e) * G.high (G.right e)) := by
  rw [G.weight_eq,G.link_xy,smul_smul,div_mul_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)]
  rfl

omit [Fintype I] [DecidableEq κ] in
theorem second_mul {A X Y Z U : Sq κ} {a b : ℝ}
    (h : lie A X = (-a) • Z) (k : lie A Y = (-b) • U)
    (r : lie A Z = (-a) • X) (s : lie A U = (-b) • Y) :
    lie A (lie A (X * Y)) = (a^2+b^2) • (X*Y) + (2*a*b) • (Z*U) := by
  simp only [lie_mul,h,k,r,s,lie_add,lie_smul,Matrix.smul_mul,Matrix.mul_smul]
  module

def diagonalBond (μ : Sq κ →ₗ[ℝ] ℝ) (e : E) :=
  G.j e * (Stellar.xy μ (G.face (G.left e)) (G.face (G.right e))/4) -
  G.z e * Stellar.zz μ (G.face (G.left e)) (G.face (G.right e))

def crossBond (μ : Sq κ →ₗ[ℝ] ℝ) (e : E) :=
  G.z e * (Stellar.xy μ (G.face (G.left e)) (G.face (G.right e))/4) -
  G.j e * Stellar.zz μ (G.face (G.left e)) (G.face (G.right e))

theorem exchange_cost {K : Sq κ} (h : Commute K G.tally) (e : E) :
    Gibbs.avg K (G.cost p e) =
      (p (G.left e)^2+p (G.right e)^2)*G.diagonalBond (Gibbs.avg K) e +
       2*p (G.left e)*p (G.right e)*G.crossBond (Gibbs.avg K) e := by
  have hc : lie (G.pole p) (G.P e) = 0 := lie_eq_zero
    (G.pair_patch _ _ _).symm
  have he : lie (G.pole p) (G.east (G.left e) * G.east (G.right e)) = 0 := by
    simp only [lie_mul,pole_east,zero_mul,mul_zero,add_zero]
  have hy := second_mul (G.pole_north p (G.left e)) (G.pole_north p (G.right e))
    (G.pole_high p (G.left e)) (G.pole_high p (G.right e))
  have hz := second_mul (G.pole_high p (G.left e)) (G.pole_high p (G.right e))
    (G.pole_north p (G.left e)) (G.pole_north p (G.right e))
  simp only [cost,G.weight_real e,lie_sub,lie_add,lie_smul,hc,he,lie_zero,hy,hz,
    map_sub,map_add,map_zero,map_smul,smul_eq_mul,G.north_product h]
  simp only [diagonalBond,crossBond,Stellar.zz,Stellar.long,high]
  ring


end Fabric
end Mol
end Plaquette
