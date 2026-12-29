module

public import Plaquette.Bundle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! Upper bound on the squared transverse spin in the presence of high plaquette levels. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ] [DecidableEq κ]

def singlet (L R : Rep κ) :=
  axes L R (false,false) (true,false) - axes L R (false,false) (false,true)

theorem casimir_identity {L R : Rep κ} (h : Apart L R) (p : Bool) :
    L.x p * R.x p - L.y * R.y + L.z * R.z =
      (1/4:ℝ) • bed L R - (1/2:ℝ) • ((singlet L R)ᵀ * singlet L R) := by
  rw [Rep.x,Rep.x,Matrix.smul_mul,Matrix.mul_smul,smul_smul,force,one_smul]
  simp only [singlet,transpose_sub,axes_tr h,sub_mul,mul_sub,axes_mul h]
  simp only [axes,Rep.y,Rep.z,bed,both_atoms,rx,ry,rz,map_smul,map_add,map_sub,
    Matrix.smul_mul,Matrix.mul_smul,mul_sub,sub_mul,mul_add,add_mul]
  module

theorem casimir_pair {L R : Rep κ} (h : Apart L R) (p : Bool) {μ : Sq κ →ₗ[ℝ] ℝ} (hh : Law μ) :
    μ (L.x p * R.x p) - μ (L.y * R.y) + μ (L.z * R.z) ≤ 1/4 := by
  rw [← map_sub,← map_add,casimir_identity h p,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  linarith only [(hh.proj_le (bed_proj h)).1,hh.square (singlet L R)]

namespace Net
variable {I E : Type} [DecidableEq I]
    [Fintype E] (G : Net κ I E)


variable [Fintype I] [Nonempty κ] (g β : ℝ)

theorem casimir_term (i j : I) (hp : G.odd i = G.odd j) :
    2*G.avg g β (G.east i * G.east j) + G.avg g β (G.up i * G.up j) ≤
      1/4 + if i = j then 1/2 else 0 := by
  by_cases e : i = j
  · subst j
    simp only [east,up,Rep.x_x,Rep.z_z,map_smul,smul_eq_mul,ite_true]
    linarith only [((G.law g β).proj_le (G.site i).P_proj).1]
  rw [ite_eq_right e,add_zero]
  have he := G.equal_east g β i j
  have hs := casimir_pair (G.outside e) (G.odd j) (G.law g β)
  simp only [east,north,up,hp] at he ⊢
  linarith only [he,hs]

theorem casimir_mean (b : Fin 64 → I) (hb : Function.Injective b)
    (hp : ∀ i j, G.odd (b i) = G.odd (b j)) :
    G.avg g β (G.spinMean b * G.spinMean b) ≤ 0.129 := by
  have hh := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ =>
    G.casimir_term g β (b i) (b j) (hp i j)
  simp only [hb.eq_iff,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,← Finset.mul_sum] at hh
  have hs := (G.law g β).square (∑ i, G.up (b i))
  rw [transpose_sum] at hs
  simp only [up,Rep.z_tr,Finset.sum_mul,Finset.mul_sum,map_sum] at hs
  rw [spinMean,Matrix.smul_mul,Matrix.mul_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  simp only [Finset.sum_mul,Finset.mul_sum,map_sum]
  rw [sum_comm] at hs
  rw [sum_comm]
  simp only [← Finset.mul_sum]
  unfold up at hh
  linarith only [hh,hs]

end Net
end Lattice
end Plaquette
