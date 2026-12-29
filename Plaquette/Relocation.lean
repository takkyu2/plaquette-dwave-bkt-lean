module

public import Plaquette.TwoHalves
public import Plaquette.SignedAngle
public import Plaquette.Thermo
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Signed particle-hole transformation with arbitrary mode relocation. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
namespace Plaquette
namespace Mirror
open Tensor

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (r : Signs ι) (e : ι ≃ κ)

def holes : Signed (Fock ι) (Fock ι) := ⟨swapHoles _,shell r,shell_sq r⟩

theorem holes_down (i : ι) : (holes r).push (create order i)ᵀ = r.val i • create order i := by
  have hh : (holes r).push (r.val i • (create order i)ᵀ) = create order i := by
    apply (holes r).ext
    intro s t
    change (holes r).conjugate _ _ _ = _
    rw [Signed.entry]
    exact hole_entry r i s t
  rw [map_smul] at hh
  conv_rhs => rw [← hh,smul_smul,r.sq,one_smul]

def relocate : Op ι →ₐ[ℝ] Op κ :=
  (Wedge.change e order order).push.comp (holes r).push

theorem relocate_tr (A : Op ι) : relocate r e Aᵀ = (relocate r e A)ᵀ := by
  simp only [relocate,AlgHom.comp_apply,Signed.push_transpose]

theorem relocate_avg (A K : Op ι) : Gibbs.avg (relocate r e K) (relocate r e A) = Gibbs.avg K A := by
  change (exp (relocate r e K) * relocate r e A).trace / (exp (relocate r e K)).trace = (exp K * A).trace / (exp K).trace
  simp only [relocate,AlgHom.comp_apply,← Signed.push_exp,← map_mul,Signed.traceR]

theorem relocate_down (i : ι) :
    relocate r e (create order i)ᵀ = r.val i • create order (e i) := by
  rw [relocate,AlgHom.comp_apply,holes_down,map_smul,Wedge.up e order_injective order_injective]

theorem relocate_up (i : ι) :
    relocate r e (create order i) = r.val i • (create order (e i))ᵀ := by
  rw [← transpose_transpose (create order i),relocate_tr,relocate_down,transpose_smul]

theorem relocate_occ (i : ι) : relocate r e (number i) = 1 - number (e i) := by
  rw [← occupancy order,map_mul,relocate_up,relocate_down,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,r.sq,one_smul,vacancy]

theorem relocate_link {i j : ι} (hne : i ≠ j) :
    relocate r e (hop order i j) = (-(r.val i * r.val j)) • hop order (e j) (e i) := by
  have h := car_mp order order_injective (e i) (e j)
  rw [ite_eq_right (e.injective.ne hne),add_eq_zero_iff_eq_neg] at h
  rw [hop,hop,map_mul,relocate_up,relocate_down,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,h,smul_neg,neg_smul]

theorem relocate_corr {i j : ι} (h : i ≠ j) :
    relocate r e (corrHop i j) = (-(r.val i * r.val j)) • corrHop (e i) (e j) := by
  rw [corrHop,corrHop,map_add,relocate_link r e h,relocate_link r e h.symm,mul_comm (r.val j),
    smul_add,add_comm]

theorem relocate_hub (i j : ι) :
    relocate r e (hub i j) = hub (e i) (e j) := by
  simp only [hub,map_add,map_sub,map_smul,map_mul,relocate_occ,mul_sub,sub_mul,one_mul,mul_one]
  module

end Mirror
end Plaquette
