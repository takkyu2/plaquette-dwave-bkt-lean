module

public import Plaquette.OpticCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Exponential suppression of the high-sector heat in the full trace via 16384 reset maps. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open Matrix Tensor Plaquette.Lattice
open scoped Plaquette.Seven Matrix.Norms.L2Operator
namespace Optic
open Real
set_option synthInstance.maxSize 4096

open Time
open Mol.Cellar
variable {κ I E : Type} [Fintype κ] [DecidableEq κ] [DecidableEq I] [Fintype E]
variable {G : Fabric κ I E} (F : G.Transfer)

theorem exc_eq (G : Fabric κ I E) (i : I) :
    (G.site i).atSite (Mol.high G.lvl) = G.exc i := by
  rw [Mol.high,map_sub,map_one];rfl

theorem exc_mul (G : Fabric κ I E) (i : I) :
    G.exc i * G.localH i = G.localH i := by
  rw [← exc_eq,Fabric.localH,Duo.oneH,← map_mul,(self_match _).high_base]

theorem high_heat [Nonempty κ] (G : Fabric κ I E) (i : I) {t : ℝ} (ht : 0 ≤ t) :
    ‖G.exc i * heat (G.localH i) t‖ ≤ Real.exp (-t*Mol.gap) := by
  have hl (x : κ → ℝ) : Mol.gap * (x ⬝ᵥ x) ≤
      x ⬝ᵥ ((G.localH i + Mol.gap • G.gate i) *ᵥ x) := by
    have hh := representation_gap (self_match G.lvl) (G.site i) x
    rw [exc_eq G,Fabric.exc,sub_mulVec,one_mulVec,dotProduct_sub] at hh
    change _ ≤ x ⬝ᵥ (G.localH i *ᵥ x) at hh
    rw [add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul]
    linarith only [hh]
  have hw : SemiconjBy (G.exc i) (G.localH i) (G.localH i + Mol.gap • G.gate i) := by
    rw [SemiconjBy,exc_mul,add_mul,Matrix.smul_mul,Fabric.exc,mul_sub,mul_sub,
      mul_one,mul_one,gate_kill,(G.gate_proj i).idem,sub_zero,sub_self,smul_zero,add_zero]
  rw [heat_through hw]
  have hs : (G.localH i).IsSymm := (G.site i).sym (Mol.sym ..)
  exact (product_le (semigroup_decay (hs.add ((G.gate_proj i).symm.smul _)) hl ht)
    (short (G.exc_proj i))).trans_eq (mul_one _)

variable [Fintype I] [DecidableEq E]

def reset (G : Fabric κ I E) (i : I) (j : Fock Orb) := (G.site i).atSite (Mol.drop G.lvl j)

theorem reset_sum (g : ℝ) (i : I) (t : ℝ) :
    heat (rest F g i) t * G.exc i =
      ∑ j, (reset G i j)ᵀ * heat (cut F g i) t * reset G i j := by
  have he (j : Fock Orb) :
      (reset G i j)ᵀ * heat (cut F g i) t * reset G i j =
      heat (rest F g i) t * ((reset G i j)ᵀ * reset G i j) := by
    have hh : G.localH i * reset G i j = 0 := by
      rw [Fabric.localH,Duo.oneH,reset,← map_mul,(self_match _).drop_zero,map_zero]
    have hc : Commute (heat (rest F g i) t) (reset G i j)ᵀ := by
      rw [reset,← (G.site i).tr]
      exact rest_comm ..
    rw [split_heat,Matrix.mul_assoc,Matrix.mul_assoc,heat_kills hh,← Matrix.mul_assoc,← hc.eq,
      Matrix.mul_assoc]
  simp only [he,← Finset.mul_sum]
  simp only [reset,← (G.site i).tr,← map_mul,← map_sum,drop_all,exc_eq G]

variable [Nonempty κ]
theorem reset_cost {g t a : ℝ} {i : I}
    (h : Estimate (F.total g) t a (heat (cut F g i) t)) :
    Estimate (F.total g) t (16384*a) (heat (rest F g i) t * G.exc i) := by
  have he (j : Fock Orb) :
      Estimate (F.total g) t a ((reset G i j)ᵀ * heat (cut F g i) t * reset G i j) := by
    have hu : ‖reset G i j‖ ≤ 1 := drop_short ..
    have hl := Estimate.insert (F.total g) ((norm_tr _).le.trans hu)
    have hh := Estimate.insert (F.total g) hu
    simpa only [zero_add,add_zero,one_mul,mul_one] using (hl.times h).times hh
  rw [reset_sum]
  have ht := Estimate.many (d := univ) (fun j _ => he j)
  simpa only [sum_const,nsmul_eq_mul,card_univ,show (Fintype.card (Fock Orb):ℝ)=16384 by
    norm_num [Fock,Orb]] using ht

end Optic
end Mol
end Plaquette
