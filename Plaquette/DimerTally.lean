module

public import Plaquette.DimerTransfer
public import Plaquette.DimerHarvest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Physical electron count is conserved by the entire Hamiltonian, site and molecular hoppings included. -/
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


theorem dimension (n d : ℕ) :
    (Fintype.card (Box n d):ℝ) ≤ Real.exp (14*Fintype.card (Index n d)) := by
  have e : (14:ℝ)*Fintype.card (Index n d) = (Fintype.card (Sites n d):ℝ)*1 := by
    simp only [Sites,Fintype.card_prod,Seven.card_orb,Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [e,Real.exp_nat_mul,Fintype.card_finset,Nat.cast_pow,Nat.cast_ofNat]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _

def numberAll (n d : ℕ) := ∑ i : Index n d, (raw i).atSite numberOp

theorem count_one (i : Index n d) (X : Op Orb) :
    lie (numberAll n d) ((raw i).atSite X) = (raw i).atSite (lie numberOp X) := by
  rw [numberAll,lie_one i _ (fun j hj => (apart_raw hj).left num_even X)]
  exact Wire.lie_map _ _ _

theorem count_port (i : Index n d) (k : Port) (t : Bool) :
    lie (numberAll n d) (port i k t) = Mol.polarity t • port i k t := by
  rw [port,count_one]
  cases k <;> simp only [source,arm_eq,lie_sub,count_act,map_smul,map_sub,smul_sub]

theorem count_crossing (i j : Index n d) (k : Port) :
    lie (numberAll n d) (crossing i j k) = 0 := by
  simp only [crossing,lie_sub,lie_mul,count_port,Mol.polarity,ite_true,Bool.false_eq_true,ite_false,
    Matrix.smul_mul,Matrix.mul_smul]
  module

theorem count_hop (r ξ ζ : ℝ) (e : Link n d) : lie (numberAll n d) (hop r ξ ζ e) = 0 := by
  simp only [hop,tunnel,lie_smul,lie_last,count_crossing,smul_zero,sum_const_zero]

namespace Solid
variable (S : Solid n) (hd : 0 < d)

theorem tally : (S.data hd).net.tally = numberAll n d := by
  change (∑ i : Index n d, (seat i).atSite numberOp) = _
  simp only [numberAll,seat_number]

theorem initial_charge : lie (S.data hd).net.tally (S.data hd).net.initial = 0 := by
  have he : lie numberOp (base S.l S.l.U S.l.d) = 0 := by
    rw [lie,bracket (base_shift S.l S.l.U S.l.d),zero_smul,add_zero,sub_self]
  rw [Fabric.initial,lie_last]
  refine sum_eq_zero fun i _ => ?_
  rw [Fabric.localH,Duo.oneH,Fabric.tally_one,
    show (S.data hd).net.lvl = S.l from rfl,he,map_zero]

theorem conserved (g : ℝ) : Commute ((S.transfer hd).total g) (S.data hd).net.tally := by
  apply Commute.symm
  apply sub_eq_zero.mp
  change lie _ _ = 0
  rw [Fabric.Transfer.total,lie_add,S.initial_charge,zero_add,lie_smul,lie_last,S.tally]
  change g • (∑ e : Link n d, lie (numberAll n d) (hop S.r S.ξ S.ζ e)) = 0
  simp only [count_hop,sum_const_zero,smul_zero]

end Solid

end Dimer
end Mol
end Plaquette
