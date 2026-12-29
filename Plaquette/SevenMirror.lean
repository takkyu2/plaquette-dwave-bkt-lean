module

public import Plaquette.SevenSigned
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! The symmetry of the full five-parameter Hamiltonian, before taking any spectral subspace. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seven
open Tensor Matrix

theorem symmetric_num (i : Fin 7) (b : Bool) :
    particleHole.push (number (slot i b)) = 1 - number (slot (exchange i) b) := by
  rw [particleHole,convert_num,orbital_slot]

theorem symmetric_site (i : Fin 7) :
    particleHole.push (nSite i).mat = (2:ℝ) • (1 : Op Orb) - (nSite (exchange i)).mat := by
  rw [nSite_eq,nSite_eq,map_add,symmetric_num,symmetric_num,two_smul]
  abel

theorem symmetric_U : particleHole.push repulsion.mat = repulsion.mat := by
  simp only [repulsion_eq,map_sum,map_sub,map_smul,map_mul,map_add,symmetric_num]
  conv_rhs => rw [← Equiv.sum_comp exchange]
  refine sum_congr rfl fun i _ => ?_
  rw [sub_mul,one_mul,mul_sub,mul_one]
  module

theorem symmetric_tr {i j : Fin 7} (e : i ≠ j) :
    particleHole.push (transfer2 i j).mat =
      (-(pole j * pole i)) • (transfer2 (exchange j) (exchange i)).mat := by
  rw [tr2_eq,tr2_eq,map_sum,Finset.smul_sum]
  refine sum_congr rfl fun b _ => ?_
  have ne : slot j b ≠ slot i b := fun h =>
    e (congrArg Prod.fst (show (i,b) = (j,b) from slot_injective h.symm))
  rw [particleHole,convert_hop signs _ ne,signs_eq,signs_eq,orbital_slot,orbital_slot]

theorem symmetric_link {i j : Fin 7} (e : i ≠ j) :
    particleHole.push (link i j).mat =
      (-(pole i * pole j)) • (link (exchange i) (exchange j)).mat := by
  rw [link,link,Rule.times_mat,Rule.times_mat]
  simp only [Rule.add,map_smul,map_add,symmetric_tr e,symmetric_tr e.symm,
    mul_comm (pole j) (pole i),← smul_add]
  rw [add_comm,smul_comm]

theorem point0 : exchange 0 = 2 := by decide
theorem point1 : exchange 1 = 3 := by decide
theorem point2 : exchange 2 = 0 := by decide
theorem point3 : exchange 3 = 1 := by decide
theorem point4 : exchange 4 = 5 := by decide
theorem point5 : exchange 5 = 4 := by decide
theorem point6 : exchange 6 = 6 := by decide

theorem tr_flip (i j : Fin 7) : (link i j).mat = (link j i).mat := by
  rw [link,link,Rule.times_mat,Rule.times_mat]
  simp only [Rule.add,add_comm]

theorem symmetric_arms : particleHole.push arms.mat = arms.mat := by
  simp only [arms,Rule.add,map_add,symmetric_link (show (0:Fin 7) ≠ 4 by decide),
    symmetric_link (show (1:Fin 7) ≠ 4 by decide),symmetric_link (show (2:Fin 7) ≠ 5 by decide),
    symmetric_link (show (3:Fin 7) ≠ 5 by decide),point0,point1,point2,point3,point4,point5]
  norm_num [pole,add_comm]

theorem symmetric_hub : particleHole.push hub.mat = hub.mat := by
  simp only [hub,Rule.add,map_add,symmetric_link (show (0:Fin 7) ≠ 6 by decide),
    symmetric_link (show (1:Fin 7) ≠ 6 by decide),symmetric_link (show (2:Fin 7) ≠ 6 by decide),
    symmetric_link (show (3:Fin 7) ≠ 6 by decide),point0,point1,point2,point3,point6]
  norm_num [pole,add_comm]

theorem symmetric_diag : particleHole.push diagonals.mat = diagonals.mat := by
  simp only [diagonals,Rule.add,Rule.times,map_add,map_smul,
    symmetric_link (show (0:Fin 7) ≠ 1 by decide),symmetric_link (show (2:Fin 7) ≠ 3 by decide),
    point0,point1,point2,point3]
  norm_num [pole,add_comm]

theorem symmetric_contrast : particleHole.push corners.mat = corners.mat ∧
    particleHole.push auxiliary.mat = auxiliary.mat := by
  simp only [corners,auxiliary,Rule.add,Rule.times,map_add,map_neg,symmetric_site,
    point0,point1,point2,point3,point4,point5,Int.cast_neg,Int.cast_one,neg_one_smul,two_smul]
  constructor <;> abel

theorem ph (U d μ t α : ℝ) : particleHole.push (h U d μ t α) = h U d μ t α := by
  simp only [h,map_add,map_smul,symmetric_U,symmetric_hub,symmetric_arms,symmetric_diag,
    symmetric_contrast.1,symmetric_contrast.2]

end Seven
end Plaquette
