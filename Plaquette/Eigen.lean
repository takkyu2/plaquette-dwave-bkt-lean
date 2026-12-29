module

public import Plaquette.Kets
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact eigen-equations in the original Fock space. -/

@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Local
open Sparse

def tricol (v : Fin 3 → Rw) (a : Fin 3 → ℤ) : Rw :=
  lin (v 0) (a 0) ++ lin (v 1) (a 1) ++ lin (v 2) (a 2)

def acts (v : Fin 3 → Rw) (r : Rule) (M : ZForm 3) :=
  allFin fun i => check (subst (v i) r.row) (tricol v (M i))

def st : ZForm 3 := ![![0,-2,0],![-4,0,-4],![0,-2,0]]
def sd : ZForm 3 := ![![0,0,-2],![0,-2,0],![-2,0,0]]
def su : ZForm 3 := ![![1,0,0],![0,0,0],![0,0,0]]
def bt : ZForm 3 := ![![0,-3,0],![-4,0,-4],![0,-1,0]]
def bu : ZForm 3 := ![![0,0,0],![0,1,0],![0,0,2]]

theorem st_ok : acts sc unitEdges st = true := by decide +kernel
theorem sd_ok : acts sc diagEdges sd = true := by decide +kernel
theorem su_ok : acts sc doubles su = true := by decide +kernel
theorem bt_ok : acts bc unitEdges bt = true := by decide +kernel
theorem bd_ok : acts bc diagEdges 0 = true := by decide +kernel
theorem bu_ok : acts bc doubles bu = true := by decide +kernel

def atCharge (n : ℤ) : ZForm 3 := ![![n,0,0],![0,n,0],![0,0,n]]

theorem sn_ok : acts sc electrons (atCharge 2) = true := by decide +kernel
theorem bn_ok : acts bc electrons (atCharge 4) = true := by decide +kernel
theorem upS_ok : acts sc spinUp 0 = true := by decide +kernel
theorem upB_ok : acts bc spinUp 0 = true := by decide +kernel
theorem downS_ok : acts sc spinDown 0 = true := by decide +kernel
theorem downB_ok : acts bc spinDown 0 = true := by decide +kernel

theorem acts_eq {v : Fin 3 → Rw} {r : Rule} {M : ZForm 3} (h : acts v r M = true)
    (i : Fin 3) (x : Vec) :
    ket (v i) ⬝ᵥ (r.mat *ᵥ x) =
      (M i 0 : ℝ) * (ket (v 0) ⬝ᵥ x) + (M i 1 : ℝ) * (ket (v 1) ⬝ᵥ x)
      + (M i 2 : ℝ) * (ket (v 2) ⬝ᵥ x) := by
  rw [ket_step,ket_dot,run_check ((allFin_eq _).mp h i)]
  simp only [tricol,run_append,run_lin,ket_dot]

theorem atCharge_action {v : Fin 3 → Rw} {n : ℤ}
    (h : acts v electrons (atCharge n) = true) (a c : ℝ) :
    electrons.mat *ᵥ combine v a c = (n : ℝ) • combine v a c := by
  have hs : electrons.mat.IsSymm := by rw [electrons_eq]; simp [IsSymm,number,transpose_sum]
  apply ext_dot
  intro x
  rw [switch _ hs]
  simp [combine,add_dotProduct,smul_dotProduct,acts_eq h,atCharge]
  ring

theorem zero_action {v : Fin 3 → Rw} {r : Rule} (h : acts v r 0 = true) (a c : ℝ) :
    r.matᵀ *ᵥ combine v a c = 0 := by
  apply ext_dot
  intro x
  rw [mulVec_transpose,← dotProduct_mulVec]
  simp [combine,add_dotProduct,smul_dotProduct,acts_eq h]

theorem spin_adjoint : spinUp.matᵀ = spinDown.mat := by
  rw [spinUp,spinDown,Rule.sum_four,Rule.sum_four]
  simp only [Rule.mul,up,down,transpose_sum,transpose_mul,transpose_transpose]

def singletXY (x : Vec) := spinUp.mat *ᵥ x = 0 ∧ spinDown.mat *ᵥ x = 0

theorem spin_zero {v : Fin 3 → Rw} (u : acts v spinUp 0 = true)
    (w : acts v spinDown 0 = true) (a c k : ℝ) : singletXY (k • combine v a c) := by
  have hu := zero_action u a c
  have hw := zero_action w a c
  rw [spin_adjoint] at hu
  rw [← spin_adjoint,transpose_transpose] at hw
  simp [singletXY,mulVec_smul,hu,hw]

theorem s_singlet (l : Levels) : singletXY (sUnit l) := spin_zero upS_ok downS_ok _ _ _
theorem b_singlet (l : Levels) : singletXY (bUnit l) := spin_zero upB_ok downB_ok _ _ _

theorem s_charge (l : Levels) : electrons.mat *ᵥ sUnit l = (2:ℝ) • sUnit l := by
  simp only [sUnit,sVec,mulVec_smul,atCharge_action sn_ok,Int.cast_ofNat]
  exact smul_comm _ _ _

theorem b_charge (l : Levels) : electrons.mat *ᵥ bUnit l = (4:ℝ) • bUnit l := by
  simp only [bUnit,bVec,mulVec_smul,atCharge_action bn_ok,Int.cast_ofNat]
  exact smul_comm _ _ _

theorem bare_symm (U d : ℝ) : (bare U d).IsSymm := by
  simpa only [localH,zero_smul,sub_zero] using localH_symm U d 0

variable {l : Levels} {U d : ℝ}

theorem Matches.s_energy (h : Matches l U d) : bare U d *ᵥ sUnit l = (-l.X) • sUnit l := by
  suffices e : bare U d *ᵥ sVec l = (-l.X) • sVec l by
    rw [sUnit,mulVec_smul,e,smul_comm]
  apply ext_dot
  intro x
  rw [switch _ (bare_symm _ _)]
  simp only [bare,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,sVec,combine,
    add_dotProduct,smul_dotProduct,acts_eq st_ok,acts_eq sd_ok,acts_eq su_ok,smul_eq_mul]
  simp [st,sd,su]
  linear_combination (ket (sc 0) ⬝ᵥ x)*h.s0 + (ket (sc 1) ⬝ᵥ x)*h.s1
    + (ket (sc 2) ⬝ᵥ x)*h.s2

theorem Matches.b_energy (h : Matches l U d) : bare U d *ᵥ bUnit l = (-l.Y) • bUnit l := by
  suffices e : bare U d *ᵥ bVec l = (-l.Y) • bVec l by
    rw [bUnit,mulVec_smul,e,smul_comm]
  apply ext_dot
  intro x
  rw [switch _ (bare_symm _ _)]
  simp only [bare,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,bVec,combine,
    add_dotProduct,smul_dotProduct,acts_eq bt_ok,acts_eq bd_ok,acts_eq bu_ok,smul_eq_mul]
  simp [bt,bu]
  linear_combination (ket (bc 0) ⬝ᵥ x)*h.b0 + (ket (bc 1) ⬝ᵥ x)*h.b1
    + (ket (bc 2) ⬝ᵥ x)*h.b2

theorem Matches.s_zero (h : Matches l U d) :
    shifted U d l.X l.Y 0 *ᵥ sUnit l = 0 := by
  simp only [shifted,localH,sub_mulVec,smul_mulVec,one_mulVec,s_charge,h.s_energy,
    smul_smul,← sub_smul,mu,bottom]
  convert zero_smul ℝ (sUnit l) using 2
  ring

theorem Matches.b_zero (h : Matches l U d) :
    shifted U d l.X l.Y 0 *ᵥ bUnit l = 0 := by
  simp only [shifted,localH,sub_mulVec,smul_mulVec,one_mulVec,b_charge,h.b_energy,
    smul_smul,← sub_smul,mu,bottom]
  convert zero_smul ℝ (bUnit l) using 2
  ring

end Local
end Plaquette
