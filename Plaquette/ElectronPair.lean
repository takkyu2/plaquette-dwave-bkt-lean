module

public import Plaquette.PairDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

/-! Independent pairs of spin orbitals, with the up-spin block first. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Crystal
open Tensor Local Plaquette.Lattice Mirror
set_option synthInstance.maxSize 4096


variable {n d M : ℕ}


abbrev Electron (n d : ℕ) := Full n d 64

abbrev PairBasis (n d : ℕ) := {p : Electron n d × Electron n d //
  p.1.2.2 < p.2.2.2 ∨ (p.1.2.2 = p.2.2.2 ∧ order p.1 < order p.2)}

theorem basis_exact (u v : Electron n d) (h : u ≠ v) :
    (u.2.2 < v.2.2 ∨ (u.2.2 = v.2.2 ∧ order u < order v)) ↔
      ¬(v.2.2 < u.2.2 ∨ (v.2.2 = u.2.2 ∧ order v < order u)) := by
  have ht : order u ≠ order v := order_injective.ne h
  simp only [Fin.lt_def,Fin.ext_iff]
  omega

def makePair (p : PairBasis n d) := create order p.val.1 * create order p.val.2

def density (n d : ℕ) (g β : ℝ) :=
  pairDensity (distribution n d 64 g β) (makePair (n := n) (d := d))

abbrev BondLabel (n d : ℕ) := Grid n d × Fin 64 × Fin 4 × Bool

def headD (i : Fin 4) (b : Bool) := if b then i+1 else i
def tailD (i : Fin 4) (b : Bool) := if b then i else i+1

def pairIndex (r : BondLabel n d) : PairBasis n d :=
  ⟨((r.1,r.2.1,slot (headD r.2.2.1 r.2.2.2) false),
    (r.1,r.2.1,slot (tailD r.2.2.1 r.2.2.2) true)),Or.inl (by
      simp only [slot,Bool.false_eq_true,ite_false,ite_true,Fin.lt_def]; omega)⟩

theorem label_injective : Function.Injective (fun r : Fin 4 × Bool =>
    (slot (headD r.1 r.2) false,slot (tailD r.1 r.2) true)) := by
  intro ⟨i,b⟩ ⟨j,c⟩
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;> decide

theorem index_injective (n d : ℕ) : Function.Injective (pairIndex (n := n) (d := d)) := by
  rintro ⟨x,i,r⟩ ⟨y,j,s⟩ h
  have he := congrArg Subtype.val h
  simp only [pairIndex,Prod.mk.injEq] at he
  exact Prod.ext he.1.1 (Prod.ext he.1.2.1 (label_injective
    (Prod.ext he.1.2.2 he.2.2.2)))

def bondWeight (r : BondLabel n d) := ((-1:ℝ)^r.2.2.1.val)/512

def waveD (n d : ℕ) : PairBasis n d → ℝ := sparse pairIndex bondWeight

theorem wave_weight (n d : ℕ) : waveD n d ⬝ᵥ waveD n d = volume n d / 512 := by
  rw [waveD,sparse_weight _ (index_injective _ _)]
  have he (r : BondLabel n d) : bondWeight r ^ 2 = 1/512^2 := by
    rw [bondWeight,div_pow,pow_right_comm]
    norm_num
  simp only [he,sum_const,card_univ,nsmul_eq_mul,BondLabel,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool,volume]
  push_cast
  ring

theorem wave_apply (n d : ℕ) :
    combine makePair (waveD n d) = ∑ x : Grid n d, totalPair 64 x := by
  rw [waveD,sparse_combine,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,totalPair,pair,D,singlet,
    Finset.smul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [bondWeight,makePair,pairIndex,headD,tailD,Bool.false_eq_true,ite_true,
    ite_false,Nat.cast_ofNat]
  module

end Crystal
end Plaquette
