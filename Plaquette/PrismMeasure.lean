module

public import Plaquette.PrismReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! The integer totals are Euclidean bilinear forms of the computed columns.
Normalization by two accounts for the two components of each odd orbital. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seven
open Tensor Matrix
namespace Prism

variable (p : Packet) (m l : Mark)

theorem read_A (s : Word) :
    readV (remA p m) s = (exit1 p m s : ℝ)/10^20 := by
  change readV (source m) s - 0.0384 * readV (guess p m false) s = _
  rw [read_source,read_guess]
  simp only [exit1,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
  ring

theorem read_B (s : Word) :
    readV (remB p m) s = (exit2 p m s : ℝ)/10^20 := by
  change readV (remA p m) s - 1.62 * readV (guess p m true) s = _
  rw [read_A,read_guess]
  simp only [exit2,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
  ring

def LHS (i : Fin 5) : Vec :=
  if i = 0 then source m else if i = 1 ∨ i = 2 then remA p m else remB p m
def RHS (i : Fin 5) : Vec :=
  if i = 4 then remB p m else if i = 0 ∨ i = 1 then guess p m false else guess p m true

def denom (i : Fin 5) : ℝ := if i=4 then 10^40 else 10^36
def observation (i : Fin 5) := (LHS p m i ⬝ᵥ RHS p l i) / 2

theorem obs_eq (i : Fin 5) : observation p m l i =
    ((∑ s, product p m l i s : ℤ) : ℝ) / denom i / 2 := by
  rw [observation,← read_dot,dotProduct,Int.cast_sum]
  apply congrArg (fun z : ℝ => z/2)
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro s _
  by_cases e : active m s = true
  · fin_cases i <;> norm_num [LHS,RHS,denom,product,e,read_source,read_guess,read_A,read_B,
      exit1,exit2] <;> ring
  · have a : readV (source m) s = 0 := away_source m s e
    have b : readV (remA p m) s = 0 := by
      change readV (source m) s - 0.0384 * readV (guess p m false) s = 0
      rw [a,read_guess]
      simp [raw,e]
    have c : readV (remB p m) s = 0 := by
      change readV (remA p m) s - 1.62 * readV (guess p m true) s = 0
      rw [b,read_guess]
      simp [raw,e]
    have q : readV (LHS p m i) s = 0 := by unfold LHS; split_ifs <;> assumption
    rw [q]
    simp [product,e]

end Prism

end Seven
end Plaquette
