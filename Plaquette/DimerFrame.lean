module

public import Plaquette.DimerGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! The molecular array and all unperturbed amplitudes at fixed coordination. -/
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
set_option synthInstance.maxSize 4096
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n d : ℕ}

structure ArrayData (κ : Type) [Fintype κ] [DecidableEq κ] (n d : ℕ) where
  l : Levels
  M : Index n d → Rep κ
  split : Gem.Split M
  side : ∀ x a, (M (x,a)).side = xor (negative x) a
  r : ℝ
  ratio : ℝ
  ratio_range : 0.62 ≤ ratio ∧ ratio ≤ 0.625
  internal : r*r = (2*n:ℝ)*ratio
  lower : 2 ≤ n
  upper : n ≤ 3
  large : 0 < d

namespace ArrayData
variable (A : ArrayData κ n d)

theorem scale : |A.r| ≤ 2 := by
  have q : (n : ℝ) ≤ 3 := by exact_mod_cast A.upper
  rw [abs_le]
  have h := A.internal
  constructor <;> nlinarith [A.ratio_range.2,Nat.cast_nonneg (α:=ℝ) n]

theorem amplitude (e : Link n d) : |coefficient A.r e| ≤ 2 := by
  rcases e with x|⟨a,x,i,j⟩
  · rw [coefficient,abs_mul,← Real.sqrt_sq_eq_abs (paint x),sq,show paint x * paint x = 1 from symbol_sq _ _,Real.sqrt_one,mul_one]
    exact A.scale
  rw [coefficient,← Real.sqrt_sq_eq_abs,sq,show direction a x * direction a x = 1 from symbol_sq _ _,Real.sqrt_one];norm_num

def net : Fabric κ (Index n d) (Link n d) where
  lvl := A.l
  site := A.M
  outside := fun _ _ h => A.split h
  left := src
  right := dst
  sign := coefficient A.r
  amplitude := A.amplitude
  diff := distinct
  simple := fun _ _ h => simple A.large h
  degree := degree A.large A.upper

abbrev stars [NeZero n] := Stellar.compass A.lower A.large
abbrev pieces := Gem.pieces A.M A.l
abbrev q := rates A.l
abbrev price [NeZero n] := A.stars.readings A.pieces
def unit := 2*(n:ℝ) * A.q.J

theorem unit_range : 260 ≤ A.unit ∧ A.unit ≤ 420 := by
  have h : 2 ≤ (n:ℝ) := by exact_mod_cast A.lower
  have e : (n:ℝ) ≤ 3 := by exact_mod_cast A.upper
  have a := A.q.scale
  unfold unit
  constructor <;> nlinarith [a.1,a.2]

theorem same (x : Grid n d) : between (A.M (x,false)) (A.M (x,true)) = true := by
  rw [between,A.side,A.side,orient]
  cases negative x <;> rfl

theorem opposite (a : Fin n) (x : Grid n d) (i j : Bool) :
    between (A.M (x,i)) (A.M (Crystal.step a x,j)) = (!(xor i j)) := by
  have e := negative_step x a
  rw [between,A.side,A.side,orient]
  cases c : negative x <;> cases t : negative (Crystal.step a x) <;> cases i <;> cases j <;> simp_all

theorem coefficient_in (x : Grid n d) :
    A.net.sign (.inl x) * A.net.sign (.inl x) = 2*(n:ℝ)*A.ratio := by
  change (A.r * paint x)*(A.r * paint x) = _
  rw [mul_mul_mul_comm,show paint x * paint x = 1 from symbol_sq _ _,mul_one,A.internal]

theorem coefficient_out (a : Fin n) (x : Grid n d) (i j : Bool) :
    A.net.sign (.inr (a,x,i,j)) * A.net.sign (.inr (a,x,i,j)) = 1 :=
  symbol_sq _ _

end ArrayData

end Dimer
end Mol
end Plaquette
