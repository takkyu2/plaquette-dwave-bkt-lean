module

public import Plaquette.CellUnits
public import Plaquette.CellJoin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Multiplication and transpose of tensor products of commuting corners. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {J : Type} [Fintype J] [DecidableEq J]
open scoped Kronecker

def bit (x : Deck J) (i : Tag J) := if i.1 then x.2 i.2 else x.1 i.2

omit [Fintype J] [DecidableEq J] in
theorem eq_bits {x y : Deck J} (h : ∀ i, bit x i = bit y i) : x=y :=
  Prod.ext (funext fun i => h (false,i)) (funext fun i => h (true,i))

structure Panel (J κ : Type) [Fintype κ] [DecidableEq κ] where
  cell : Tag J → Corner Bool κ
  apart : ∀ ⦃i j⦄, i ≠ j → ∀ A B, Commute ((cell i).op A) ((cell j).op B)

namespace Panel
variable (P : Panel J κ)

def array (f : Tag J → Sq Bool) := pack univ fun i => (P.cell i).op (f i)

omit [Fintype J] [DecidableEq J] in
theorem split (f : Tag J → Sq Bool) (D : Finset (Tag J)) :
    Separate D (fun i => (P.cell i).op (f i)) :=
  fun _ _ _ _ h => P.apart h _ _

omit [DecidableEq J] in
theorem mult (f g : Tag J → Sq Bool) :
    P.array f * P.array g = P.array (fun i => f i * g i) := by
  rw [array,array,(P.split f _).mul (P.split g _) (fun i _ j _ h => P.apart h _ _),array]
  exact pack_congr fun i _ => ((P.cell i).mul ..).symm

omit [DecidableEq J] in
theorem trans (f : Tag J → Sq Bool) :
    (P.array f)ᵀ = P.array (fun i => (f i)ᵀ) := by
  rw [array,pack_reverse (P.split ..),array]
  exact pack_congr fun i _ => ((P.cell i).tr _).symm

omit [DecidableEq J] in
theorem scale (f : Tag J → Sq Bool) (c : Tag J → ℝ) :
    P.array (fun i => c i • f i) = (∏ i, c i) • P.array f := by
  simp only [array,map_smul]
  exact pack_scale _ (P.split ..)

theorem vanish (f : Tag J → Sq Bool) {i : Tag J} (hi : f i = 0) : P.array f = 0 := by
  rw [array,(P.split f univ).left (mem_univ i),hi,map_zero,zero_mul]

def token (x y : Deck J) (i : Tag J) : Sq Bool :=
  single (bit x i) (bit y i) 1

def table : Units (Deck J) κ where
  e x y := P.array (token x y)
  mul x y z w := by
    rw [P.mult]
    by_cases h : y=z
    · subst z
      simp only [ite_true,token,single_mul_single_same,one_mul]
      rfl
    rw [ite_eq_right h]
    obtain ⟨i,hi⟩ := not_forall.mp (mt eq_bits h)
    exact P.vanish _ (i:=i) (single_mul_single_of_ne _ _ _ _ hi _)
  tr x y := by simp only [P.trans,token,transpose_single];rfl

end Panel

end Cellar
end Plaquette
