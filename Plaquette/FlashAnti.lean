module

public import Plaquette.FlashStem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! Anticommuting fields at distinct cells, including linear combinations across both molecules. -/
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


namespace Fold
open Surface
open Crystal (step)
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Surface.Bins Mol.Optic Time
variable {N m : ℕ} {β δ g : ℝ} {I J : Type}


namespace Flash
open Optic.Blink
variable (S : Solid n) (σ : Option Bool)

theorem arm_swap (j k b c q : Bool) :
    arm j b q * arm k c q = -(arm k c q * arm j b q) := by
  cases q
  · exact Seven.Prism.swap_F ..
  have he := congrArg Matrix.transpose (Seven.Prism.swap_F k j c b)
  rw [transpose_mul,transpose_neg,transpose_mul] at he
  exact he

theorem pulse_swap {x y : Grid n d} {m l : Mark} (h : x ≠ y ∨ m.1 = l.1)
    (i j b c : Bool) :
    pulse x i m b * pulse y j l c = -(pulse y j l c * pulse x i m b) := by
  by_cases hh : (x,i) = (y,j)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
    have e := h.resolve_left (not_not.mpr rfl)
    simp only [pulse,port,source,e,← map_mul,arm_swap (duet m.2.1 b).1 (duet l.2.1 c).1,map_neg]
  exact port_swap hh _ _ _ _

theorem tone_swap {x y : Grid n d} {m l : Mark} (h : x ≠ y ∨ m.1 = l.1) (b c : Bool) :
    tone S σ (stage x) m b * tone S σ (stage y) l c =
      -(tone S σ (stage y) l c * tone S σ (stage x) m b) := by
  simp only [on_grid,Finset.mul_sum,Finset.sum_mul,← Finset.sum_neg_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,pulse_swap h,
    smul_neg,smul_neg,smul_comm]

omit [DecidableEq κ] in
theorem four_skew (X Y : Bool → Sq κ)
    (hx : ∀ b c, X b * X c = -(X c * X b)) (hy : ∀ b c, Y b * Y c = -(Y c * Y b))
    (hxy : ∀ b c, X b * Y c = -(Y c * X b)) : Skew (fields X Y) := by
  have hyx (b c : Bool) : Y b * X c = -(X c * Y b) := by rw [hxy,neg_neg]
  intro i j _
  fin_cases i <;> fin_cases j <;> first | exact hx _ _ | exact hy _ _ | exact hxy _ _ | exact hyx _ _

theorem skew {x y : Grid n d} (hne : x ≠ y) (m l : Mark) :
    Skew (fields (tone S σ (stage x) m) (tone S σ (stage y) l)) :=
  four_skew _ _ (tone_swap S σ (.inr rfl)) (tone_swap S σ (.inr rfl)) (tone_swap S σ (.inl hne))

end Flash
end Fold


end Dimer
end Mol
end Plaquette
