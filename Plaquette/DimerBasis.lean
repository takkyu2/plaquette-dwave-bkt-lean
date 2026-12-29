module

public import Plaquette.DimerSpecies
public import Plaquette.GroundYang
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! A nonredundant electron-pair basis with a sparse B1 coefficient vector. -/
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


open Seven (cornerSlot)
open Crystal.Light (vol vol_pos)
namespace Density

abbrev Basis (n d : ℕ) := {p : Sites n d × Sites n d //
  p.1.2 < p.2.2 ∨ (p.1.2 = p.2.2 ∧ order p.1 < order p.2)}

theorem exact_basis (u v : Sites n d) (h : u ≠ v) :
    (u.2 < v.2 ∨ (u.2 = v.2 ∧ order u < order v)) ↔
      ¬(v.2 < u.2 ∨ (v.2 = u.2 ∧ order v < order u)) := by
  have ht : order u ≠ order v := order_injective.ne h
  simp only [Fin.lt_def,Fin.ext_iff]
  omega

def createTwo (p : Basis n d) := create order p.val.1 * create order p.val.2
abbrev Bond (n d : ℕ) := Grid n d × Bool × Fin 4 × Bool

theorem spin_lt : ∀ i j, cornerSlot i false < cornerSlot j true := by decide

def bondIndex (r : Bond n d) : Basis n d :=
  ⟨(((r.1,r.2.1),cornerSlot (headD r.2.2.1 r.2.2.2) false),
    ((r.1,r.2.1),cornerSlot (tailD r.2.2.1 r.2.2.2) true)),Or.inl (spin_lt _ _)⟩

theorem local_inj : Function.Injective (fun r : Fin 4 × Bool =>
    (cornerSlot (headD r.1 r.2) false,cornerSlot (tailD r.1 r.2) true)) := by
  intro ⟨i,b⟩ ⟨j,c⟩
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;> decide

theorem bond_inj (n d : ℕ) : Function.Injective (bondIndex (n:=n) (d:=d)) := by
  rintro ⟨x,i,r⟩ ⟨y,j,s⟩ h
  have he := congrArg Subtype.val h
  simp only [bondIndex,Prod.mk.injEq] at he
  exact Prod.ext he.1.1.1 (Prod.ext he.1.1.2 (local_inj (Prod.ext he.1.2 he.2.2)))

def coeff (r : Bond n d) := ((-1:ℝ)^r.2.2.1.val)/16
def wave (n d : ℕ) : Basis n d → ℝ := sparse bondIndex coeff

theorem wave_sq (n d : ℕ) : wave n d ⬝ᵥ wave n d = vol n d / 16 := by
  rw [wave,sparse_weight _ (bond_inj _ _)]
  have hh (r : Bond n d) : coeff r ^ 2 = 1/16^2 := by
    rw [coeff,div_pow,pow_right_comm]
    norm_num
  simp only [hh,sum_const,card_univ,nsmul_eq_mul,Bond,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool,vol]
  push_cast
  ring

end Density

end Dimer
end Mol
end Plaquette
