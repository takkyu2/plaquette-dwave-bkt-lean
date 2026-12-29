module

public import Plaquette.WillowCharge
public import Plaquette.TwigGround
public import Plaquette.SailTrace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The two dimer boundary banks and the scalar shift of the open slab. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar
namespace Dimer
open Crystal Mirror
set_option synthInstance.maxSize 4096

namespace Fold
open Surface Surface.Phase
variable {n d : ℕ} {g : ℝ} (S : Solid n) (a : Fin n) (b : Cycle d)

def flipGate (a : Fin n) (d : ℕ) : Gate a d ≃ Gate a d where
  toFun i := (i.1,i.2.1,i.2.2.1,!i.2.2.2)
  invFun i := (i.1,i.2.1,i.2.2.1,!i.2.2.2)
  left_inv i := by simp
  right_inv i := by simp

def rates (g : ℝ) (i : Gate a d) := g * channelRate S i.2.1 i.2.2.1

theorem gate_paired (d : ℕ) (g : ℝ) :
    Willow.Paired (panelLink (d:=d) a) (rates S a g) selected := by
  refine ⟨flipGate a d,?_,fun _ => rfl,?_⟩
  · rintro ⟨t,k,s,q⟩
    cases q <;> simp [flipGate,turn_link]
  rintro ⟨⟨c,t⟩,k,s,q⟩
  cases c <;> cases q <;> simp [flipGate,selected,carried,electron]

theorem open_slab {R : Subalgebra ℝ (Op (Strip a d))} (h : openSide S g a b ∈ R) :
    Fold.slab S g a b ∈ R := by
  have hh := R.add_mem h (R.smul_mem R.one_mem (S.baseline d/2))
  rwa [openSide,sub_add_cancel] at hh

theorem open_sym (g : ℝ) : (openSide S g a b).IsSymm := by
  rw [IsSymm,openSide,transpose_sub,(sym_strip S g a b).eq,transpose_smul,transpose_one]

theorem open_full (hg : 0 < g) : Cedar.Generates (openSide S g a b) (panelLink a) :=
  fun _ ha => generates S hg a b _ (open_slab S a b ha)

end Fold
end Dimer
end Mol
end Plaquette
