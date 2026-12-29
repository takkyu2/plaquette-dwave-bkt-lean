module

public import Plaquette.WillowGate
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Recover an elementary creation operator on the back face of the dimer crystal. -/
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

theorem gate_frozen (hg : 0 < g) :
    Willow.Obstruction (openSide S g a b) (panelLink a) selected := by
  let N := diagonal (numberHalf (Strip a d))
  have hn : Shift (numberHalf (Strip a d)) (openSide S g a b) 0 :=
    quiet_sub (quiet_slab S g a b) ((shift_id _).smul _)
  apply Willow.two_faces N (Willow.quiet_eq hn)
  · intro R ha ht
    refine strip_full S hg (open_slab S a b ha) ?_
    intro t k s q
    exact ht ((false,t),k,s,q) (Willow.charge_eq
      ((quiet_signal _ _ _).add ((quiet_signal _ _ _).smul _)))
  obtain ⟨t⟩ := (inferInstance : Nonempty (Crystal.Slice a d))
  let v := desk a (Surface.rim d (true,t))
  by_contra! hh
  have hc : ∀ s k q, merge v s k q ∈ Cedar.commutant N :=
    fun s k q => Willow.clear N (hh ((true,t),k,s,q))
  exact Willow.active (v false 0) (source_modes v hc false 0).1

end Fold
end Dimer
end Mol
end Plaquette
