module

public import Plaquette.MolPlace
public import Plaquette.ChairFock
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Installation in any larger set of modes, carrying the orientation independently of the electron charge. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Tensor Matrix

open Plaquette.Cellar.Wire.Lift
open Plaquette.Lattice (modeOp anti_mode)
variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]

def sorting := Wedge.change (Equiv.refl Orb) Fin.val order
def install (e : Orb ↪ ι) (p : Bool) : Rep (Fock ι) where
  side := p
  atSite := (entry e).comp sorting.push
  tr := by intro A; simp only [AlgHom.comp_apply,Signed.push_transpose,entry_tr]

theorem installed (e : Orb ↪ ι) (p : Bool) (i : Orb) :
    (install e p).atSite (create Fin.val i) = create order (e i) := by
  have k : sorting.push (create Fin.val i) = create order i :=
    Wedge.up _ Fin.val_injective order_injective i
  rw [install,AlgHom.comp_apply,k,entry_up]

theorem install_act (e : Orb ↪ ι) (p t : Bool) (i : Orb) :
    (install e p).atSite (act1 t i) = modeOp t (e i) := by
  cases t <;> simp [act1,C,modeOp,Rep.tr,installed]

theorem install_apart {e f : Orb ↪ ι} (p q : Bool) (h : ∀ i j, e i ≠ f j) :
    Apart (install e p) (install f q) := by
  intro i j t u
  rw [install_act,install_act]
  exact anti_mode _ _ (h i j)

theorem installation (f : ι ↪ ρ) (e : Orb ↪ ι) (p : Bool) :
    (entry f).comp (install e p).atSite = (install (e.trans f) p).atSite := by
  have he (i t) : entry f ((install e p).atSite (act1 t i)) =
      (install (e.trans f) p).atSite (act1 t i) := by
    rw [install_act,install_act,entry_mode]; rfl
  exact fock_ext Fin.val (fun i => he i false) (fun i => he i true)

end Mol
end Plaquette
