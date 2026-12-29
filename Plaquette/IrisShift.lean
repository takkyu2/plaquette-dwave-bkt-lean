module

public import Plaquette.IrisTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Uniform changes of index and group in the four-site arrays. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Iris
open Matrix NormedSpace Filter Topology
set_option synthInstance.maxSize 4096
variable {n r m q : ℕ} {β : ℝ}

def flipIf (b : Bool) : Bool ≃ Bool :=
  if b then Equiv.mk Bool.not Bool.not Bool.not_not Bool.not_not else Equiv.refl _

def relabel (b : Bool) (d : ZMod (m+1)) : Copy m ≃ Copy m :=
  (flipIf b).prodCongr (Equiv.addLeft d)

def extend (r : ℕ) (A : Type) (u : Copy m ≃ Copy m) :
    (Bead r × Copy m × A) ≃ (Bead r × Copy m × A) :=
  (Equiv.refl _).prodCongr (u.prodCongr (Equiv.refl _))

theorem hit (i j : Copy m) :
    ∃ (b : Bool) (d : ZMod (m+1)), relabel b d i = j := by
  obtain ⟨s,i⟩ := i
  obtain ⟨t,j⟩ := j
  refine ⟨xor s t,j-i,Prod.ext ?_ (show j-i+i = j from sub_add_cancel ..)⟩
  cases s <;> cases t <;> rfl

namespace Four
open Square
variable (b : Bool) (w : ZMod (m+1))

def perm (r : ℕ) : Orb r m ≃ Orb r m := extend r (Fin 4) (relabel b w)

def shiftWire (q : ℕ) : Channel m q ≃ Channel m q :=
  (relabel b w).prodCongr (Equiv.refl _)

theorem mates (u : Copy m) (s : Bool) (i : Fin q) :
    relabel b w (mate u s i) = mate (relabel b w u) s i := by
  refine Prod.ext ?_ (add_assoc w u.2 (offset m s i)).symm
  cases b <;> rfl

theorem shifted (v : ℝ) (x y : Bead r) (e : Channel m q) :
    act (perm b w r) (wire v x y e) = wire v x y (shiftWire b w q e) := by
  rcases e with ⟨a,s,i,j⟩
  change ((x,relabel b w a,j), (y,relabel b w (mate a s i),j),v) =
    ((x,relabel b w a,j), (y,mate (relabel b w a) s i,j),v)
  rw [mates]

def shiftPair :
    (ZMod (m+1) × ZMod (m+1) × Fin 4) ≃ (ZMod (m+1) × ZMod (m+1) × Fin 4) :=
  let h := Equiv.prodAssoc (ZMod (m+1)) (ZMod (m+1)) (Fin 4)
  let t := (if b then Equiv.prodComm _ _ else Equiv.refl _ :
    ZMod (m+1) × ZMod (m+1) ≃ ZMod (m+1) × ZMod (m+1))
  let a := Equiv.addLeft w
  h.symm.trans (((t.trans (a.prodCongr a)).prodCongr (Equiv.refl _)).trans h)

def shiftIn (r q : ℕ) : Inside r m q ≃ Inside r m q :=
  (extend r (Fin 4 ⊕ Fin 2) (relabel b w)).sumCongr
    (((Equiv.refl _).prodCongr (shiftPair b w)).sumCongr
      ((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr (shiftWire b w q))))

end Four

end Iris
end Plaquette
