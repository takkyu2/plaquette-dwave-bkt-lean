module

public import Plaquette.FrameGeom
public import Plaquette.FrameStock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A single action on finite sums covering field reversal, conjugation and changes of lattice frame. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d : ℕ} {X Y : Label n} {o x y : Site n} {P Q : Packet n}
    {F : Batch n} {i l : Bool} {t : ℝ}


structure Picture (n : ℕ) extends Frame n where
  flip : Bool
  mark : Bool
  value : ℂ →+* ℂ
  real : ∀ x : ℝ, value x = x
  expo : ∀ x : ℂ, value (Complex.exp x) = Complex.exp (value x)

namespace Picture

variable (e : Picture n)

def frequency (z : Test.Z n) : Test.Z n := fun x => signed e.flip (e.value (z (e.site.symm x)))

def stamp : Tagged n →+ Tagged n where
  toFun z := (signed e.mark z.1,e.frequency z.2)
  map_zero' := by
    ext <;> simp [frequency,signed]
  map_add' u v := by
    ext <;> simp [frequency,signed,ite_add_ite,add_comm]

def send : Packet n →+* Packet n :=
  (AddMonoidAlgebra.mapDomainRingHom ℂ e.stamp).comp
    (AddMonoidAlgebra.mapRingHom (Tagged n) e.value)

theorem send_atom (z : Tagged n) : e.send (mon z) = mon (e.stamp z) := by
  simp [send,mon]

theorem send_smul (c : ℂ) (P : Packet n) : e.send (c • P) = e.value c • e.send P := by
  have hh : e.send (algebraMap ℂ (Packet n) c) = algebraMap ℂ (Packet n) (e.value c) := by
    change e.send (AddMonoidAlgebra.single 0 c) = AddMonoidAlgebra.single 0 _
    simp [send]
  rw [Algebra.smul_def,map_mul,hh,Algebra.smul_def]

theorem test (P : Packet n) (T U : Tagged n → ℂ)
    (h : ∀ z, T (e.stamp z) = e.value (U z)) :
    act (e.send P) T = e.value (act P U) := by
  induction P using packet_induction with
  | atom z => rw [send_atom,act_mon,act_mon,h]
  | add P Q hp hq => rw [map_add,act_add,hp,hq,act_add,map_add]
  | scale c P hp => rw [send_smul,act_smul,hp,act_smul,map_mul]

theorem clear_value (P : Packet n) : fixed (e.send P) = e.value (fixed P) := by
  apply e.test
  intro z
  cases h : e.mark <;> simp [clear,stamp,signed,h,apply_ite e.value]

end Picture

end Coarse
end Plaquette
