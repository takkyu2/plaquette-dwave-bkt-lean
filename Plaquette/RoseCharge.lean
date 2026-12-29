module

public import Plaquette.RoseSpin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! One unit of seam count on the near rim and zero on the opposite rim. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Tensor
namespace Rose
set_option synthInstance.maxSize 4096

open Crystal Canopy
variable {n d : ℕ} {T : Type} [DecidableEq T] [Fintype T] {r : T → T}
    {a : Fin n} {b : Cycle d} {A : Pair T}
variable {τ α : Type} [Fintype τ] [DecidableEq τ] [Nonempty τ]
    {H : α → Sq τ} {l : List α} {F : Grid n d × T → Duo τ α} {D Z : ℝ}
    {S : Type} [Fintype S] {U : S → Pair T}
open Mirror
open Flow (length length_pos)

variable {P Y B w : ℝ} {φ : Form (Grid n d × T)}
open Matrix Filter Topology
open Phase (sn cs size)
variable {V : Cut H l F r D a b}

abbrev Dial (V : Cut H l F r D a b) := (k : ℕ) → Paths V.C (subdivide k l) → ℝ

structure Charge (V : Cut H l F r D a b) (U : S → Pair T) (W : Dial V) (c : T → ℝ) : Prop where
  unit : ∀ t, c t ^ 2 = 1
  swap : ∀ s e t, U s (!e) t = c t * U s e t
  shift : ∀ k i, Shift (W k) (pairOp l k (V.G i)) (if i.1.1 then 0 else c i.2)

variable {c : T → ℝ} {W : Dial V} (h : Charge V U W c)
include h
omit [Nonempty τ] [Fintype S]

theorem Charge.front (s : S) (e : Bool) (k : ℕ) :
    Spin (W k) (press l V.G (pin a d (U s) false e) k)
      (press l V.G (pin a d (U s) false (!e)) k) := by
  apply Spin.sum
  rintro ⟨⟨m,x⟩,t⟩
  cases m
  · apply Spin.leaf (h.unit t) (h.shift k ((false,x),t))
    simp [pin,shoot,h.swap,mul_assoc]
  · simp [pin,Spin,step]

theorem Charge.back (s : S) (e : Bool) (k : ℕ) :
    Shift (W k) (press l V.G (pin a d (U s) true e) k)ᵀ 0 := by
  suffices hh : Shift (W k) (press l V.G (pin a d (U s) true e) k) 0 by
    simpa using hh.transpose
  apply Shift.sum
  rintro ⟨⟨m,x⟩,t⟩ _
  cases m
  · simp [pin,Shift]
  · exact (h.shift k ((true,x),t)).smul _

end Rose
end Surface
end Plaquette
