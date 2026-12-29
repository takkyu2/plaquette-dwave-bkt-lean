module

public import Plaquette.CanopyCopy
public import Plaquette.GroveAcross
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Odd checkerboard signs convert reversal of complex weights into ordinary copying. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
open Surface Mirror
namespace Canopy
set_option synthInstance.maxSize 4096

variable {n d : ℕ} {B : Type} [Fintype B]

variable {T : Type} [Fintype T]
abbrev Part := Bool × Bool


def mask (c : Bool → T → ℂ) (i : Part) (x : Grid n d) (t : T) : ℂ :=
  c i.1 t * if i.2 then (paint x : ℂ) * Complex.I else 1

def value (v : Part → ℝ) (f : Field Part n d) (c : Bool → T → ℂ)
    (z : Grid n d × T) : ℂ :=
  ∑ i, mask c i z.1 z.2 * ((v i + lap (f i) z.1 : ℝ):ℂ)

def routed (a : Fin n) (b : Cycle d) (r : T → T) (s : Bool) (z : Half a d × T) :=
  (cells a b s z.1,if s then r z.2 else z.2)

structure Twin (r : T → T) (c : Bool → T → ℂ) : Prop where
  paired : ∀ j t, c j (r t) = -star (c j t)

omit [Fintype T] in
theorem Twin.flip {r : T → T} {c : Bool → T → ℂ} (hc : Twin r c)
    (i : Part) (a : Fin n) (b : Cycle d) (x : Half a d) (t : T) :
    mask c i (cells a b true x) (r t) = -star (mask c i (cells a b false x) t) := by
  simp only [mask,cells,ite_true,Bool.false_eq_true,ite_false,hc.paired,color_flip,
    Complex.star_def,map_mul]
  split <;> simp

omit [Fintype T] in
theorem mask_norm (c : Bool → T → ℂ) (i : Part) (x : Grid n d) (t : T) :
    ‖mask c i x t‖ = ‖c i.1 t‖ := by
  have hp : |paint x| = 1 := by
    have hh : paint x * paint x = 1 := symbol_sq n x
    have he := congrArg abs hh
    rw [abs_mul,abs_one] at he
    nlinarith [abs_nonneg (paint x)]
  simp [mask,apply_ite norm,hp]

end Canopy
end Crystal
end Plaquette
