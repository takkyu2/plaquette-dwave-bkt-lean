module

public import Plaquette.CanopyMask
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The reflected coefficient on each half of the box. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
open Surface Mirror
namespace Canopy
set_option synthInstance.maxSize 4096

variable {n d : ℕ} {B : Type} [Fintype B]

variable {T : Type} [Fintype T] {r : T → T} {c : Bool → T → ℂ}
variable (a : Fin n) (b : Cycle d) (v : Part → ℝ) (f : Field Part n d)


def total (c : Bool → T → ℂ) (h : Part → Half a d → ℝ) (z : Half a d × T) :=
  ∑ i, mask c i (cells a b false z.1) z.2 * ((v i + h i z.1 : ℝ):ℂ)

def side (s : Bool) (i : Part) := lap (f i) ∘ cells a b s

omit [Fintype T] in
theorem Twin.matches (hc : Twin r c) :
    Grove.FitsAt (routed a b r) (value v f c) (total a b v c (side a b f false))
      (total a b v c (side a b f true)) := by
  refine ⟨fun _ => rfl, fun z => ?_⟩
  simp only [routed,ite_true,value,total,side,Function.comp_apply,hc.flip,star_sum,
    star_mul',Complex.star_def,Complex.conj_ofReal,neg_mul,Finset.sum_neg_distrib]

theorem same (s : Bool) :
    side a b (copy a b f s) false = side a b (copy a b f s) true := by
  funext i
  cases s
  · exact (lap_copies a b (f i)).sameL
  · exact (lap_copies a b (f i)).sameR.symm

omit [Fintype T] in
theorem Twin.copied (hc : Twin r c) (s : Bool) :
    Grove.FitsAt (routed a b r) (value v (copy a b f s) c)
      (total a b v c (side a b (copy a b f s) s))
      (total a b v c (side a b (copy a b f s) s)) := by
  have hp := hc.matches a b v (copy a b f s)
  cases s
  · rwa [← same] at hp
  · rwa [same] at hp

end Canopy
end Crystal
end Plaquette
