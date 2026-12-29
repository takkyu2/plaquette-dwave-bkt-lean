module

public import Plaquette.CanopyInvert
public import Plaquette.FaceRise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Financing a plane profile by real flow and transverse oscillation. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
open Surface Mirror Tensor
namespace Canopy
set_option synthInstance.maxSize 4096

variable {n d : ℕ} {B : Type} [Fintype B]


variable {u : Grid n d → ℝ} {h E : ℝ}

theorem fund (a : Fin n) (ha : ∀ x, u (step a x) = u x)
    (hm : ∑ x, (u x - h) = 0)
    (hf : Pay (fun x => u x - h) E)
    (he : ∑ x, u x ^ 2 ≤ 4 * E) : Funded u h E := by
  obtain ⟨f,hf',hb⟩ := invert (fun x => u x - h) hm hf
  obtain ⟨g,hg,hc⟩ := odd_source a (fun x => paint x * u x)
    (fun x => by rw [sym_tone,ha,neg_mul])
  have hp : (∑ x, (paint x * u x)^2) = ∑ x, u x^2 := by
    refine sum_congr rfl fun x _ => ?_
    rw [mul_pow,sq (paint x),show paint x * paint x = 1 from symbol_sq _ _,one_mul]
  rw [hp] at hc
  exact ⟨f,g,fun x => by rw [hf']; simp,congrFun hg,hb,by linarith only [hc,he]⟩

end Canopy
end Crystal
end Plaquette
