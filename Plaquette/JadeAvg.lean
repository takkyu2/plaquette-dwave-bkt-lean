module

public import Plaquette.JadePhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Exact positive quadrature on any finite family of real characters, by iterated translations. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Angular
open Filter Topology Harmonic Polymer Seed.Coat Coarse.Choices Veil
open scoped Classical ComplexConjugate
variable {n N M : ℕ} {a t : ℝ} {F H : Errors n} {A B S : Part n} {x y z : Site n}
  {j k : Current n} {e : Bond n} {θ : Bond n → ℝ}

variable {X : Type} [AddCommGroup X] [Module ℝ X]

abbrev Mean (X : Type) := (X → ℂ) →ₗ[ℂ] ℂ
def Helps (L : Mean X) := ∀ f : X → ℂ, (∀ a, 0 ≤ (f a).re) → 0 ≤ (L f).re
def tone (d : X →ₗ[ℝ] ℝ) (x : X) := Complex.exp ((d x:ℂ) * Complex.I)

def shift (v : X) (L : Mean X) : Mean X where
  toFun f := (L f + L (fun x => f (x+v)))/2
  map_add' f g := by
    change (L (f+g) + L ((fun x => f (x+v))+(fun x => g (x+v))))/2 = _
    rw [map_add,map_add]
    ring
  map_smul' c f := by
    change (L (c • f) + L (c • (fun x => f (x+v))))/2 = _
    rw [map_smul,map_smul]
    simp only [RingHom.id_apply,smul_eq_mul]
    ring

omit [Module ℝ X] in
theorem Helps.shift {L : Mean X} (h : Helps L) (v : X) : Helps (shift v L) := by
  intro f hf
  have hh := add_nonneg (h f hf) (h (fun x => f (x+v)) (fun x => hf _))
  change 0 ≤ ((L f + L (fun x => f (x+v)))/2).re
  rw [Complex.div_ofNat_re,Complex.add_re]
  exact div_nonneg hh (by norm_num)

theorem stepped (v : X) (L : Mean X) (d : X →ₗ[ℝ] ℝ) :
    shift v L (tone d) = (1+tone d v)*L (tone d)/2 := by
  have he : (fun x => tone d (x+v)) = tone d v • tone d := by
    funext x
    simp [tone,add_mul,Complex.exp_add]
    exact mul_comm ..
  change (L (tone d) + L (fun x => tone d (x+v)))/2 = _
  rw [he,map_smul,smul_eq_mul]
  ring

end Angular
end Plaquette
