module

public import Plaquette.JadeFilter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The Fourier support that survives a point-dependent U(1) rotation. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Angular
open Filter Topology Harmonic Polymer Seed.Coat Coarse.Choices Veil
open scoped Classical ComplexConjugate
variable {n N M : ℕ} {a t : ℝ} {F H : Errors n} {A B S : Part n} {x y z : Site n}
  {j k : Current n} {e : Bond n} {θ : Bond n → ℝ}

abbrev Field (n : ℕ) := Site n → ℝ

def discrepancy (x y : Site n) (j : Current n) : Field n →ₗ[ℝ] ℝ where
  toFun f := outflow j f - 2*(f x - f y)
  map_add' f g := by
    simp only [outflow,Pi.add_apply,add_sub_add_comm,add_mul,sum_add_distrib]
    ring
  map_smul' c f := by
    simp only [outflow,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,← mul_sub,mul_assoc,
      ← mul_sum]
    ring

theorem discrepancy_zero (x y : Site n) (j : Current n) :
    discrepancy x y j = 0 ↔ openPair x y j := by
  constructor
  · intro h f
    exact sub_eq_zero.mp (congrArg (fun d : Field n →ₗ[ℝ] ℝ => d f) h)
  intro h
  exact LinearMap.ext fun f => sub_eq_zero.mpr (h f)

def amplitude (x y : Site n) (f : Field n) :=
  Complex.exp ((↑(2*(f y-f x)):ℂ) * Complex.I)
def color (f : Field n) (e : Bond n) := f e.1 - f (tip e)

theorem painted (x y : Site n) (j : Current n) (f : Field n) :
    tone (discrepancy x y j) f = amplitude x y f * modulation (color f) j := by
  have hu : modulation (color f) j = Complex.exp ((outflow j f:ℂ)*Complex.I) := by
    simp only [modulation,ray,outflow,Complex.ofReal_sum,sum_mul,Complex.exp_sum]
    exact prod_congr rfl fun e _ => by rw [mul_comm (j e:ℝ)];rfl
  rw [tone,hu,amplitude,← Complex.exp_add]
  change Complex.exp ((↑(outflow j f - 2*(f x - f y)):ℂ)*Complex.I) = _
  push_cast
  congr 1
  ring

end Angular
end Plaquette
