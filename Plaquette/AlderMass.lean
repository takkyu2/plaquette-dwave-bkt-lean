module

public import Plaquette.AlderRepeat
public import Plaquette.GrowWhole
public import Plaquette.GrowSeal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! A single relative amplitude works uniformly over all contributing harmonics. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Alder
open scoped Classical
open Harmonic Coarse Coarse.Background Seed.Coat Seed.Circuit Filter Topology Seed.Reed
open Height hiding flat

variable {n j k l d r L N m : ℕ} {o x y : Site n} {s a t z ε δ E : ℝ}
    {u v : Winding} {F H : Errors n} {U : Bool → Bool → Errors n}
    {X₀ Y₀ : Bool → Site n} {w : Bool → Bool → Winding}


open Horizon

variable (g : Valid a E t z k N l F) (h : Fair a x y F H)
    (hd : Firth.floor N l < R (x-y))

include g h hd

theorem gap (hv : Horizon.near n (twice v)) :
    Gap ((exactSum a H x y v / amp a z F H x y:ℝ):ℂ)
      (pay a z x y v * (exactSum a F 0 0 0:ℂ)) (2*t) := by
  have hp := mul_ne_zero (pay_ne a z x y v) (Complex.ofReal_ne_zero.mpr g.present)
  rw [Gap.divide hp,Complex.ofReal_div,div_right_comm,← div_div,← cast_relative,
    ← Complex.ofReal_div,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  exact uniform g h hd hv

variable {f : Winding → ℝ} {p M α B : ℝ}

theorem mass (ha : 0 ≤ α) (ht : 0 ≤ t) (hc : |1-B*exactSum a F 0 0 0| ≤ leak p n)
    (hm : ∀ w, |f (twice w) - α*(B*exactSum a H x y w)| ≤ leak p n)
    (hK : 1344000 ≤ Theta.root a z ^ 2) (hM : Theta.root a z ^ 2 ≤ M)
    (hf : ∀ w, |f w| ≤ Harmonic.scalePrice p * Real.exp (-2*size w))
    (ho : ∀ w ∉ Set.range twice, |f w| ≤ leak p n) :
    Close p M (α*amp a z F H x y) (2*t) (Theta.root a z ^ 2) x y f := by
  have hp : 0 < amp a z F H x y := lt_of_lt_of_le (by norm_num) (base g h hd).1
  have he := mul_nonneg ha hp.le
  refine close_all hK hM he (by positivity) hf ho ?_
  intro w hw
  refine physical he (by positivity) (gap g h hd hw) hc ?_
  have eq : α*amp a z F H x y*(B*(exactSum a H x y w / amp a z F H x y)) =
      α*(B*exactSum a H x y w) := by field_simp
  rw [eq]
  exact hm w

end Alder
end Plaquette
