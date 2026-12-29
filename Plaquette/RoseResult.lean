module

public import Plaquette.RosePositive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Stiffness from electronic reflection, time reversal and a spatial block mean. -/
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

theorem Brief.stiffness [Nonempty S] (h : Brief (obs H l F Z) a U r P D Y B w)
    (cuts : ∀ b, Cut H l F r D a b) (hz : 0 < Z)
    (ht : Positive (obs H l F Z) (planes a d U))
    {i : Cycle d} {V : Cut H l F r D a (i+1)} {W : Dial V} {c : T → ℝ}
    (hc : Charge V U W c) {β : ℝ} {z : ℝ → ℂ} (hr : ∀ t : ℝ, 0 < t →
      2 * ((z 0).re / (z 0).re - (z t).re / (z 0).re) ≤ β*Mirror.response β z*t^2)
    (hx : Twisted V W Z z) {p : ℝ} (hp : 0 ≤ p)
    (hm : ∀ s, p + 3*(B*w) ≤ signal (obs H l F Z) (U s)) :
    p^2 * Fintype.card S ≤ β * Mirror.response β z * ceilingRate Y B * (w*w) := by
  obtain ⟨c₀,h₀⟩ := h.cap hz V
  have hu := Rose.response hz hc.law (rotor_skew V U) hx hr
    (pressure_limit V U Z) (h.surface cuts hz ht i V) h₀
  have hl := h.pressure_lower hz V hm
  have he := (pow_le_pow_left₀ (by positivity) hl 2).trans hu
  apply le_of_mul_le_mul_right _ (show 0 < 4*(Fintype.card S:ℝ) by positivity)
  linarith only [he]

end Rose
end Surface
end Plaquette
