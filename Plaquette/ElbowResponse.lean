module

public import Plaquette.ElbowSector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Linear response to the shifted marks in every sector. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Elbow
open Filter Topology Harmonic Seed.Coat Coarse.Choices Polymer Veil Arbor
open scoped Classical
variable {n d D i : ℕ} {a b r t : ℝ} {x y : Site n} {e f : Bond n}
  {A B S T : Part n} {u v j : Current n}
variable {p q : Mark n} {P Q : Group n} {l : Form}
variable {F : Family n}

open Cable
variable {H : Errors n} {w : Winding}

def moment (l : Form) (F : Family n) (w : Winding) :=
  ∑ p : Mark n, offset (F {first l p}) (jump l p) w

theorem at_origin (hs : ∀ X, Summable (F X univ)) (l : Form) (w : Winding) :
    HasDerivAt (fun t => loop (addPaths l F t) w) (moment l F w) 0 := by
  let Y := fun P : Group n => offset (F (marks l P)) (shift l P) w
  have h : HasDerivAt (fun t : ℝ => ∑ P ∈ (univ : Group n).powerset, t^P.card*Y P)
      (∑ p, Y {p}) 0 := by
    rw [← Stem.subset_linear]
    exact HasDerivAt.fun_sum fun _ _ => Stem.monomial ..
  simp only [Y,marks,image_singleton,shift,sum_singleton] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun t => as_poly hs w t)

theorem signal_eq (hf : Ready a b F) (ha : Big a) (hb : 2*a ≤ b)
    (hs : ∀ X, Summable (F X univ)) (l : Form) :
    signal a l F = (moment l F 0 / loop (F ∅) 0) / (side n:ℝ)^2 := by
  have hp : loop (addPaths l F 0) 0 ≠ 0 := by
    rw [no_paths,at_zero ha (hf.cost ha hb)]
    exact ((hf.cost ha hb).bulk_pos ha).ne'
  have hd := ((at_origin hs l 0).log hp).div_const ((side n:ℝ)^2)
  rw [no_paths] at hd
  have hh := radius_pos (ha.trans (show a ≤ b by linarith [ha.pos])) l
  apply HasDerivAt.deriv
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Bough.abs_small hh] with t ht
  rw [pressure,at_zero ha ((hf.tube ha hb l).cost ht)]

theorem pair (hf : Ready a b F) (ha : Big a) (hb : 2*a ≤ b)
    (l : Form) (hs : Track.Rain.Stage n a) (hw : Horizon.near n (twice w)) :
    Air.Pair (Coarse.Sky.window n a (radius b l)) (Mist.limitCost n) 2
      (fun t => (loop (addPaths l F t) 0:ℂ))
      (fun t => (loop (addPaths l F t) (twice w):ℂ)) := by
  have h := hf.tube ha hb l
  obtain ⟨U,hU⟩ := h.2
  obtain ⟨d,k,ε,w₀,h₁,h₂,he,hh⟩ := hs
  have hx := Mist.reach_disk h₁ h₂ hU.pos
  have hp := Fog.transfer h₁ h₂ he hU hU (fun t ht => (h.1 t ht).2.2.coat_symm _)
      (fun _ _ => Cable.Agrees.coat_common (fun _ _ _ _ => rfl) _)
      (hh w hw) (Or.inl (rfl : (0:Site n) = 0))
  exact hp.congr (fun t ht => by rw [at_zero ha (h.cost (ht.trans_le hx)),Arbor.bulk])
    (fun t ht => by rw [even_loop ha (h.cost (ht.trans_le hx))])

end Elbow
end Plaquette
