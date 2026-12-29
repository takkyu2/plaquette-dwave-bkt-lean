module

public import Plaquette.ElbowOrbit
public import Plaquette.ElbowSpan
public import Plaquette.PeakThermal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Identification with the untouched electronic trace in every translated or rotated frame. -/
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

variable {O I E : Type} [Fintype O] [DecidableEq O] [Fintype I] [Fintype E]
  {G : Cell O I E} {β α d₀ K : ℝ} {f g : Fin 4 → O}

def leftLabel (p : Mark n) (f g : Fin 4 → O) := if sign p.1 then f else g
def rightLabel (p : Mark n) (f g : Fin 4 → O) := if sign p.1 then g else f

def observe (l : Form) (G : Cell O I E) (β : ℝ) (f g : Fin 4 → O) (p : Mark n) (w : Winding) :=
  pairRatio G none β (leftLabel p f g) (rightLabel p f g) (start l p) (stop l p) (w+dir (jump l p))

def value (l : Form) (G : Cell O I E) (β : ℝ) (f g : Fin 4 → O) (p : Mark n) :=
  corr G none β f g (first l p) (last l p)

def Correct (l : Form) (F : Family n) (G : Cell O I E) (β : ℝ) (f g : Fin 4 → O) (d₀ : ℝ) :=
  ∀ p : Mark n, ∀ j, Source (start l p) (stop l p) j →
    pairWeight G none β (leftLabel p f g) (rightLabel p f g) (start l p) (stop l p) j =
      d₀ * F {first l p} univ j

theorem unrestricted (O : Type) [Fintype O] (n : ℕ) : valid (Mode n O) none :=
  fun _ h => by cases h

theorem oriented (l : Form) (G : Cell O I E) (β : ℝ) (f g : Fin 4 → O) (p : Mark n) :
    corr G none β (leftLabel p f g) (rightLabel p f g) (start l p) (stop l p) =
      value l G β f g p := by
  cases he : sign p.1
  · simp only [leftLabel,rightLabel,start,stop,he,Bool.false_eq_true,ite_false]
    exact PairScale.thermal_pair β (H_symm G n) _ _ _
  simp [leftLabel,rightLabel,start,stop,he,value]

theorem Correct.value_eq (h : Correct l F G β f g d₀) (p : Mark n) :
    value l G β f g p = d₀ * uncut l F p / Z none (H G n) β := by
  rw [← oriented,corr,thermal]
  have hx := total G none β (unrestricted O n) (block none
    (observable (leftLabel p f g) (rightLabel p f g) (start l p) (stop l p)))
  have hu := ((Equiv.addRight (jump l p)).hasSum_iff.mpr hx)
  refine congrArg (fun r => r / Z none (H G n) β) ?_
  rw [uncut,← tsum_mul_left]
  symm
  refine HasSum.tsum_eq (hu.congr_fun fun j => ?_)
  symm
  change pairWeight G none β _ _ _ _ (j+jump l p) = _
  by_cases hc : closed j
  · rw [ite_eq_left hc,h _ _ ((Stem.source_translate (travel l p) j).mpr hc)]
  rw [ite_eq_right hc,mul_zero]
  exact Classical.byContradiction fun he => hc ((Stem.source_translate (travel l p) j).mp
    (Height.charged_net (source_pair G none β (unrestricted O n) _ _ _ _ he)))

theorem Correct.common (h : Correct l F G β f g d₀) (hf : Covariant F) (p q : Mark n) :
    value l G β f g p = value l G β f g q := by
  rw [h.value_eq,h.value_eq,same l hf p q]

end Elbow
end Plaquette
