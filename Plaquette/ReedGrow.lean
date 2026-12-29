module

public import Plaquette.ReedLimit
public import Plaquette.GrowCheck
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Keep a common interpolation value for all electronic sectors in the observation window. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seed
open scoped Classical
open Matrix Finset Test Polymer Coarse
open Height hiding flat
namespace Reed
open Harmonic Coarse.Background Coarse.Choices Coarse.Firth Coarse.Glen Circuit Filter Topology

variable {n j k l d r L N m : ℕ} {X Y : Label n} {o x y : Site n}
    {s h a t z ε δ E : ℝ} {D : Background n} {u v : Winding} {b : Bool}
    {α : Type} {C : Circuit n α} {f g : α → ℝ}
    {X₀ Y₀ : Bool → Site n} {w : Bool → Bool → Winding} {G : Bool → Bool → α → ℝ}

open Coat
variable {F H : Errors n} {U : Bool → Bool → Errors n}


open Horizon

def Tune (n : ℕ) (a E t : ℝ) (N l : ℕ) :=
  ∃ k, (∀ w, Horizon.near n (twice w) → shortBand n k w) ∧ ∀ F : Errors n,
    Inputs F → Coat.budget a F → Coat.Symm F →
      ∃ z ∈ Theta.interval a, Marked a E t k N l F z (exactSum a)

theorem tune (ha : Big a) (ht : 0 < t) :
    ∃ N l, ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧ (∀ n, 0 ≤ E n) ∧
      ∀ᶠ n : ℕ in atTop, Tune n a (E n) t N l := by
  obtain ⟨d,hd⟩ := ha.dyadic
  obtain ⟨ε,N,l,ho⟩ := Firth.prepare hd ht
  have hu : 0 ≤ Choices.tiny a := (ha.power (-2020)).pos
  have hv : 0 ≤ other a := (ha.power (-1740)).pos
  have h₀ := (error_zero d (Choices.tiny a) (Choices.other a)).comp (deep hd.large)
  refine ⟨N,l,_,h₀,?_,?_⟩
  · intro n; simp only [Function.comp_apply,error,Scale.width]; positivity
  filter_upwards [Horizon.band hd.large, fits hd.large hu hv,h₀.eventually (ge_mem_nhds ho.precision.1)]
    with n hn h he
  refine ⟨_,?_,fun F hf hb hs => exact_mark hf hb hs hd ho h.1 he⟩
  intro w hw
  refine hn w (lt_of_le_of_lt (Real.exp_le_exp.mpr ?_) hw)
  rw [size_twice]
  unfold size
  linarith [abs_nonneg (w true:ℝ),abs_nonneg (w false:ℝ)]

end Reed
end Seed
end Plaquette
