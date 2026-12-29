module

public import Plaquette.ReedGrow
public import Plaquette.LotBudget
public import Plaquette.CableFix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Real relative insertions and preservation of agreement away from moved sites. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Alder
open scoped Classical
open Harmonic Coarse Coarse.Background Seed.Coat Seed.Circuit Filter Topology Seed.Reed
open Height hiding flat

variable {n j k l d r L N m : ℕ} {o x y : Site n} {s h a t z ε δ E : ℝ}
    {u v : Winding} {F H : Errors n} {U : Bool → Bool → Errors n}
    {X₀ Y₀ : Bool → Site n} {w : Bool → Bool → Winding}


def relative (a z : ℝ) (F H : Errors n) (x y : Site n) (u : Winding) :=
  exactSum a H x y u / (‖pay a z x y u‖ * exactSum a F 0 0 0)

theorem cast_relative (a z : ℝ) (F H : Errors n) (x y : Site n) (u : Winding) :
    (relative a z F H x y u:ℂ) =
      (exactSum a H x y u:ℂ) / pay a z x y u / (exactSum a F 0 0 0:ℂ) := by
  rw [relative,Complex.ofReal_div,Complex.ofReal_mul]
  rw [← norm_pay,← div_div]

def det (V : Bool → Bool → ℝ) := V false false*V true true-V false true*V true false

theorem determinant {V : Bool → Bool → ℝ} :
    ‖Canopy.cycle (fun i j => (V i j:ℂ))‖ = |det V| := by
  simp only [Canopy.cycle,det,← Complex.ofReal_mul,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]

theorem four (h : Marked a E t k N l F z (exactSum a)) (hf : exactSum a F 0 0 0 ≠ 0)
    (u : Links a k N l F X₀ Y₀ w U) :
    |det (fun i j => relative a z F (U i j) (X₀ i) (Y₀ j) (w i j))| ≤ t := by
  rw [← determinant]
  simp only [cast_relative]
  exact (Seed.Reed.det.div (Complex.ofReal_ne_zero.mpr hf)).mp (h.2 _ _ _ _ u)

theorem moved (h : ∀ A, Far reachFactor (region Seed.seats A) {x,y} →
    ∀ u, On A u → H A u = F A u) (a : ℝ) :
    off x y (Veil.packet (Cable.coat a F)) (Veil.packet (Cable.coat a H)) := by
  have hh : off x y (Cable.coat a F) (Cable.coat a H) := by
    intro A _ hf u _
    refine sum_congr rfl fun D hd => ?_
    have h₁ : Far reachFactor (region Seed.seats D) {x,y} := by
      intro z hz
      obtain ⟨e,he,he'⟩ := mem_region.mp hz
      exact hf z (mem_region.mpr ⟨e,mem_powerset.mp hd he,he'⟩)
    rw [h _ h₁ _ (cut_on D u)]
  intro A hA hg u hu
  exact sum_congr rfl fun j hj =>
    congrArg (_ * ·) (hh A hA hg _ (Veil.combine_on hu (mem_box.mp hj).1))

end Alder
end Plaquette
