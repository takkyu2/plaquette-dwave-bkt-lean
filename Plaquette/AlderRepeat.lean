module

public import Plaquette.AlderWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Repeat one physical pair four times, changing just one of the four winding sectors. -/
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

def amp (a z : ℝ) (F H : Errors n) (x y : Site n) := relative a z F H x y 0

variable (g : Valid a E t z k N l F) (h : Fair a x y F H) (hd : Firth.floor N l < R (x-y))
include g h hd

theorem base : 9/10 ≤ amp a z F H x y ∧ amp a z F H x y ≤ 11/10 := by
  have hs := abs_le.mp (close g h hd (free n))
  unfold amp
  constructor <;> linarith

theorem repeat_one (hv : Horizon.near n (twice v)) :
    |relative a z F H x y v * amp a z F H x y - amp a z F H x y * amp a z F H x y| ≤ t := by
  let w : Bool → Bool → Winding := fun i j => if i || j then 0 else v
  have hw (i j : Bool) : Horizon.near n (twice (w i j)) := by
    dsimp [w]
    split
    · exact free n
    exact hv
  have hu : Links a k N l F (fun _ => x) (fun _ => y) w (fun _ _ => H) :=
    ⟨(fun _ _ => hd),(fun i j => g.window.short _ (hw i j)),
      (fun i j => g.window.narrow _ (hw i j)),fun _ _ => h.2.2.2.1,fun _ _ => h.2.2.2.2.1,
      fun _ _ => h.2.2.2.2.2,fun _ _ _ _ _ _ => rfl,fun _ _ _ _ _ _ => rfl⟩
  simpa only [det,w,amp,Bool.false_or,Bool.true_or,ite_true,Bool.false_eq_true,ite_false] using
    four g.check g.present hu

theorem uniform (hv : Horizon.near n (twice v)) :
    |relative a z F H x y v / amp a z F H x y - 1| ≤ 2*t := by
  have he := repeat_one g h hd hv
  have ht := (abs_nonneg _).trans he
  have ha := (base g h hd).1
  have hu : 0 < amp a z F H x y := by linarith
  have hh : 1 ≤ 2 * (amp a z F H x y)^2 := by nlinarith
  rw [show ∀ a b : ℝ, 0 < b → a/b - 1 = (a*b-b*b)/b^2 from by
    intro a b hb;field_simp,abs_div,
    abs_of_nonneg (sq_nonneg (amp a z F H x y)),div_le_iff₀ (by positivity)]
  · exact he.trans ((le_mul_of_one_le_right ht hh).trans_eq (by ring))
  exact hu

end Alder
end Plaquette
