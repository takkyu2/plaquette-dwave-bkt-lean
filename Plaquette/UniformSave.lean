module

public import Plaquette.FrameGroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The five symmetries survive the extraction. Field reversal gives the analytic evenness condition. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d : ℕ} {X Y : Label n} {o x y : Site n} {P Q : Packet n}
    {F : Batch n} {i l : Bool} {t : ℝ}


open Picture

theorem all_reverse (P : Packet n) (T : Tagged n → ℂ) :
    act ((reverseAll n).send P) T = act P (fun z => T (-z)) := by
  exact (reverseAll n).test P T (fun z => T (-z)) (fun z => rfl)

theorem same_id (X : Label n) : (same n).label X = X := by
  simp [Frame.label,same]

theorem Uniform.even (g : Uniform j F) : EvenAt j F := by
  intro X hx T
  have h : F X = (reverseAll n).send (F X) := by
    have he := g.flip X hx
    change F ((same n).label X) = _ at he
    rwa [same_id] at he
  rw [← all_reverse,← h]

theorem Uniform.next (g : Uniform j F) (k : ℕ) (t : ℝ) (ha : 1000*spanR j < side n)
    (hp : Supported j F) : Uniform k (remainder j k F t) := by
  exact ⟨fun o => Picture.remainder _ k t (g.trans o) ha hp,
    Picture.remainder _ k t g.swap ha hp,Picture.remainder _ k t g.mirror ha hp,
    Picture.remainder _ k t g.flip ha hp,Picture.remainder _ k t g.real ha hp⟩

theorem Sized.support {s h r M : ℝ} (a : Sized s h j r F M) : Supported j F := by
  obtain ⟨_,g⟩ := a
  exact fun X hx => (g.good X hx).on

end Coarse
end Plaquette
