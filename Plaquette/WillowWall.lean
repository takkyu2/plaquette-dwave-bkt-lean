module

public import Plaquette.WillowCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! One bank of elementary electronic transfers suffices to obstruct gauging away the twist. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor Mirror Plaquette.Lattice Surface Surface.Phase
namespace Willow
open Cedar
set_option synthInstance.maxSize 4096

variable {d : ℕ} {W P E : Type} [Fintype W] [DecidableEq W] [Fintype P] [Fintype E]
  (a : Layers d W P E) (s : Signs W) {g : ℝ}

def reverse (W : Type) : Lines W ≃ Lines W where
  toFun i := (i.1,i.2.1,!i.2.2)
  invFun i := (i.1,i.2.1,!i.2.2)
  left_inv i := by simp
  right_inv i := by simp

theorem post_paired (d : ℕ) (g : ℝ) :
    Paired (post (W:=W) d) (fun _ => g) Surface.Phase.seam := by
  refine ⟨reverse W,?_,fun _ => rfl,?_⟩
  · rintro ⟨c,t,q⟩
    cases q <;> simp [reverse,post,modeOp]
  rintro ⟨c,t,q⟩
  cases c <;> cases q <;> simp [reverse,Surface.Phase.seam,Surface.Phase.transfer,Surface.Phase.electron]

theorem post_frozen [Nonempty W] (hg : 0 < g) : Obstruction (a.piece s g) (post d) Surface.Phase.seam := by
  have hq := (wall_tracker a s g 0 (fun _ : Unit => 1)).stay ()
  simp only [wall,zero_div,zero_smul,sub_zero,one_smul] at hq
  apply two_faces _ (quiet_eq hq)
  · intro R ha ht
    exact Plum.full a s hg ha fun w q => ht (false,w,q) (charge_eq (mode_transfer ((0:Fin (d+1)),w) q))
  obtain ⟨w⟩ := ‹Nonempty W›
  exact ⟨(true,w,false),fun he => active (bank d true,w) (clear _ he)⟩

end Willow
end Plaquette
