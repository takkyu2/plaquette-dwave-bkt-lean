module

public import Plaquette.TileJoin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Uniform bounds on translated squares, valid also beyond the injectivity radius. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d a : ℕ} {X Y Z₀ : Label n} {s h M N W b : ℝ}
    {P Q : Packet n} {o : Site n}
variable {α : Type} {G H J : Contact α} {A B C D E U V : Finset α} {x y : α}
    {X₀ Y₀ : α → Label n} {p u : α → Packet n} {w : α → ℂ} {m v : α → ℝ}


def square (o : Site n) (a : ℕ) := univ.filter fun z => R (z-o) ≤ a

@[simp] theorem mem_square {z : Site n} : z ∈ square o a ↔ R (z-o) ≤ a := by
  simp [square]

theorem square_card (o : Site n) (a : ℕ) : (square o a).card = (ball n a).card := by
  refine card_bij (fun z _ => z-o) (fun _ hz =>
    mem_filter.mpr ⟨mem_univ _,mem_square.mp hz⟩) ?_ ?_
  · intro x _ y _ e; exact sub_left_inj.mp e
  intro y hy
  exact ⟨y+o,by simpa only [mem_square,add_sub_cancel_right] using (mem_filter.mp hy).2,
    add_sub_cancel_right ..⟩

theorem ball_lower (ha : a ≤ side n) : a^2 ≤ (ball n a).card := by
  let f (z : Fin a × Fin a) : Site n := ((z.1.val:Coord n),(z.2.val:Coord n))
  have he (z : Fin a) : (z.val:Coord n).val = z.val :=
    ZMod.val_natCast_of_lt (z.isLt.trans_le ha)
  have hb : univ.image f ⊆ ball n a := by
    intro y hy
    obtain ⟨z,_,rfl⟩ := mem_image.mp hy
    refine mem_filter.mpr ⟨mem_univ _,max_le ?_ ?_⟩
    · exact (min_le_left _ _).trans ((he z.1).trans_le z.1.isLt.le)
    exact (min_le_left _ _).trans ((he z.2).trans_le z.2.isLt.le)
  have hi : Function.Injective f := by
    intro z w h
    apply Prod.ext
    · apply Fin.ext
      simpa only [f,he] using congrArg (fun y : Site n => y.1.val) h
    apply Fin.ext
    simpa only [f,he] using congrArg (fun y : Site n => y.2.val) h
  have ht := card_le_card hb
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_prod,Fintype.card_fin,← sq] at ht
  exact ht

theorem square_lower (o : Site n) (hr : spanR j ≤ side n) :
    lengthR j ^ 2 ≤ ((square o (spanR j)).card:ℝ) := by
  rw [square_card,lengthR]
  exact_mod_cast ball_lower hr

theorem square_upper (o : Site n) (a : ℕ) :
    ((square o a).card:ℝ) ≤ (2*(a:ℝ)+1)^2 := by
  rw [square_card]
  exact_mod_cast ball_card n a

end Coarse
end Plaquette
