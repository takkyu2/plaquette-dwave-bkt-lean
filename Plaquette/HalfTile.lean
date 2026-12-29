module

public import Plaquette.TileExit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Halving of packing numbers and the linear saving on all large connected inputs. -/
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


theorem tiles_halve (h : X ∈ labels n j) (ht : 2 ≤ tiles k X) (hj : j ≤ k)
    (he : 4003*spanR j ≤ spanR k) : 2*tiles k X ≤ tiles j X := by
  have hb := fun x hx => buddy h ht hj (o:=x) hx
  choose! z hz hu hv using hb
  let F : Site n × Bool → Site n := fun p => if p.2 then z p.1 else p.1
  have hh := double_centers (X:=X) (F:=F) he
    (fun x hx i => by cases i <;> simp [F,R_zero,hv x hx])
    (fun x hx => by simpa [F] using hu x hx)
  let D := centers k X ×ˢ (univ:Finset Bool)
  have hi : Set.InjOn F D :=
    fun x hx y hy e => hh x hx y hy (by simp [e,R_zero])
  have hs : D.image F ⊆ X := by
    intro y hy
    obtain ⟨⟨x,i⟩,hx,rfl⟩ := mem_image.mp hy
    have h := (mem_product.mp hx).1
    cases i
    · exact centers_in _ _ h
    exact hz x h
  have hf : Fits (pixel n (spanR j)) (D.image F) := by
    intro x hx y hy p
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact congrArg F (hh u hu v hv p)
  have hc := tiles_lower hs hf
  rw [card_image_of_injOn hi] at hc
  simpa only [D,tiles,card_product,card_univ,Fintype.card_bool,mul_comm] using hc

structure Wide (n j k : ℕ) (b : ℝ) : Prop extends Zoom n j k b where
  doubled : 4003*spanR j ≤ spanR k

theorem Wide.save (g : Wide n j k b) (h : X ∈ labels n j) (ht : 2 ≤ tiles j X) :
    2*tiles k X ≤ tiles j X := by
  rcases le_or_gt 2 (tiles k X) with he|he
  · exact tiles_halve h he g.scale_lt.le g.doubled
  omega

theorem Wide.control (g : Wide n j k b) (h : X ∈ labels n j) :
    2*tiles k X ≤ tiles j X + 1 := by
  rcases le_or_gt 2 (tiles k X) with he|he
  · exact (tiles_halve h he g.scale_lt.le g.doubled).trans (Nat.le_succ _)
  have := tiles_one j (mem_labels.mp h).1
  omega

end Coarse
end Plaquette
