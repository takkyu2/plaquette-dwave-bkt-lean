module

public import Plaquette.CoarseRenew
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A pointwise bound and support for the terms with at least two occurrences. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Height Test

variable {n j k d a : ℕ} {X Y Z₀ : Label n} {s h M N W b : ℝ}
    {P Q : Packet n} {o : Site n}
variable {α : Type} {G H J : Contact α} {A B C D E U V : Finset α} {x y : α}
    {X₀ Y₀ : α → Label n} {p u : α → Packet n} {w : α → ℂ} {m v : α → ℝ}


variable [DecidableEq α] {F : Finset α → Packet n}

theorem fuse_good {F : Finset α → Finset α → Packet n} {c : Finset α → Finset α → ℝ}
    (hf : ∀ U ⊆ A, ∀ V ⊆ A, U∪V=A → Good s h k X (F U V) (c U V)) :
    Good s h k X (fuse F A) (fuse c A) := by
  unfold fuse
  refine Good.sum fun U hu => Good.sum fun V hv => ?_
  split
  · exact hf U (mem_powerset.mp hu) V (mem_powerset.mp hv) (by assumption)
  exact .zero ..

def budget (G : Contact α) (D : Finset α) (w : α → ℂ) (m : α → ℝ) :=
  fuse (many G m w (fringe G D))

theorem higher_good (hf : ∀ U ⊆ D, Good s h k (region Y₀ U) (F U) (flat m U))
    (G : Contact α) (w : α → ℂ) (ha : A ⊆ D) :
    Good s h k (region Y₀ A) (higher G D w F A) (budget G D w m A) := by
  refine fuse_good fun U hu V hv _ => ?_
  unfold many
  split
  · rw [mul_comm]
    exact ((hf U (hu.trans ha)).larger (region_le Y₀ hu)).scale _
  exact .zero ..

omit [DecidableEq α] in
theorem press_good (hL : ∀ x ∈ D, Good s h k (Y₀ x) (u x) (m x)) (X : Label n) :
    Good s h k X (press Y₀ u D X) (press Y₀ m D X) := by
  refine Good.sum fun x hx => ?_
  obtain ⟨hs,he⟩ := mem_filter.mp hx
  rw [← he]
  exact hL _ hs

def nonlinear (G : Contact α) (D : Finset α) (Y₀ : α → Label n) (k : ℕ)
    (w : α → ℂ) (F : Finset α → Packet n) :=
  packUp (graph (reach k) Y₀) D (region Y₀) (higher G D w F)

def mass (G : Contact α) (D : Finset α) (Y₀ : α → Label n) (k : ℕ)
    (w : α → ℂ) (m : α → ℝ) :=
  press (region Y₀) (budget G D w m) (zones (graph (reach k) Y₀) D)

theorem nonlinear_good (hf : ∀ U ⊆ D, Good s h k (region Y₀ U) (F U) (flat m U))
    (G : Contact α) (w : α → ℂ) (X : Label n) :
    Good s h k X (nonlinear G D Y₀ k w F X) (mass G D Y₀ k w m X) :=
  press_good (D:=zones (graph (reach k) Y₀) D) (Y₀:=region Y₀)
    (fun _ hu => higher_good hf G w (mem_zones.mp hu).1) X

end Coarse
end Plaquette
