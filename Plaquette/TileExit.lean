module

public import Plaquette.SeparatedSet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! In a connected label, the first step leaving the old ball reaches a point within one contact range of that ball. -/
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


theorem link_exit {x y : Site n} (hp : Polymer.Link (pixel n d) X x y)
    (h₁ : R (o-x) ≤ a) (h₂ : a < R (o-y)) : ∃ z ∈ X, a < R (o-z) ∧ R (o-z) ≤ a+d := by
  induction hp with
  | @step x y hx hy he =>
    exact ⟨y,hy,h₂,(chain_dist ..).trans (Nat.add_le_add h₁ he)⟩
  | @join x y z h k ih ik =>
    rcases le_or_gt (R (o-y)) a with hm|hm
    · exact ik hm h₂
    exact ih h₁ hm

theorem buddy (h : X ∈ labels n j) (ht : 2 ≤ tiles k X) (hj : j ≤ k)
    (hx : o ∈ centers k X) :
    ∃ z ∈ X, spanR j < R (o-z) ∧ R (o-z) ≤ 2001*spanR j := by
  have he : ∃ y ∈ centers k X, y ≠ o := by
    by_contra! hn
    have hh : centers k X ⊆ {o} := fun y hy => mem_singleton.mpr (hn y hy)
    have hu := card_le_card hh
    rw [card_singleton] at hu
    unfold tiles at ht
    omega
  obtain ⟨y,hy,hn⟩ := he
  have hh := (mem_labels.mp h).2 o (centers_in _ _ hx) y (centers_in _ _ hy)
  have hf : spanR j < R (o-y) := lt_of_not_ge fun h =>
    hn (spaced _ _ _ hx _ hy (le_trans h (span_mono hj))).symm
  have he := link_exit hh (a:=spanR j) (o:=o) (by simp [R_zero]) hf
  rwa [show spanR j + reach j = 2001*spanR j by unfold reach; omega] at he

theorem close_centers {x y v w : Site n} (he : 4003*spanR j ≤ spanR k)
    (hx : x ∈ centers k X) (hy : y ∈ centers k X)
    (hv : R (x-v) ≤ 2001*spanR j) (hw : R (y-w) ≤ 2001*spanR j)
    (hp : R (v-w) ≤ spanR j) : x = y := by
  apply spaced k X _ hx _ hy
  change R (x-y) ≤ spanR k
  have h₁ := chain_dist x v y
  have h₂ := chain_dist v w y
  rw [reverse_dist w y] at h₂
  omega

theorem double_centers {F : Site n × Bool → Site n}
    (he : 4003*spanR j ≤ spanR k)
    (hf : ∀ x ∈ centers k X, ∀ i, R (x-F (x,i)) ≤ 2001*spanR j)
    (hd : ∀ x ∈ centers k X, spanR j < R (F (x,false)-F (x,true))) :
    ∀ p ∈ centers k X ×ˢ univ, ∀ q ∈ centers k X ×ˢ univ, R (F p-F q) ≤ spanR j → p=q := by
  rintro ⟨x,i⟩ hx ⟨y,t⟩ hy hp
  have hu := (mem_product.mp hx).1
  have hv := (mem_product.mp hy).1
  have hh := close_centers he hu hv (hf x hu i) (hf y hv t) hp
  dsimp only at hh
  subst y
  cases i <;> cases t
  · rfl
  · exact False.elim ((not_lt.mpr hp) (hd _ hu))
  · rw [reverse_dist] at hp
    exact False.elim ((not_lt.mpr hp) (hd _ hu))
  · rfl

end Coarse
end Plaquette
