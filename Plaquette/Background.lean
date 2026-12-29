module

public import Plaquette.Gentle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A prescribed slope and congruence on a neighborhood. Large labels do not require a choice of potential. -/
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

variable {s h b r M N : ℝ} {I : Flow n} {f g φ ψ : Face n} {U : Test.Z n}
    {T : Tagged n → ℂ} {z : Tagged n}


structure Background (n : ℕ) where
  faults : Label n
  radius : ℕ
  field : Flow n
  offset : Face n

namespace Background

variable (D : Background n)

def remote (j : ℕ) (X : Label n) := Far (D.radius * spanR j) X D.faults

def lifted (s : ℝ) (j : ℕ) (X : Label n) (ψ : Face n) :=
  ∀ x, Near X (margin j+10) x →
    (∀ i, rot ψ i x = s⁻¹ * D.field i x) ∧ ∃ m : ℤ, s*ψ x + D.offset x = (m:ℝ)

def CanLift (s h : ℝ) (j : ℕ) :=
  ∀ X ∈ labels n j, tiles j X ≤ 1 → D.remote j X →
    ∃ ψ, D.lifted s j X ψ ∧ Gentle j X h ψ

def Matches (s : ℝ) (j : ℕ) (F G : Batch n) :=
  ∀ X ∈ labels n j, D.remote j X → ∀ ψ, D.lifted s j X ψ → G X = shiftBy ψ (F X)

def choose (s h : ℝ) (j : ℕ) (X : Label n) :=
  if he : ∃ ψ, D.lifted s j X ψ ∧ Gentle j X h ψ then Classical.choose he else 0

variable {D}

theorem CanLift.gives (a : D.CanLift s h j) (hx : X ∈ labels n j)
    (ht : tiles j X ≤ 1) (hr : D.remote j X) :
    D.lifted s j X (D.choose s h j X) ∧ Gentle j X h (D.choose s h j X) := by
  rw [choose,dite_eq_left (a X hx ht hr)]
  exact Classical.choose_spec (a X hx ht hr)

def reaches (j : ℕ) (X Y : Label n) := ∀ x ∈ X, Near Y (spanR j) x

theorem remote.before (a : D.remote k Y) (hc : 1 ≤ D.radius) (z : Zoom n j k b)
    (he : reaches j X Y) : D.remote j X := by
  have h₁ := Nat.mul_le_mul_left D.radius z.stepN
  have h₂ := Nat.mul_le_mul_right (spanR j) hc
  intro x hx y hy
  obtain ⟨u,hu,hxu⟩ := he x hx
  specialize a u hu y hy
  have := chain_dist u x y
  rw [reverse_dist x] at hxu
  rw [← mul_assoc, mul_comm D.radius 1000,mul_assoc] at h₁
  omega

theorem lifted.before (a : D.lifted s k Y ψ) (z : Zoom n j k b) (he : reaches j X Y) :
    D.lifted s j X ψ := by
  rintro x ⟨t,ht,h⟩
  apply a
  apply ((he t ht).chain h).mono _ (Subset.refl _)
  have := z.stepN
  unfold margin; omega

theorem reaches.mono (hu : X ⊆ Y) (j : ℕ) : reaches j X Y :=
  fun x hx => ⟨x,hu hx,by simp [R_zero]⟩

end Background

end Coarse
end Plaquette
