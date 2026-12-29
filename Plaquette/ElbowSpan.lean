module

public import Plaquette.ElbowCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Geometry of the two endpoints at fixed arm lengths. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Elbow
open Filter Topology Harmonic Seed.Coat Coarse.Choices Polymer Veil Arbor
open scoped Classical
variable {n d D i : ℕ} {a b r t : ℝ} {x y : Site n} {e f : Bond n}
  {A B S T : Part n} {u v j : Current n}
variable {p q : Mark n} {P Q : Group n} {l : Form}
variable {F : Family n}


def Usable (l : Form) := l.bend = true ∨ l.right < l.left

theorem span (m : Stem.Mark n) (h : 2*(D+1) ≤ side n) :
    R (terminal D m - pole m) = D+1 := by
  rw [← still D m,terminal,stationary]
  cases m.2.1
  · exact Stem.spans m h
  change R (Stem.front D m - Stem.back D m) = _
  rw [Height.reverse_dist]
  exact Stem.spans m h

theorem off_axis {b : Bool} {m : Stem.Mark n} (hm : m.1.2 ≠ b) (D : ℕ) :
    coord b (terminal D m - pole m) = 0 := by
  rw [reach]
  have hz : coord b ((D+1) • step (n:=n) m.1.2) = 0 := by
    rw [show coord b ((D+1) • step (n:=n) m.1.2) = (D+1) • coord b (step m.1.2) from
      (by cases b <;> rfl),coord_step,ite_eq_right hm,smul_zero]
  split
  · rw [show coord b (-((D+1) • step (n:=n) m.1.2)) = -coord b ((D+1) • step m.1.2) from
      (by cases b <;> rfl),hz,neg_zero]
  exact hz

theorem different (hl : Usable l) (hn : 2*l.length ≤ side n) (p : Mark n) :
    first l p ≠ last l p := by
  have ho : pole (other l p) = pole p.1 := root ..
  unfold Form.length at hn
  have h₁ := span p.1 (D:=l.left) (by omega)
  have h₂ := span (other l p) (D:=l.right) (by omega)
  rw [ho] at h₂
  intro he
  unfold first last at he
  rcases hl with hl|hl
  · have hx : (other l p).1.2 ≠ p.1.1.2 := by
      change turn l _ ≠ _
      simp [turn,hl]
    have h₃ := off_axis hx l.right
    rw [ho,← he] at h₃
    have h₄ := off_axis (m:=p.1) (b:=(!p.1.1.2)) (by simp) l.left
    have hz : terminal l.left p.1 - pole p.1 = 0 := by
      cases hh : p.1.1.2 <;> simp [hh,coord] at h₃ h₄ <;> exact Prod.ext (by assumption) (by assumption)
    rw [hz,R_zero] at h₁
    omega
  rw [he,h₂] at h₁
  omega

end Elbow
end Plaquette
