module

public import Plaquette.StemSector
public import Plaquette.PoleWalk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Distance and divergence of the two ends of every marked path. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Stem
open Filter Topology Harmonic Seed.Coat Coarse.Choices Polymer Veil Arbor
open scoped Classical
variable {n d D L i : ℕ} {a b r t : ℝ} {x y : Site n} {e f : Bond n}
  {F H : Errors n} {A B S T : Part n} {u v j : Current n}

variable {p q : Mark n} {P Q : Group n}

def front (D : ℕ) (p : Mark n) := if p.2.1 then (ray p D).1 else p.1.1
def back (D : ℕ) (p : Mark n) := if p.2.1 then tip p.1 else tip (ray p D)

theorem extend (p : Mark n) (D : ℕ) :
    let e := ray p (D+1)
    (front (D+1) p = front D p ∧ back (D+1) p = tip e ∧ e.1 = back D p) ∨
    (back (D+1) p = back D p ∧ front (D+1) p = e.1 ∧ tip e = front D p) := by
  cases h : p.2.1 <;> simp [front,back,h,ray,next,tip]

theorem stretch (p : Mark n) (D : ℕ) :
    back D p - front D p = (D+1) • step p.1.2 := by
  induction D with
  | zero => simp [back,front,ray,tip]
  | succ D ih =>
    rw [add_smul,one_smul,← ih]
    rcases extend p D with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩
    · rw [h₁,h₂,tip,h₃,ray_dir]
      abel
    rw [h₁,h₂,← h₃,tip,ray_dir]
    abel

theorem spans (p : Mark n) (h : 2*(D+1) ≤ side n) :
    R (back D p - front D p) = D+1 := by
  rw [stretch]
  have ht := Height.small_rad h
  have hz : rad (0 : Coord n) = 0 := by simp [rad]
  cases p.1.2
  · change max (rad ((D+1) • (1:Coord n))) (rad ((D+1) • (0:Coord n))) = D+1
    rw [smul_zero,nsmul_eq_mul,mul_one,ht,hz,max_eq_left (by omega)]
  change max (rad ((D+1) • (0:Coord n))) (rad ((D+1) • (1:Coord n))) = D+1
  rw [smul_zero,nsmul_eq_mul,mul_one,ht,hz,max_eq_right (by omega)]

theorem jump_balance (p : Mark n) (D : ℕ) (z : Site n) :
    balance (jump D p) z = Veil.ray (front D p) (back D p) z * charge p.2.2 := by
  induction D with
  | zero => simp [jump,ray,front,back,balance_one]
  | succ D ih =>
    rw [show jump (D+1) p = jump D p + Pi.single (ray p (D+1)) (charge p.2.2) by
      rw [jump,jump,sum_range_succ],balance_add,balance_one,ih,← add_mul]
    rcases extend p D with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩ <;>
      rw [h₁,h₂,h₃] <;> unfold Veil.ray <;> ring

theorem ends (p : Mark n) (h : 2*(D+1) ≤ side n) :
    ∃ x y, R (x-y) = D+1 ∧ Source x y (jump D p) := by
  cases hp : p.2.2
  · refine ⟨front D p,back D p,by rw [Height.reverse_dist];exact spans p h,?_⟩
    ext z
    rw [net_eq,jump_balance,Pi.smul_apply,smul_eq_mul,source_eq]
    simp [charge,hp,mul_comm]
  refine ⟨back D p,front D p,spans p h,?_⟩
  ext z
  rw [net_eq,jump_balance,Pi.smul_apply,smul_eq_mul,source_eq]
  simp [charge,hp,Veil.ray]
  ring

end Stem
end Plaquette
