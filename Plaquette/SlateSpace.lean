module

public import Plaquette.SlateLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Uniform Euclidean resistance asymptotics inside a periodic square. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Height
namespace Slate
open Real Filter Topology
set_option synthInstance.maxSize 4096
variable {n : ℕ} {x y : ℝ}


open SpinWave

theorem reverse_offset (n : ℕ) (a b : ℤ) :
    offset n |a| |b| = offset n a b ∧ offset n b a = offset n a b := by
  simp [offset,unsigned,ell,d,sq_abs,transpose n a b,add_comm ((b:ℝ)^2)]

theorem in_box (n : ℕ) (a b : ℤ) (r : ℕ) (hr : r = max a.natAbs b.natAbs)
    (hl : 16 ≤ r) (hm : 2*r ≤ side n) :
    |offset n a b| ≤ 4096/(r:ℝ) + 8192*(r:ℝ)/side n := by
  have he : (r:ℤ) = max |a| |b| := by rw [hr,Nat.cast_max,Int.natCast_natAbs,Int.natCast_natAbs]
  have hp : 16 ≤ (r:ℤ) := by omega
  have hh : 2*(r:ℤ) ≤ side n := by omega
  rw [← (reverse_offset n a b).1,← Int.cast_natCast (R:=ℝ) r]
  rcases le_total |b| |a| with h|h
  · rw [max_eq_left h] at he
    rw [← he]
    exact limit hp hh (by rwa [abs_abs,he])
  rw [max_eq_right h] at he
  rw [← (reverse_offset n |a| |b|).2,← he]
  exact limit hp hh (by rwa [abs_abs,he])

def length (u v : Point) :=
  sqrt (((u.1:ℝ)-v.1)^2 + ((u.2:ℝ)-v.2)^2)

theorem energy (n : ℕ) (u v : Point) (hl : 16 ≤ radius u v) (hm : 2*radius u v ≤ side n) :
    |π*resistance (place n u) (place n v) - log (length u v) - constant| ≤
      4096/(radius u v:ℝ) + 8192*(radius u v:ℝ)/side n := by
  have hp : resistance (place n u) (place n v) = atPoint n (u.1-v.1) (u.2-v.2) := by
    rw [atPoint,resistance_eq,resistance_eq,sub_zero]
    simp [place]
  rw [hp,length,log_sqrt (by positivity)]
  have he := in_box n (u.1-v.1) (u.2-v.2) (radius u v) rfl hl hm
  simpa only [offset,ell,d,Int.cast_sub] using he

end Slate
end Height
end Plaquette
