module

public import Plaquette.LightWalk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Diagonalization of the unnormalized torus Laplacian in the two real components. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
namespace Light
open Filter Topology Real

open scoped ComplexConjugate
set_option synthInstance.maxSize 4096
variable {n d : ℕ}

def symbolL (k : Grid n d) := 2*(n:ℝ)*(1-speed k)
def average (f : Grid n d → ℝ) (x : Grid n d) :=
  (∑ a, (f (step a x) + f (previous a x)))/(2*n)

theorem axis_action (a : Fin n) (f h : Grid n d → ℝ) :
    ∑ x, bondAt f h x (step a x) =
      ∑ x, (2*f x-(f (step a x)+f (previous a x))) * h x := by
  let q (x : Grid n d) := (f x - f (previous a x))*h x
  have he (x : Grid n d) : bondAt f h x (step a x) = (f x-f (step a x))*h x + q (step a x) := by
    unfold q
    rw [bondAt,previous_step]
    ring
  have ht : ∑ x, q (step a x) = ∑ x, q x := Equiv.sum_comp (advance a d) q
  simp only [he,sum_add_distrib,ht]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => by unfold q;ring

theorem lap_eq (f : Grid n d → ℝ) (x : Grid n d) :
    lap f x = ∑ a, (2*f x - (f (step a x) + f (previous a x))) := by
  rw [lap,dir]
  refine sum_congr rfl fun a _ => ?_
  rw [axis_action]
  simp [atomAt,mul_ite]

theorem wave_next (k x : Grid n d) (b : Bool) (a : Fin n) :
    wave k b (step a x) + wave k b (previous a x) =
      2*C (k a)*wave k b x := by
  cases b <;> simp only [wave,phase_step,phase_back,Bool.false_eq_true,ite_false,
    ite_true,C_add,C_sub,S_add,S_sub] <;> ring

variable [NeZero n]

theorem average_wave (k x : Grid n d) (b : Bool) :
    average (wave k b) x = speed k * wave k b x := by
  simp only [average,wave_next,← sum_mul,← mul_sum,speed_sum]
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  field_simp

theorem wave_lap (k : Grid n d) (b : Bool) (x : Grid n d) :
    lap (wave k b) x = symbolL k * wave k b x := by
  simp only [lap_eq,wave_next,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,← sum_mul,← mul_sum,speed_sum,symbolL]
  ring

theorem symbolL_pos {k : Grid n d} (h : k ≠ 0) : 0 < symbolL k := by
  have ht : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  exact mul_pos (by positivity)
    (sub_pos.mpr (lt_of_le_of_ne (abs_le.mp (speed_bound k)).2 (mt speed_one.mp h)))

theorem wave_energy (k : Grid n d) (b : Bool) :
    dir (wave k b) (wave k b) = symbolL k * ∑ x, wave k b x ^ 2 := by
  simp only [← lap_apply,wave_lap,mul_assoc,← sq,← mul_sum]

theorem wave_charge {k : Grid n d} (hk : k ≠ 0) (b : Bool) :
    ∑ x, wave k b x = 0 := by
  have h := lap_sum (wave k b)
  simp only [wave_lap,← mul_sum] at h
  exact (mul_eq_zero.mp h).resolve_left (symbolL_pos hk).ne'

theorem spectral_pair (k : Grid n d) (b : Bool) (f : Grid n d → ℝ) :
    ∑ x, lap f x * wave k b x = symbolL k * ∑ x, wave k b x * f x := by
  rw [lap_apply,dir_symm,← lap_apply]
  simp only [wave_lap,mul_assoc,← mul_sum]


end Light
end Crystal
end Plaquette
