module

public import Plaquette.PoolBond
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! All nonzero Poisson harmonics, with no restriction on the total frequency or the size of the cutoff. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seed
open scoped Classical
open Matrix Finset Test Polymer Coarse
open Height hiding flat
variable {n j k : ℕ} {X Y : Label n} {o x y : Site n} {s h b p q r : ℝ}
    {I J : Flow n} {ψ φ : Face n} {m : Site n → ℤ}

open Coarse.Choices
variable {α β : Type} {a z : ℝ} {U : Finset ℤ} {T : ℝ → ℝ}
  {S : Set ℝ} {i : ℕ} {l : Bool} {π₀ : Picture n}

namespace Pool
variable {F F' : Pool n α} {G G' : Pool n β}

def note (x : Site n) (k : ℤ) : Word n := (0,Pi.single x k)

def modes (n i : ℕ) : Pool n (Site n × ℤ) where
  gate := owner _
  list := univ ×ˢ ((Theta.band i).erase 0)
  label u := {u.1}
  value u := note u.1 u.2
  degree _ := 2
  wt _ _ := 1

theorem modes_smooth (S : Set ℝ) : (modes n i).Smooth S :=
  fun _ _ => continuousOn_const

theorem modes_higher : (modes n i).Higher := fun _ _ => le_rfl

theorem note_local (x : Site n) (m : ℤ) : Local {x} (note x m) := by
  refine ⟨fun i y h => False.elim (h rfl),fun y hy => ?_⟩
  by_cases he : y = x
  · rw [he]; exact near_self ..
  simp [note,Jacobi.z,he] at hy

theorem note_fee (s : ℝ) (x : Site n) (m : ℤ) :
    fee s (note x m) = Real.exp (-(s^2/4 * |(m:ℝ)|)) := by
  simp [fee,bill,note,weight,mass,Jacobi.z,Pi.single_apply,apply_ite abs]

theorem modes_exclusive : Exclusive (modes n i).gate (modes n i).list (modes n i).value := by
  intro u _ v _ x hx hy
  have h₁ : x = u.1 := by by_contra h; simp [modes,note,h] at hx
  have h₂ : x = v.1 := by by_contra h; simp [modes,note,h] at hy
  exact h₁.symm.trans h₂

theorem mode_sum (ha : Big a) (hs : a ≤ s) (i : ℕ) :
    ∑ k ∈ (Theta.band i).erase 0, Real.exp (-(s^2/4 * |(k:ℝ)|)) ≤ a^(-3999:ℤ) := by
  have hq : 4000*a ≤ s^2/8 := by
    linarith only [pow_le_pow_left₀ ha.pos.le hs 2,mul_le_mul_of_nonneg_right ha.base ha.pos.le,ha.pos]
  have he := ha.exp_down 4000 (t:=s^2/8) (by norm_num;exact hq)
  have h₁ := Harmonic.sum_shell (by norm_num : (0:ℝ)<1)
  have h₂ := (h₁.summable.sum_le_tsum ((Theta.band i).erase 0)
    (fun _ _ => (Real.exp_pos _).le)).trans (h₁.tsum_eq.le.trans
      (Theta.fee_bound zero_lt_one le_rfl))
  refine le_trans ?_ ((he.mul (ha.const (f:=4/1) (by norm_num) (by norm_num))).le (by decide))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le)
  rw [mul_sum]
  refine sum_le_sum fun k hk => ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  have hh := Theta.unit_le (mem_erase.mp hk).1
  have hp : 1 ≤ s^2/8 := by linarith [ha.two]
  linarith only [mul_le_mul_of_nonneg_left hh (div_nonneg (sq_nonneg s) (by norm_num : (0:ℝ)≤8)),
    mul_le_mul_of_nonneg_right hp (abs_nonneg (k:ℝ))]

end Pool

end Seed
end Plaquette
