module

public import Plaquette.WakeBasic
public import Plaquette.WakeDeriv
public import Plaquette.SillOffset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Offset invariance and the short imaginary-time estimate for arbitrary Hubbard cells. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

open Matrix Tensor NormedSpace Net Filter Topology
open scoped Matrix.Norms.Operator ComplexConjugate
namespace Wake
variable {J : Type} [Fintype J] [DecidableEq J] {n : ℕ}
    {A : Sq J} {T : Bond n → Sq J} {θ w a : LinkField n}
    {x : Site n} {s : Finset (Bond n)}

open Metric
variable {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
    (c : Cell P I E) {k : Option ℕ} {β : ℝ}

omit [Fintype J] in
theorem real_add (A : Sq J) (T : Bond n → Sq J) (u : ℝ) (w a : LinkField n) :
    realGen (A + u • 1) T w a = realGen A T w a + u • 1 := by
  have hh : gen (A+u • 1) T w a = liftR (u • (1:Sq J)) + gen A T w a := by
    rw [gen,gen,liftR_add,add_comm (liftR A),add_assoc]
  have hm : (u • (1:Sq (J × Bool))).IsSymm := by rw [IsSymm,transpose_smul,transpose_one]
  rw [realGen,realGen,hh,dbl_add,dbl_real,liftR_one,dbl_one,symmPart_add_symm hm,add_comm]

theorem Room.move (h : Room A T) (u : ℝ) : Room (A + u • 1) T := by
  intro θ w a x s hp hd
  rw [real_add,real_add,Bank.constant_exp,Bank.constant_exp,mul_left_comm _ (Real.exp u)]
  exact mul_le_mul_of_nonneg_left (h hp hd) (Real.exp_pos u).le

theorem offset {F G : Cell P I E} {a : ℝ} {k : ℕ} (h : Bank.Offset F G a)
    (hh : Quiet F n (some k) β) : Quiet G n (some k) β := by
  have he : edgeGen G (some k) β (n:=n) = edgeGen F (some k) β :=
    funext fun _ => by simp [edgeGen,transfer,h.2.2.1]
  rw [Quiet,h.local,he]
  exact Room.move hh _

theorem elementary (hk : valid (Mode n P) k) (hβ : 0 ≤ β)
    (hh : hot (β * budget c)) : Quiet c n k β := by
  let := sector_nonempty hk
  intro θ w a x s hp hd
  exact basic (localGen_symm c k β n) (mul_nonneg hβ (budget_nonneg c)) hh
    (edgeGen_bound c k β hβ) hp hd

end Wake
end Plaquette
