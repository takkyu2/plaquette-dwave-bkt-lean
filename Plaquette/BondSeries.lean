module

public import Plaquette.WordDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The full electronic trace in independent directed bond variables. No positivity assumption on its coefficients. -/
@[expose] public section
noncomputable section
open Finset Filter Topology
namespace Plaquette
namespace Harmonic


open Matrix NormedSpace
open scoped Matrix.Norms.Operator
variable {J : Type} {n : ℕ}

abbrev Letter (n : ℕ) := Option (Bond n × Bool)

def degree : Letter n → Freq (Bond n)
  | none => 0
  | some (e,b) => Pi.single e (if b then 1 else -1)

variable (A : Matrix J J ℝ) (T : Bond n → Matrix J J ℝ) (B : Matrix J J ℝ)
def atom : Letter n → Matrix J J ℝ
  | none => A
  | some (e,b) => if b then T e else (T e)ᵀ

theorem degree_phase (t : LinkField n) (e : Bond n) (b : Bool) :
    phase (degree (some (e,b))) t = if b then t e else -t e := by
  unfold phase
  rw [sum_eq_single_of_mem e (mem_univ _) (fun i _ hi => by
    simp [degree,Pi.single_eq_of_ne hi])]
  cases b <;> simp [degree]

theorem atom_sum (t : LinkField n) :
    ∑ i, weighted (atom A T) degree t i = gen A T 1 t := by
  have h : phase (degree none) t = 0 := by simp [phase,degree]
  simp only [Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool,weighted,
    degree_phase,h,Complex.exp_zero,one_smul,atom,gen,Pi.one_apply,one_mul,
    ↓reduceIte,Bool.false_eq_true]

variable [Fintype J] [DecidableEq J]

def current (j : Freq (Bond n)) : ℝ := signed (atom A T) degree B j

theorem link_series [Nonempty J] :
    Laurent (linkTrace A T B 1) (fun j => current A T B j) := by
  intro t
  simpa only [atom_sum,current,linkTrace] using weighted_trace (atom A T) degree B t

end Harmonic
end Plaquette
