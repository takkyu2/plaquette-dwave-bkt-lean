module

public import Plaquette.Phasor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The spatial reflection cone at finite Trotter order. Each atom carries
a phase and two identical real half-box operators. -/
@[expose] public section
noncomputable section
open Matrix Finset
open scoped Kronecker
namespace Plaquette
namespace Mirror
open Tensor

variable {ι : Type}
abbrev Field (ι : Type) := ℝ → CM (ι × ι)

def phase (k x : ℝ) := Complex.exp (↑(k*x) * Complex.I)

theorem phase_zero (x : ℝ) : phase 0 x = 1 := by simp [phase]
theorem phase_at_zero (k : ℝ) : phase k 0 = 1 := by simp [phase]
theorem phase_abs (k x : ℝ) : ‖phase k x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem phase_mul (k l x : ℝ) : phase k x * phase l x = phase (k+l) x := by
  simp only [phase,add_mul,Complex.ofReal_add,Complex.exp_add]

def wave (A : Sq ι) (k : ℝ) : Field ι := fun x => phase k x • liftR (A ⊗ₖ A)

theorem unphased (A : Sq ι) (x : ℝ) : wave A 0 x = liftR (A ⊗ₖ A) := by
  rw [wave,phase_zero,one_smul]

inductive Waves (ι : Type) : Field ι → Prop
  | base (A : Sq ι) (k : ℝ) : Waves ι (wave A k)
  | add {F G : Field ι} : Waves ι F → Waves ι G → Waves ι (F+G)
  | scale {F : Field ι} {a : ℝ} : 0 ≤ a → Waves ι F → Waves ι (a • F)

namespace Waves

variable {F G : Field ι}

theorem zero : Waves ι 0 := by
  simpa only [zero_smul] using (base (0 : Sq ι) 0).scale (le_refl (0:ℝ))

theorem sum {α : Type} (s : Finset α) {f : α → Field ι} (h : ∀ i ∈ s, Waves ι (f i)) :
    Waves ι (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

variable [Fintype ι]

theorem product (A B : Sq ι) (k l : ℝ) : wave A k * wave B l = wave (A*B) (k+l) := by
  funext x
  simp only [Pi.mul_apply,wave,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    phase_mul,← liftR_mul,← mul_kronecker_mul,add_comm l k]

theorem atom_mul (h : Waves ι F) (B : Sq ι) (l : ℝ) :
    Waves ι (F * wave B l) := by
  induction h with
  | base A k => rw [product]; exact base _ _
  | add _ _ hf hg => rw [add_mul]; exact hf.add hg
  | scale ha _ hf => rw [smul_mul_assoc]; exact hf.scale ha

theorem mul (hf : Waves ι F) (hg : Waves ι G) : Waves ι (F*G) := by
  induction hg with
  | base B l => exact atom_mul hf B l
  | add _ _ hu hv => rw [mul_add]; exact hu.add hv
  | scale ha _ hu => rw [mul_smul_comm]; exact hu.scale ha

omit [Fintype ι] in
theorem one [DecidableEq ι] : Waves ι 1 := by
  have he : wave (1 : Sq ι) 0 = 1 := funext fun x => by
    rw [unphased,one_kronecker_one,liftR_one,Pi.one_apply]
  rw [← he]; exact base _ _

theorem pow [DecidableEq ι] (h : Waves ι F) (n : ℕ) : Waves ι (F^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul h

end Waves
end Mirror
end Plaquette
