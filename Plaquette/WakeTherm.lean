module

public import Plaquette.WakeAmp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Positive partition at a real background and its doubled pressure. -/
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

omit [Fintype J] [DecidableEq J] in
theorem herm (h : A.IsSymm) (hp : Pure θ) (T : Bond n → Sq J) :
    (gen A T 1 θ).IsHermitian := by
  simp only [IsHermitian,gen,Pi.one_apply,one_mul,conjTranspose_add,conjTranspose_sum,
    conjTranspose_smul,liftR_star,h.eq,transpose_transpose,Complex.star_def,
    ← Complex.exp_conj,map_neg,hp _,neg_neg]
  exact congrArg _ (sum_congr rfl fun _ _ => add_comm _ _)

def realGen (A : Sq J) (T : Bond n → Sq J) (w a : LinkField n) :=
  symmPart (dbl (gen A T w a))

omit [Fintype J] [DecidableEq J] in
theorem real_at (h : A.IsSymm) (hp : Pure θ) (T : Bond n → Sq J) :
    realGen A T 1 θ = dbl (gen A T 1 θ) := by
  rw [realGen,symmPart,dbl_star,(herm h hp _).eq,← add_smul,show (1/2:ℝ)+1/2=1 by norm_num,one_smul]

theorem partition (h : A.IsSymm) (hp : Pure θ) (T : Bond n → Sq J) :
    (exp (realGen A T 1 θ)).trace = 2 * (allTrace A T θ).re := by
  rw [real_at h hp,← dbl_exp,dbl_trace,allTrace,linkTrace,liftR_one,mul_one]

theorem pos [Nonempty J] (h : A.IsSymm) (hp : Pure θ) (T : Bond n → Sq J) :
    0 < (allTrace A T θ).re := by
  have hh := exp_trace_pos (symmPart_symm (dbl (gen A T 1 θ)))
  rw [← realGen,partition h hp] at hh
  linarith

def Room (A : Sq J) (T : Bond n → Sq J) : Prop :=
  ∀ {θ w a x s}, Pure θ → Disc x s w a →
    (exp (realGen A T w (θ+a))).trace ≤
      Real.exp (s.card + 1) * (exp (realGen A T 1 θ)).trace

end Wake
end Plaquette
