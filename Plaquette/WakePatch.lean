module

public import Plaquette.WakeTherm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! An activated component with an arbitrary real seam background. -/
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

variable [Nonempty J]

theorem complex_trace (M : CM J) :
    ‖(exp M * liftR (1:Sq J)).trace‖ ≤ (exp (symmPart (dbl M))).trace := by
  let Z := (exp M * liftR (1:Sq J)).trace
  have aux (z : ℂ) (hz : |z.re| + |z.im| = 1) :
      2*|(z * Z).re| ≤ (exp (symmPart (dbl M))).trace := by
    have hb := (Bound.one (J:=J)).dbl z
    rw [hz,one_mul] at hb
    have h := abs_insertion hb zero_le_one (dbl M)
    rw [← dbl_exp,← dbl_mul,Matrix.mul_smul,dbl_trace,trace_smul,smul_eq_mul,one_mul,
      abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
    exact h
  have hr := aux 1 (by simp)
  have hi := aux Complex.I (by simp)
  simp [Complex.mul_re] at hr hi
  exact (Complex.norm_le_abs_re_add_abs_im Z).trans (by linarith)

theorem piece_limit (hA : A.IsSymm) (hr : Room A T)
    (hp : Pure θ) (ha : ∀ e, ‖a e‖ ≤ eps n) (x : Site n) (s : Finset (Bond n))
    {d : ℕ} (hd : d ≤ s.card) :
    ‖piece A T 1 x s (θ+a)‖ ≤ 96 * (1/2 : ℝ)^d * mass x s * (allTrace A T θ).re := by
  rw [piece_eq]
  refine (diffAt_bound (linkTrace_holo A T 1 differentiable_id (differentiable_const (θ+a)))
    (by norm_num : (1:ℝ) < 4096) s (mask (outside x s))
    (M := 2 * Real.exp (s.card + 1) * (allTrace A T θ).re) ?_).trans ?_
  rotate_left
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (powers s x hd) (pos hA hp T).le
  intro w hw ho
  rw [linkTrace]
  have he := hr hp (show Disc x s w a from ⟨hw,ho,ha⟩)
  rw [partition hA hp] at he
  exact (complex_trace _).trans (he.trans_eq (by ring))

end Wake
end Plaquette
