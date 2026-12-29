module

public import Plaquette.WakeTherm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The direct inter-cell budget applies at every real phase. -/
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

def step (T : Bond n → Sq J) (w a θ : LinkField n) (e : Bond n) :=
  ((w e * Complex.exp (a e) - Complex.exp (θ e)) • liftR (T e) +
   (w e * Complex.exp (-a e) - Complex.exp (-θ e)) • liftR (T e)ᵀ)

omit [Fintype J] [DecidableEq J] in
theorem change (A : Sq J) (T : Bond n → Sq J) (w a θ : LinkField n) :
    gen A T w a = gen A T 1 θ + ∑ e, step T w a θ e := by
  simp only [gen,step,sub_smul,Pi.one_apply,one_mul,add_assoc,← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun _ _ => by abel

omit [DecidableEq J] in
theorem step_bound {b : ℝ} (hb : 0 ≤ b) (hh : hot b) (hT : ∀ e, Bound (T e) (2*b))
    (h : Disc x s w a) (hp : Pure θ) :
    Bound (dbl (∑ e, step T w (θ+a) θ e)) (s.card + 1) := by
  rw [dbl_sum]
  refine (Bound.sum (b := fun e => loss x s e * (8*b)) ?_).mono ?_
  rotate_left
  · rw [← Finset.sum_mul]
    unfold hot at hh
    refine (mul_le_mul (loss_sum x s) (mul_le_mul_of_nonneg_left hh (by norm_num))
      (by positivity) (by positivity)).trans ?_
    linarith
  intro e _
  rw [step,dbl_add]
  have ht : 0 ≤ 2*b := by positivity
  refine (((hT e).dbl_norm ht _).add ((hT e).transpose.dbl_norm ht _)).mono ?_
  have h₂ := h.neg.step hp.neg e
  rw [← neg_add,Pi.neg_apply,Pi.neg_apply] at h₂
  nlinarith [mul_le_mul_of_nonneg_right (h.step hp e) hb,mul_le_mul_of_nonneg_right h₂ hb]

theorem basic [Nonempty J] (ha : A.IsSymm) {b : ℝ} (hb : 0 ≤ b) (hh : hot b)
    (hT : ∀ e, Bound (T e) (2*b)) : Room A T := by
  intro θ w a x s hp h
  have hm : (dbl (gen A T 1 θ)).IsSymm := by rw [← real_at ha hp];exact symmPart_symm _
  rw [real_at ha hp,realGen,change A T w (θ+a) θ,dbl_add,symmPart_add_symm hm]
  exact pressure_cost hm (symmPart_symm _) (step_bound hb hh hT h hp).symmPart

end Wake
end Plaquette
