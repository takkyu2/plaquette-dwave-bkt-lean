module

public import Plaquette.ThetaForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Absolute convergence of shifted integer Gaussian sums even with arbitrary real phases. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Jacobi
open Tensor

variable {I : Type} [Fintype I]
def decay (k : ZV I) := Real.exp (∑ i, |(k i:ℝ)| * (-1))

def splitZ (I : Type) := Equiv.piOptionEquivProd (α:=I) (β:=fun _ => ℤ)

theorem decay_sum (I : Type) [Fintype I] : Summable (decay (I:=I)) := by
  apply Fintype.induction_empty_option (P:=fun J [Fintype J] => Summable (decay (I:=J))) _ _ _ I
  · intro I J _ e ih
    let : Fintype I := Fintype.ofEquiv J e.symm
    apply (e.arrowCongr (Equiv.refl ℤ)).summable_iff.mp
    convert ih using 1
    funext k
    rw [Function.comp_apply,decay,decay,← Equiv.sum_comp e]
    simp
  · exact (hasSum_fintype _).summable
  · intro I _ ih
    apply (splitZ I).symm.summable_iff.mp
    have h := summable_mul_of_summable_norm
      (Harmonic.sum_shell (s:=1) (by norm_num)).summable.norm ih.norm
    refine h.congr fun k => ?_
    rw [Function.comp_apply,decay,decay,Fintype.sum_option,Real.exp_add]
    rfl

def piece (u v : ℝ) :=
  Complex.exp ((↑(-Real.pi*u):ℂ) + (↑(2*Real.pi*v):ℂ)*Complex.I)

theorem piece_norm (u v : ℝ) : ‖piece u v‖ = Real.exp (-Real.pi*u) := by
  rw [piece,Complex.norm_exp]
  simp

theorem piece_add (u v t w : ℝ) : piece (u+t) (v+w) = piece u v * piece t w := by
  unfold piece
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

theorem scalar_loss {a : ℝ} (ha : 0 < a) (x t : ℝ) :
    -a*(t+x)^2 ≤ |x| + 1/a + |t| *(-1) := by
  have he := abs_sub (t+x) x
  rw [add_sub_cancel_right] at he
  have hh : |t+x| ≤ a*(t+x)^2 + 1/a := by
    field_simp
    have h := sq_nonneg (a*|t+x|-1/2)
    rw [sub_sq,mul_pow,sq_abs] at h
    linarith only [h]
  linarith

theorem major {A : Sq I} (ha : Nice A) (x : V I) :
    ∃ C : ℝ, ∀ k : ZV I, Real.exp (-Real.pi*q A (z k+x)) ≤ C*decay k := by
  obtain ⟨r,hr,h⟩ := ha.bound
  refine ⟨Real.exp (∑ i, (|x i|+1/(Real.pi*r))),fun k => ?_⟩
  rw [decay,← Real.exp_add,Real.exp_le_exp,← sum_add_distrib]
  have he := mul_le_mul_of_nonneg_left (h (z k+x)) Real.pi_pos.le
  refine le_trans (b:= -(Real.pi*r)*((z k+x) ⬝ᵥ (z k+x))) (by linarith only [he]) ?_
  rw [dotProduct,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  simp only [Pi.add_apply,z,← sq]
  exact scalar_loss (mul_pos Real.pi_pos hr) _ _

theorem gaussian_sum {A : Sq I} (ha : Nice A) (x : V I) (f : ZV I → ℝ) :
    Summable fun k : ZV I => piece (q A (z k+x)) (f k) := by
  obtain ⟨C,h⟩ := major ha x
  exact Summable.of_norm_bounded ((decay_sum I).mul_left C) (fun k => (piece_norm ..).trans_le (h k))

def wave (A : Sq I) (x y : V I) (k : ZV I) :=
  piece (q A (z k+x)) ((z k+x) ⬝ᵥ y)
def dual (B : Sq I) (x y : V I) (m : ZV I) :=
  piece (q B (z m-y)) (z m ⬝ᵥ x)

theorem wave_sum {A : Sq I} (ha : Nice A) (x y : V I) : Summable (wave A x y) :=
  gaussian_sum ha x (fun k => (z k+x) ⬝ᵥ y)

theorem dual_sum {B : Sq I} (hb : Nice B) (x y : V I) : Summable (dual B x y) := by
  unfold dual
  simpa only [sub_eq_add_neg] using gaussian_sum hb (-y) (fun m => z m ⬝ᵥ x)

end Jacobi
end Plaquette
