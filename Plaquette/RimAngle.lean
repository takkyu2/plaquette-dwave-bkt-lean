module

public import Plaquette.PaintedBound
public import Plaquette.Response
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! An electron sign seam is a turn of 2π in the pair angle. The common background angle can be spread before the signs are inserted. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Odd
open scoped symmDiff

open Tensor Square Net NormedSpace
set_option synthInstance.maxSize 4096
variable {n r m q : ℕ} {l : Local.Levels} {U d g lam μ β : ℝ}
    {C : Board (Labels n r m) n}

variable {τ b γ : ℝ}

open Flux
def signField (s : Finset (Bond n)) : LinkField n := fun e => tag s e

theorem insert_sign (a : Bool) (e : Bond n) :
    Complex.exp (((↑(2*Real.pi) : ℂ) • seam a) e) = signField (rim n a) e := by
  simp only [Pi.smul_apply,smul_eq_mul,seam,signField,rim,tag,mem_filter,
    mem_univ,true_and,cross]
  split
  · simp only [Bool.false_eq_true,ite_false,Int.cast_one,mul_one,
      Complex.ofReal_mul, Complex.ofReal_ofNat,Complex.ofReal_neg,Complex.ofReal_one]
    convert Complex.exp_pi_mul_I using 2; ring
  · simp

theorem both_signs (a : Bool) (e : Bond n) :
    Complex.exp (-(((↑(2*Real.pi) : ℂ) • seam a) e)) = signField (rim n a) e := by
  rw [Complex.exp_neg,insert_sign]
  unfold signField tag
  split <;> simp

theorem sign_gen {κ : Type} (A : Sq κ) (T : Bond n → Sq κ) (a : Bool) (t : ℝ) :
    gen A T 1 ((↑(t+2*Real.pi) : ℂ) • seam a) =
    gen A T (signField (rim n a)) ((t : ℂ) • seam a) := by
  rw [Complex.ofReal_add,add_comm,add_smul]
  simp only [gen,Pi.one_apply,one_mul,Pi.add_apply,neg_add,Complex.exp_add,insert_sign,both_signs]

theorem dbl_sign {κ : Type} (A : Sq κ) (s a t : ℝ) :
    dbl (((s:ℂ)*Complex.exp (angle a t)) • liftR A +
        ((s:ℂ)*Complex.exp (-angle a t)) • liftR Aᵀ) =
      s • rotor A a t := by
  rw [dbl_add,← physical_bias,bias,smul_add,← scale_z,← scale_z]
  rfl

variable (c : Cell (Square.Orb r m) (Inside r m q) (Channel m q)) (n : ℕ) (β : ℝ) (a : Bool) (t : ℝ)
theorem marked_init (s : Finset (Bond n)) :
    dbl (gen (localGen c none β n) (edgeGen c none β) (signField s) (Flux.wire a t)) =
      (-β) • (painted c n a t).base s := by
  simp only [gen,localGen,edgeGen,dbl_add,dbl_sum,dbl_scale,dbl_real,transpose_smul,
    Board.base,Board.on,painted,home,axis,Flux.wire,signField,smul_add,smul_sum]
  refine congrArg _ (sum_congr rfl fun e _ => ?_)
  have he := dbl_sign (block none (transfer c e)) (tag s e) (weight a e) t
  rw [dbl_add] at he
  rw [← smul_add,he]

theorem rim_trace :
    (exp ((-β) • (painted c n a t).base (rim n a))).trace =
      2 * realZ c n β a (t+2*Real.pi) := by
  have h := chg_partition ((t:ℂ)*(Complex.I/2)) c none β (chart a) (signField (rim n a))
    ((t:ℂ) • seam a) (Flux.wire a t : LinkField n) (fun e _ => shift_complex a t e)
  simp only [linkTrace,liftR_one,mul_one] at h
  rw [← marked_init,← dbl_exp,dbl_trace,h,realZ,phaseZ,twistedTrace,allTrace,linkTrace,
    liftR_one,mul_one,sign_gen]

theorem plain :
    (painted c n a t).base ∅ = realH c n a t := by
  simp [Board.base,painted,Board.on,tag,realH]

end Odd
end Plaquette
