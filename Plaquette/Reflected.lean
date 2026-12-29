module

public import Plaquette.Laminate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Strict curvature for a class of physical Hubbard systems in every
finite grand canonical box, including signed transverse hopping. -/
@[expose] public section
noncomputable section
open Matrix NormedSpace Finset
open scoped Matrix.Norms.Operator
namespace Plaquette
namespace Mirror

def equilibrium (β : ℝ) (z : ℝ → ℂ) (x : ℝ) := -β⁻¹ * Real.log (z x).re

def response (β : ℝ) (z : ℝ → ℂ) := deriv (deriv (equilibrium β z)) 0

structure StrictResponse (β : ℝ) (z : ℝ → ℂ) : Prop where
  real : ∀ x, (z x).im = 0
  pos : ∀ x, 0 < (z x).re
  periodic : ∀ x, z (x + 4*Real.pi) = z x
  lower : ∀ x, Real.cos (x/2) ≠ 1 → equilibrium β z 0 < equilibrium β z x
  finite_diff : ∀ x > 0, 2 * ((z 0).re - (z x).re) ≤ β * (z 0).re * response β z * x^2
  positive : 0 < response β z

variable {ι : Type}
open Tensor
theorem half_period (x : ℝ) : phase (1/2) (x+4*Real.pi) = phase (1/2) x := by
  rw [phase,phase,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]
  have he : Complex.exp (↑((1/2:ℝ) * (4*Real.pi)) * Complex.I) = 1 := by
    convert Complex.exp_two_pi_mul_I using 2
    push_cast
    ring
  rw [he,mul_one]

theorem link_period (A : Sq ι) (g x : ℝ) : link A g (1/2) (x + 4*Real.pi) = link A g (1/2) x := by
  simp only [link,Pi.add_apply,Pi.smul_apply,wave,← phase_star,half_period]

variable {W κ P E : Type} {d : ℕ} [Fintype W] [DecidableEq W]
  [Fintype κ] [DecidableEq κ] [Fintype P] [Fintype E]
  {s : Signs W} {o : Row d W → ℕ} {g β : ℝ}

theorem cut_period (o : Row d W → ℕ) (g x : ℝ) : cut o g (x + 4*Real.pi) = cut o g x := by
  have hz (A : Op (Row d W)) : link A g 0 (x+4*Real.pi) = link A g 0 x := by
    simp only [link,neg_zero,Pi.add_apply,Pi.smul_apply,unphased]
  simp only [cut,face,Pi.add_apply,Finset.sum_apply,link_period,hz]

omit [Fintype W] [DecidableEq W] in
theorem strength_ne (s : Signs W) (hg : 0 < g) (w : W) : strength g s w ≠ 0 :=
  mul_ne_zero hg.ne' (by intro he; simpa [he] using s.sq w)

namespace Layers
variable (a : Layers d W P E) (s : Signs W) (f : Row d W ⊕ Row d W ≃ κ)

def ham (g x : ℝ) := -(liftR (a.axis s f g) + borders f s g x)

def Z (g β x : ℝ) := (exp ((-β) • a.ham s f g x)).trace

theorem state_eq (hd : Even d) (h : ∀ i, (a.edges i).1 ≠ (a.edges i).2)
    (g β x : ℝ) :
    exp ((-β) • a.ham s f g x) =
      (port f (alternate d s)).pushC (run (a.piece s g) (cut order g) β x) := by
  rw [row_state hd,a.left_stack,a.right_stack s f h,ham,neg_smul,smul_neg,neg_neg,axis]

theorem Z_eq (hd : Even d) (h : ∀ i, (a.edges i).1 ≠ (a.edges i).2)
    (g β x : ℝ) :
    a.Z s f g β x = (run (a.piece s g) (cut order g) β x).trace := by
  rw [Z,a.state_eq s f hd h,Signed.traceC]

theorem strict_response [Nonempty W] (hd : Even d) (h : ∀ i, (a.edges i).1 ≠ (a.edges i).2)
    (hg : 0 < g) (hb : 0 < β) : StrictResponse β (a.Z s f g β) := by
  rw [show a.Z s f g β = fun x => (run (a.piece s g) (cut order g) β x).trace from
    funext (a.Z_eq s f hd h g β)]
  have ha := a.symmetric s g
  have hp := fun x => read_pos ha β x (cut_star order g x)
  have hB := cut_cone (d := d) (W := W) order hg.le
  refine ⟨?_,hp,?_,?_,?_,strict order_injective a.inside ha (strength_ne s hg) hg hb⟩
  · intro x
    have hh : (β • (twin (a.piece s g) x + cut order g x)).IsHermitian := by
      rw [IsHermitian,conjTranspose_smul,star_trivial,conjTranspose_add,twin_star ha,cut_star]
    rw [run,← Complex.conj_eq_iff_im,← Complex.star_def,← trace_conjTranspose,hh.exp.eq]
  · intro x
    simp only [run,cut_period,twin]
  · intro x hx
    have hl := drop_angle order_injective a.inside ha (strength_ne s hg) hg hb hx
    exact mul_lt_mul_of_neg_left (Real.log_lt_log (hp x) (sub_pos.mp hl)) (by simp [hb])
  · intro x hx
    obtain ⟨hu,hv⟩ := smooth (a.piece s g) hB β
    exact bend_floor (kernel_exp _ hB hb.le) hb hu hv hp hx

end Layers
end Mirror
end Plaquette
