module

public import Plaquette.OpticTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Long free intervals on each side suppress one prescribed excited molecular projection. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open Matrix Tensor Plaquette.Lattice
open scoped Plaquette.Seven Matrix.Norms.L2Operator
namespace Optic
open Real
set_option synthInstance.maxSize 4096

open Time
open Mol.Cellar
variable {κ I E : Type} [Fintype κ] [DecidableEq κ] [DecidableEq I] [Fintype E]
variable {G : Fabric κ I E} (F : G.Transfer)

variable {g t : ℝ}

theorem weak_growth (hg : 0 ≤ g) (hi : g ≤ 1/10^120) (_ht : 0 ≤ t) (hs : t ≤ 10^23) :
    Real.exp (t*(7000*g)) ≤ 1 + 1/10^90 := by
  have he : t*(7000*g) ≤ 1/10^91 :=
    (mul_le_mul hs (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 7000))
      (by positivity) (by norm_num)).trans (by norm_num)
  refine (Real.exp_le_exp.mpr he).trans ?_
  rw [← inv_inv (Real.exp _),inv_le_iff_one_le_mul₀ (by positivity),← Real.exp_neg]
  linarith only [Real.add_one_le_exp (-(1/10^91))]

theorem strong_decay (ht : 10^18 ≤ t) : Real.exp (-t*Mol.gap) ≤ 1/10^100 := by
  rw [neg_mul,Real.exp_neg,← one_div]
  refine one_div_le_one_div_of_le (by norm_num) ?_
  have he : (10:ℝ) ≤ Real.exp 10 := by linarith only [Real.add_one_le_exp 10]
  refine (pow_le_pow_left₀ (by norm_num) he 100).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp,Mol.gap]
  norm_num
  linarith only [ht]

variable [Fintype I] [DecidableEq E] [Nonempty κ]

theorem guard (hg : 0 ≤ g) (hi : g ≤ 1/10^120) (ht : 10^18 ≤ t) (hs : t ≤ 10^23) (i : I) :
    Estimate (F.total g) t (1/10^89) (heat (F.total g) t * G.exc i) ∧
    Estimate (F.total g) t (1/10^89) (G.exc i * heat (F.total g) t) := by
  have hp : 0 ≤ t := by linarith only [ht]
  have hx : Splice (F.total g) (7000*g) t 1 (heat (F.total g) t) (heat (cut F g i) t) :=
    Splice.flow (F.total g) hp (cut_cost F hg i)
  have ha := weak_growth hg hi hp hs
  have he := (reset_cost F (hx.bound.mono (by linarith only [ha] :
      Real.exp (t*(7000*g))*1 ≤ 2))).times
      (Estimate.insert (F.total g) ((high_heat G i hp).trans (strong_decay ht)))
  have hc : Commute (heat (rest F g i) t) (G.exc i) := by
    rw [← exc_eq];exact rest_comm ..
  rw [add_zero,Matrix.mul_assoc,← Matrix.mul_assoc (G.exc i),(G.exc_proj i).idem,
    ← Matrix.mul_assoc,hc.eq,Matrix.mul_assoc,← split_heat] at he
  have hh := Estimate.insert (F.total g) (short (G.exc_proj i))
  have hz : Commute (heat (cut F g i) t) (G.exc i) :=
    (Commute.one_right _).sub_right (cut_pass F g i t)
  constructor
  · rw [← hz.eq] at he
    have h := hx.error.times hh
    rw [add_zero,Matrix.sub_mul] at h
    have hu := h.plus he
    rw [sub_add_cancel] at hu
    exact hu.mono (by linarith only [ha])
  have h := hh.times hx.error
  rw [zero_add,mul_sub] at h
  have hu := h.plus he
  rw [sub_add_cancel] at hu
  exact hu.mono (by linarith only [ha])

end Optic
end Mol
end Plaquette
