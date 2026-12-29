module

public import Plaquette.Tangent
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! An isolated radial saddle for the two coupled copy groups in a decorated vertex cell, uniformly for all scaled exchange strengths at least 38. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crown
open Filter Topology
variable {t w v u x y r q n γ : ℝ}

def orient (t u : ℝ) := 1/2 - 1/(1 + Real.exp (t*u))

def mass (x : ℝ) := Real.exp (-x/2) + Real.exp (x/2)

def gain (t u : ℝ) := Real.log (mass (t*u)) - t/2 * u^2

theorem mass_pos (x : ℝ) : 0 < mass x := by unfold mass; positivity

theorem log_mass (x : ℝ) : Real.log (mass x) = -x/2 + Real.log (1 + Real.exp x) := by
  have hh : mass x = Real.exp (-x/2) * (1 + Real.exp x) := by
    rw [mass,mul_add,mul_one,← Real.exp_add];ring_nf
  rw [hh,Real.log_mul (by positivity) (by positivity),Real.log_exp]

theorem large_exp (ht : 38 ≤ t) (hu : 1/4 ≤ u) :
    2*t ≤ Real.exp (t*u) ∧ 100 < Real.exp (t*u) := by
  have he := Real.pow_div_factorial_le_exp (t/4) (by positivity) 3
  norm_num [Nat.factorial] at he
  have hh : 3*t ≤ Real.exp (t*u) := by
    apply le_trans _ (Real.exp_le_exp.mpr (show t/4 ≤ t*u by nlinarith))
    have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) ht 2)
      (by positivity : 0 ≤ t)
    linarith only [he,h₁,ht]
  constructor <;> linarith

structure Saddle (t w : ℝ) : Prop where
  high : 38 ≤ t
  left : 0.49 < w
  right : w < 1/2
  fixed : orient t w = w

theorem exists_saddle (ht : 38 ≤ t) : ∃ w, Saddle t w := by
  have hi : 0.49 < orient t 0.49 := by
    rw [orient,lt_sub_comm,div_lt_iff₀ (by positivity)]
    linarith [(large_exp ht (by norm_num : (1:ℝ)/4 ≤ 0.49)).2]
  have hj : orient t (1/2) < 1/2 := sub_lt_self _ (by positivity)
  obtain ⟨w,⟨hl,hr⟩,he⟩ := intermediate_value_Icc' (f:=fun u => orient t u - u)
    (by norm_num : (0.49:ℝ) ≤ 1/2) (by apply Continuous.continuousOn;unfold orient;fun_prop (disch:=intro x;positivity))
    (show 0 ∈ Set.Icc _ _ from ⟨sub_nonpos.mpr hj.le,sub_nonneg.mpr hi.le⟩)
  change orient t w - w = 0 at he
  refine ⟨w,ht,lt_of_le_of_ne hl ?_,lt_of_le_of_ne hr ?_,sub_eq_zero.mp he⟩
  · rintro rfl;linarith
  rintro rfl;linarith

theorem deriv_orient (t u : ℝ) :
    HasDerivAt (orient t) (t*Real.exp (t*u)/(1+Real.exp (t*u))^2) u := by
  have hh := (((Real.hasDerivAt_exp (t*u)).comp u ((hasDerivAt_id' u).const_mul t)).const_add 1).inv (by change 1+ Real.exp (t*u) ≠ 0;positivity)
  convert hh.const_sub (1/2) using 1
  · ext; simp [orient,one_div]
  simp only [Function.comp_apply]; ring

theorem contraction (ht : 38 ≤ t) :
    AntitoneOn (fun u => orient t u - u/2) (Set.Ici (1/4)) := by
  have hd (u) := (deriv_orient t u).sub ((hasDerivAt_id' u).div_const 2)
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
    (fun u _ => (hd u).continuousAt.continuousWithinAt)
    (fun u _ => (hd u).hasDerivWithinAt) ?_
  intro u hu
  have hh := (large_exp ht (show 1/4 ≤ u from interior_subset hu)).1
  rw [sub_nonpos,div_le_iff₀ (by positivity)]
  nlinarith [Real.exp_pos (t*u)]

theorem Saddle.unique (h : Saddle t w) (g : Saddle t v) : w = v := by
  have hw : w ∈ Set.Ici (1/4:ℝ) := by rw [Set.mem_Ici];linarith [h.left]
  have hv : v ∈ Set.Ici (1/4:ℝ) := by rw [Set.mem_Ici];linarith [g.left]
  rcases le_total w v with h'|h'
  · linarith [contraction h.high hw hv h',g.fixed,h.fixed]
  linarith [contraction h.high hv hw h',g.fixed,h.fixed]

end Crown
end Plaquette
