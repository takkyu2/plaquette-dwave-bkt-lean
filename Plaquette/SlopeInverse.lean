module

public import Plaquette.SlopeSteps
public import Plaquette.SlopeLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Composing a uniformly nonzero family with the reciprocal or logarithm. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Slope
open Filter Topology
set_option synthInstance.maxSize 4096
variable {X : Type} {F H : ℕ → X → ℝ → ℝ} {g h : X → ℝ → ℝ} {m : ℕ} {b : ℝ}

theorem Jet.inverse (hf : Jet m F g) (hb : 0 < b) (hg : ∀ x t, b ≤ g x t) :
    Jet m F⁻¹ g⁻¹ := by
  induction m generalizing F g with
  | zero => exact hf.base.inverse hb hg
  | succ n ih =>
    have hl := hf.base.lower hb hg
    obtain ⟨hf,A,a,⟨hA,ha⟩,hd⟩ := hf
    have hi := ih hf hg
    have hd' := (((constant n (-1)).product hd).product hi).product hi
    refine ⟨hi,_,_,⟨?_,?_⟩,hd'⟩
    · filter_upwards [hA,hl] with i hi hu x t
      have h := (hi x t).inv ((half_pos hb).trans_le (hu x t)).ne'
      simpa only [Pi.mul_apply,Pi.inv_apply,div_eq_mul_inv,pow_two,mul_inv,mul_assoc,one_mul,neg_mul] using h
    · intro x t
      have h := (ha x t).inv (hb.trans_le (hg x t)).ne'
      simpa only [Pi.mul_apply,Pi.inv_apply,div_eq_mul_inv,pow_two,mul_inv,mul_assoc,one_mul,neg_mul] using h

theorem Jet.logarithm (hf : Jet m F g) (hb : 0 < b) (hg : ∀ x t, b ≤ g x t) :
    Jet m (fun n => logOf (F n)) (logOf g) := by
  induction m with
  | zero => exact hf.base.logarithm hb hg
  | succ n ih =>
    have hl := hf.base.lower hb hg
    obtain ⟨hf,A,a,⟨hA,ha⟩,hd⟩ := hf
    refine ⟨ih hf,_,_,⟨?_,?_⟩,hd.product (hf.inverse hb hg)⟩
    · filter_upwards [hA,hl] with i hi hu x t
      unfold logOf
      simpa only [Pi.mul_apply,Pi.inv_apply,div_eq_mul_inv] using
        (hi x t).log ((half_pos hb).trans_le (hu x t)).ne'
    · intro x t
      unfold logOf
      simpa only [Pi.mul_apply,Pi.inv_apply,div_eq_mul_inv] using
        (ha x t).log (hb.trans_le (hg x t)).ne'

theorem Jet.congr (hf : Jet m F g) (hF : F =ᶠ[atTop] H) (hg : g = h) :
    Jet m H h := by
  subst h
  induction m with
  | zero =>
    refine ⟨hf.base.bound,fun ε he => ?_⟩
    filter_upwards [hf.base.close ε he,hF] with n hn h
    exact h ▸ hn
  | succ n ih =>
    obtain ⟨hf,A,a,⟨hA,ha⟩,hd⟩ := hf
    refine ⟨ih hf,A,a,⟨?_,ha⟩,hd⟩
    filter_upwards [hA,hF] with i hi h
    exact h ▸ hi

end Slope
end Plaquette
