module

public import Plaquette.SlopeNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Finite orders of differentiability with uniform convergence of all lower derivatives. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Slope
open Filter Topology
set_option synthInstance.maxSize 4096
variable {X : Type} {F H : ℕ → X → ℝ → ℝ} {g h : X → ℝ → ℝ} {m : ℕ} {b : ℝ}

def Step (F : ℕ → X → ℝ → ℝ) (g : X → ℝ → ℝ)
    (A : ℕ → X → ℝ → ℝ) (a : X → ℝ → ℝ) :=
  (∀ᶠ n in atTop, ∀ x t, HasDerivAt (F n x) (A n x t) t) ∧
  (∀ x t, HasDerivAt (g x) (a x t) t)

def Jet : ℕ → (ℕ → X → ℝ → ℝ) → (X → ℝ → ℝ) → Prop
  | 0, F, g => Level F g
  | m+1, F, g => Jet m F g ∧ ∃ A a, Step F g A a ∧ Jet m A a

theorem Jet.base (hf : Jet m F g) : Level F g := by
  induction m with
  | zero => exact hf
  | succ n ih => exact ih hf.1

theorem constant (m : ℕ) (b : ℝ) : Jet m (fun _ _ _ => b) (fun _ _ => b) (X:=X) := by
  induction m generalizing b with
  | zero =>
    refine ⟨⟨|b|+1,by positivity,fun _ _ => le_add_of_nonneg_right zero_le_one⟩,?_⟩
    intro ε hε
    exact Eventually.of_forall fun _ _ _ => by simpa using hε.le
  | succ n ih =>
    refine ⟨ih b,_,_,⟨Eventually.of_forall fun _ _ _ => ?_,fun _ _ => ?_⟩,ih 0⟩
    all_goals exact hasDerivAt_const _ _

theorem Jet.sum (hf : Jet m F g) (hh : Jet m H h) : Jet m (F+H) (g+h) := by
  induction m generalizing F H g h with
  | zero => exact hf.base.sum hh.base
  | succ n ih =>
    obtain ⟨hf,A,a,⟨hA,ha⟩,hd⟩ := hf
    obtain ⟨hh,B,d,⟨hB,hb⟩,he⟩ := hh
    refine ⟨ih hf hh,A+B,a+d,⟨?_,fun x t => (ha x t).add (hb x t)⟩,ih hd he⟩
    filter_upwards [hA,hB] with n hn hm x t
    exact (hn x t).add (hm x t)

theorem Jet.product (hf : Jet m F g) (hh : Jet m H h) : Jet m (F*H) (g*h) := by
  induction m generalizing F H g h with
  | zero => exact hf.base.product hh.base
  | succ n ih =>
    obtain ⟨hf,A,a,⟨hA,ha⟩,hd⟩ := hf
    obtain ⟨hh,B,d,⟨hB,hb⟩,he⟩ := hh
    refine ⟨ih hf hh,A*H+F*B,a*h+g*d,⟨?_,fun x t => (ha x t).mul (hb x t)⟩,
      (ih hd hh).sum (ih hf he)⟩
    filter_upwards [hA,hB] with n hn hm x t
    exact (hn x t).mul (hm x t)

end Slope
end Plaquette
