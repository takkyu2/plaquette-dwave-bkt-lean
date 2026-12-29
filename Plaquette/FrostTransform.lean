module

public import Plaquette.FrostTag
public import Plaquette.TideUniform
public import Plaquette.TideRescale
import Mathlib.Tactic.Ring

/-! The same source on eigenmode labels and on pairs of bins. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mol.Dimer.Fold.Frost
open Matrix Tensor Plaquette.Lattice Surface Crystal Mirror Surface.Bins Mol.Optic
open scoped Plaquette.Seven Kronecker Matrix.Norms.L2Operator
set_option synthInstance.maxSize 4096
variable {n d R K N m : ℕ} {g β δ : ℝ} {X ι κ : Type}
    [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

open Crystal.Canopy (value Part)
def plain (K : ℕ) (b q : Bool) := Rose.dye b (Tide.amplitude * sign b q / K)
def palette (l : Levels) (δ : ℝ) (K m : ℕ) := Rose.tint (Tide.attenuate (probe l δ K m))
def expanded (l : Levels) (δ : ℝ) (K m : ℕ) (b : Bool) (p : Expanded K m) :=
  plain K b p.2.1 * (mass l δ p.2.2.2.1 p.2.2.2.2 : ℂ)

theorem palette_eq (l : Levels) (δ : ℝ) (b : Bool) (p : Panel K m) :
    palette l δ K m b p = plain K b p.2.1 * (mult l δ p.2.2.2 : ℂ) := by
  cases b <;> simp [palette,Rose.tint,Tide.attenuate,probe,plain,Rose.dye] <;> ring

theorem separate_value {T : Type} [Fintype T] {c : Bool → T → ℂ}
    (v : Part → ℝ) (f : Canopy.Field Part n d) (x : Grid n d) (t : T) (q : Bool) (r : ℝ)
    (h : ∀ b, c b t = plain K b q * (r:ℂ)) :
    value v f c (x,t) = value v f (plain K) (x,q) * (r:ℂ) := by
  simp only [value,Canopy.mask,h,Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  ring

omit [DecidableEq κ] in
theorem trace_modes {y : Duo κ (Tick N m) → Sq κ} (hy : Tide.Test y) (l : Levels)
    (δ : ℝ) (u : Fin N) (A : Bool → Sq κ) (p : ℂ) :
    ∑ a : Fin m, p * (mult l δ a : ℂ) * Tide.evalPair y (tag u (vec l δ a) A) =
    ∑ i, ∑ j, p * (mass l δ i j : ℂ) * Tide.evalPair y (single u i j A) := by
  have he := congrArg (fun B : Sq κ => (B.trace : ℂ)) (from_modes hy l δ u A id)
  simp only [id_eq,Function.comp_id,Matrix.trace_sum,trace_smul,smul_eq_mul,Complex.ofReal_sum,
    Complex.ofReal_mul] at he
  simp only [Tide.evalPair,mul_assoc,← Finset.mul_sum]
  exact congrArg (p * ·) he

end Mol.Dimer.Fold.Frost
end Plaquette
