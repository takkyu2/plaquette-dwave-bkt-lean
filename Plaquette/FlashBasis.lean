module

public import Plaquette.BlinkTrace
public import Plaquette.CutBound
public import Plaquette.DimerPhysical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! Orthogonal boundary probes for either molecule or the arithmetic mean, at fixed positive intercell rates. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

namespace Dimer
open Crystal Mirror
open Crystal (step)
set_option synthInstance.maxSize 4096
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n d : ℕ}


namespace Fold
open Surface
open Crystal (step)
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Surface.Bins Mol.Optic Time
variable {N m : ℕ} {β δ g : ℝ} {I J : Type}


namespace Flash
open Optic.Blink
variable (S : Solid n) (σ : Option Bool)

def root (h : Bool) := Real.sqrt (fraction S.ζ h)

theorem root_pos (h : Bool) : 0 < root S h := by
  apply Real.sqrt_pos.2
  have hs := S.off
  norm_num at hs
  cases h <;> simp only [fraction,ite_true,ite_false,Bool.false_eq_true] <;>
    linarith only [hs.1,hs.2]

theorem root_sum : root S false ^ 2 + root S true ^ 2 = 1 := by
  have hr (h : Bool) := (Real.sqrt_pos.mp (root_pos S h)).le
  rw [root,root,Real.sq_sqrt (hr false),Real.sq_sqrt (hr true)]
  norm_num [fraction]; ring

def basis (p h : Bool) : ℝ :=
  match σ with
  | none => if p = h then 1 else 0
  | some i =>
    if p then (if h then -Mol.polarity i * root S true else root S false)
    else (if h then Mol.polarity i * root S false else root S true)

theorem orthogonal (p q : Bool) :
    ∑ h, basis S σ p h * basis S σ q h = if p = q then 1 else 0 := by
  have ht := root_sum S
  rcases σ with _|i
  · cases p <;> cases q <;> simp [basis]
  cases i <;> cases p <;> cases q <;> norm_num [basis,Mol.polarity,Fintype.sum_bool] <;>
    linarith only [ht]

def mix (p i : Bool) :=
  ∑ h, (basis S σ p h * root S h / 2) * (if i then Local.polarity h else 1)

def recovery (p : Bool) : ℝ :=
  match σ with
  | none => (root S p ^ 2)⁻¹
  | some _ => if p then 0 else ((root S false*root S true)^2)⁻¹

def share (i : Bool) : ℝ :=
  match σ with
  | none => 1/2
  | some j => if i = j then 1 else 0

theorem restore (i j : Bool) :
    ∑ p, recovery S σ p * mix S σ p i * mix S σ p j =
      if i = j then share σ i else 0 := by
  have h₀ := root_pos S false
  have h₁ := root_pos S true
  rcases σ with _|q
  · cases i <;> cases j <;>
      norm_num [mix,basis,recovery,share,Local.polarity,Fintype.sum_bool] <;>
      field_simp <;> ring
  cases q <;> cases i <;> cases j <;>
    norm_num [mix,basis,recovery,share,Local.polarity,Mol.polarity,Fintype.sum_bool] <;>
    field_simp <;> ring_nf <;> simp

theorem mix_half (p i : Bool) : |mix S σ p i| ≤ 1/2 := by
  have hh := orthogonal S σ p p
  rw [Fintype.sum_bool,ite_eq_left rfl] at hh
  have hr := root_sum S
  let u := basis S σ p true
  let v := basis S σ p false
  let a := root S true
  let b := root S false
  have ht : u*u+v*v=1 := hh
  have hu : b^2+a^2=1 := hr
  cases i <;> rw [abs_le] <;> norm_num [mix,Fintype.sum_bool,Local.polarity] <;>
    constructor <;>
    linarith only [ht,hu,sq_nonneg (u-a),sq_nonneg (u+a),sq_nonneg (v-b),sq_nonneg (v+b)]

theorem mix_one (p : Bool) : ∑ i, |mix S σ p i| ≤ 1 := by
  rw [Fintype.sum_bool]
  linarith only [mix_half S σ p true,mix_half S σ p false]

end Flash
end Fold


end Dimer
end Mol
end Plaquette
