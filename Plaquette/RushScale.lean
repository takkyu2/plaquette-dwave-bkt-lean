module

public import Plaquette.RushWord
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Collect a translated family before summing over the finitely many orbital and link labels. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Charge
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {ι κ J : Type} [Fintype κ] [DecidableEq κ]
  {A B C D X Y W H : CM κ} {K R a b t u v : ℝ} {s : Bool} {z : ℂ}

variable [Fintype ι] [DecidableEq ι] [Fintype J] {P I E : Type} [Fintype P] [DecidableEq P]
  {n : ℕ} {f g : J → ι}

omit [Fintype ι] [DecidableEq ι] in
theorem lift_scale (x : ℝ) (Y : Op ι) : liftR (x • Y) = (x:ℂ) • liftR Y := by
  ext i j;simp

theorem Load.real {X' : CM (Fock ι)} (x : ℝ) (h : Load (basic (ι:=ι)) X' K) :
    Load basic ((x:ℂ) • X') (|x| * K) := by simpa using h.scale (x:ℂ)

omit [Fintype P] [DecidableEq P] in
theorem cover (p : P) (s : Bool) {u : Site n → Site n} (hu : Function.Injective u) :
    Function.Injective (fun x => (u x,p,s)) :=
  fun _ _ he => hu (congrArg Prod.fst he)

def localRate (U V : ℝ) := |U| * 20 + |V| * (6+6)

theorem repulsion (p : P) (U V : ℝ) :
    Load basic (∑ x : Site n, liftR (siteTerm U V x p)) (localRate U V) := by
  have hf s := cover (n:=n) p s Function.injective_id
  simp only [siteTerm,liftR_add,lift_scale,Finset.sum_add_distrib,← Finset.smul_sum,localRate]
  exact ((repulsion_load (hf false) (hf true)).real U).add
    (((number_load (hf false)).add (number_load (hf true))).real V)

theorem hop_conj (i j : ι) : (hop order i j)ᵀ = hop order j i := by
  simp [hop]

end Charge
end Plaquette
