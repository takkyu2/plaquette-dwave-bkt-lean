module

public import Plaquette.BankCut
public import Plaquette.WireCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A uniform chemical offset is scalar on each chosen charge sector. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Bank
open Matrix NormedSpace Harmonic Filter Topology Tensor
open scoped Matrix.Norms.Operator
variable {ι : Type} [DecidableEq ι] [Fintype ι]
  {n j k : ℕ} {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]

variable {c d : Cell P I E} {a : ℝ} (β : ℝ) (z : LinkField n)

def Offset (c d : Cell P I E) (a : ℝ) :=
  d.U = c.U ∧ d.inner = c.inner ∧ d.outer = c.outer ∧ ∀ i, d.potential i = c.potential i - a

theorem electron (ι : Type) [DecidableEq ι] [Fintype ι] :
    ∑ i : ι, number i = diagonal (fun i : Fock ι => (i.card:ℝ)) := by
  ext i j
  by_cases he : i = j
  · subst j
    simp [number,Matrix.sum_apply]
  simp [number,Matrix.sum_apply,he]

omit [Fintype E] in
theorem Offset.onsite (h : Offset c d a) (n : ℕ) :
    (∑ x : Site n, Plaquette.onsite d x) =
      (∑ x : Site n, Plaquette.onsite c x) -
        a • diagonal (fun i : Fock (Mode n P) => (i.card:ℝ)) := by
  rw [← electron]
  simp only [Plaquette.onsite,h.1,h.2.1,h.2.2.2,siteTerm,sub_smul,
    ← add_sub_assoc,sum_sub_distrib]
  simp only [Mode,Fintype.sum_prod_type,Fintype.sum_bool,smul_sum,add_comm (number (_,_,true))]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by abel

omit [Fintype ι] in
theorem fixed_count (k : ℕ) (i : At ι k) : i.val.card = k := put_count i

omit [Fintype E] in
theorem Offset.local (h : Offset c d a) (n k : ℕ) :
    localGen d (some k) β n = localGen c (some k) β n +
      (β*a*k) • (1:RealOp P n (some k)) := by
  rw [localGen,localGen,h.onsite]
  ext i j
  by_cases he : i = j
  · subst j; simp [block,fixed_count];ring
  simp [block,he,show i.val ≠ j.val from mt Subtype.ext he]

end Bank
end Plaquette
