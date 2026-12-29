module

public import Plaquette.MolGround
public import Plaquette.Exchange
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Sharp interval estimates in the spin conventions used by the lattice. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Tensor Matrix

open Seven.Prism (weave clean_of baseline centers value_range exact_table
  exchange_matrix offsetCost emit)
variable {l : Levels} {U d : ℝ}

abbrev rates (l : Levels) := l.data.rates
def Jw (l : Levels) := (rates l).Jw
def Zw (l : Levels) := (rates l).Zw
def offset (l : Levels) := offsetCost (clean_of l.data.u) (sUnit l) (bUnit l)
def kets (l : Levels) (o : Bool) (i : Labels) := emit (sUnit l) (bUnit l) o i.1 i.2

def matrix (l : Levels) (o : Bool) :=
  Local.spinLink (offset l o) (Jw l o) (Zw l o) 0

theorem matrix_eq (l : Levels) (o : Bool) (i j : Labels) :
    matrix l o i j = Seven.Prism.stateMatrix (rates l) (offset l o) o i.1 i.2 j.1 j.2 := by
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [matrix,Local.spinLink,Local.sz,Local.count,Local.transverse,Local.sp,
      Seven.Prism.stateMatrix,Seven.Prism.ε,Jw,Zw] <;> ring

theorem K_eq (h : Matches l U d) (o : Bool) (i j : Labels) :
    matrix l o i j = -resol (sym l U d) (kets l o i) (kets l o j) := by
  rw [matrix_eq,← h.first,← h.second]
  exact (exchange_matrix l.data.u l.data.xy l.data.zz o i.1 i.2 j.1 j.2).symm

theorem Matches.kets_high (h : Matches l U d) (o : Bool) (i : Labels) :
    Above (sym l U d) (kets l o i) 0.0232 := by
  rw [← h.first,← h.second]
  exact Seven.Prism.high l.data.u o i.1 i.2

theorem trio_cost (A : Bool → Bool → Bool → Bool → ℝ) (o a : Bool)
    (h : ∀ k, |Seven.Prism.trio A k - centers o k| ≤ 0.76) :
    |A false a false a| ≤ 45 := by
  have d := abs_le.mp (h 0)
  have e := abs_le.mp (h 1)
  cases o <;> cases a <;> norm_num [centers,Seven.Prism.trio] at d e <;>
    rw [abs_le] <;> constructor <;> linarith only [d.1,d.2,e.1,e.2]

theorem scalar_cost (l : Levels) (o a : Bool) :
    |baseline (clean_of l.data.u) (sUnit l) (bUnit l) o a| ≤ 45 := by
  exact trio_cost (weave (clean_of l.data.u) (sUnit l) (bUnit l) o) o a
    (value_range l.data.u l.box o)

theorem offset_cost (l : Levels) (o : Bool) : |offset l o| ≤ 45 := by
  rw [offset,offsetCost,abs_le]
  have he := abs_le.mp (scalar_cost l o false)
  have hf := abs_le.mp (scalar_cost l o true)
  constructor <;> linarith only [he.1,he.2,hf.1,hf.2]

theorem channel_cost (l : Levels) (o : Bool) : |Jw l o| ≤ 80 ∧ |Zw l o| ≤ 100 := by
  let q := rates l
  have d := q.pair
  have v := q.length
  have e := q.stagger
  have a := q.scale
  change |q.Jw o| ≤ 80 ∧ |q.Zw o| ≤ 100
  cases o <;> simp only [Seven.Prism.Couplings.Jw,Seven.Prism.Couplings.Zw,
    Bool.false_eq_true,ite_false,ite_true,abs_le] <;>
    refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> nlinarith [d.1,d.2,v.1,v.2,e.1,e.2,a.1,a.2]

end Mol
end Plaquette
