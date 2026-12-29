module

public import Plaquette.MolPlace
public import Plaquette.SevenExchange
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The two actual molecular states at the given five microscopic couplings. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Tensor Matrix

structure Levels where
  U : ℝ
  d : ℝ
  μ : ℝ
  t : ℝ
  α : ℝ
  box : Seven.Region U d μ t α
  data : Seven.DataAt U d μ t α

structure Matches (l : Levels) (U d : ℝ) : Prop where
  first : l.U = U
  second : l.d = d

abbrev sUnit (l : Levels) := l.data.six
abbrev bUnit (l : Levels) := l.data.eight
abbrev pairD := Seven.pairD
def m0 (l : Levels) := bUnit l ⬝ᵥ (pairD *ᵥ sUnit l)
def state (l : Levels) := Seven.Prism.low (sUnit l) (bUnit l)
def count (a : Bool) : ℝ := if a then 8 else 6
def base (l : Levels) (U d : ℝ) :=
  Seven.Prism.energy (Seven.h U d l.μ l.t l.α) l.data.E
def gap : ℝ := 0.0116
def numberOp : Op Orb := diagonal Seven.total

theorem number_sym : numberOp.IsSymm := diagonal_transpose _
theorem number_ket (l : Levels) (a : Bool) :
    numberOp *ᵥ state l a = count a • state l a :=
  (Seven.Prism.ground l.data.u a).charge

theorem s_charge (l : Levels) : numberOp *ᵥ sUnit l = (6:ℝ) • sUnit l := l.data.u.six.charge
theorem b_charge (l : Levels) : numberOp *ᵥ bUnit l = (8:ℝ) • bUnit l := l.data.u.eight.charge
theorem sym (l : Levels) (U d : ℝ) : (base l U d).IsSymm := by
  rw [IsSymm,base,Seven.Prism.energy,transpose_sub,(Seven.h_symm ..).eq,transpose_smul,transpose_one]

theorem even_s (l : Levels) : parity *ᵥ sUnit l = sUnit l :=
  Seven.Prism.even_low l.data.u false
theorem even_b (l : Levels) : parity *ᵥ bUnit l = bUnit l :=
  Seven.Prism.even_low l.data.u true
theorem sb (l : Levels) : sUnit l ⬝ᵥ bUnit l = 0 :=
  Seven.charge_orth l.data.u.six.charge l.data.u.eight.charge (by norm_num)
theorem bs (l : Levels) : bUnit l ⬝ᵥ sUnit l = 0 := (dotProduct_comm ..).trans (sb l)
theorem norm_state (l : Levels) (a b : Bool) :
    state l a ⬝ᵥ state l b = if a = b then 1 else 0 := by
  cases a <;> cases b
  · exact l.data.u.six.unit
  · exact sb _
  · exact bs _
  · exact l.data.u.eight.unit

variable {l : Levels} {U d : ℝ}
namespace Matches
variable (h : Matches l U d)
include h

theorem s_zero : base l U d *ᵥ sUnit l = 0 := by
  rw [← h.first,← h.second,base,Seven.Prism.energy,sub_mulVec,smul_mulVec,one_mulVec,
    sUnit,l.data.u.six.eigen,sub_self]
theorem b_zero : base l U d *ᵥ bUnit l = 0 := by
  rw [← h.first,← h.second,base,Seven.Prism.energy,sub_mulVec,smul_mulVec,one_mulVec,
    bUnit,l.data.u.eight.eigen,sub_self]

end Matches

theorem lower_overlap (l : Levels) : 0.24161 < m0 l := l.data.u.transition.1
theorem upper_overlap (l : Levels) : m0 l < 0.24164 := l.data.u.transition.2

end Mol
end Plaquette
