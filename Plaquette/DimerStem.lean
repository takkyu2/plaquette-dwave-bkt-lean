module

public import Plaquette.OpticMark
public import Plaquette.DimerEqual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! The symmetric pair of molecular fields and the two charge components of the bare spin. -/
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

namespace ArrayData
variable (A : ArrayData κ n d)


open Time Optic
def strand (x : Grid n d) (q k b : Bool) :=
  stem (A.M (x,false)) q k b + stem (A.M (x,true)) q k b
def lever (x : Grid n d) (q : Bool) :=
  (1/4:ℝ) • ((A.net.face (x,false)).op (Crown.ladder (!q)) +
      (A.net.face (x,true)).op (Crown.ladder (!q)))

theorem strand_tr (x : Grid n d) (q k b : Bool) :
    (A.strand x q k b)ᵀ = A.strand x (!q) k b := by
  simp only [strand,transpose_add,stem_tr]
theorem strand_cost (x : Grid n d) (q k b : Bool) :
    ‖A.strand x q k b‖ ≤ 4 :=
  (plus_cap (stem_cost ..) (stem_cost ..)).trans (by norm_num)

theorem lever_sum (x : Grid n d) : ∑ q, A.lever x q = A.east x := by
  simp only [lever,east,Fabric.east,Fintype.sum_bool,Crown.ladder,Crown.flat,
    Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false,map_smul,map_add]
  module

theorem lever_tr (x : Grid n d) (q : Bool) : (A.lever x q)ᵀ = A.lever x (!q) := by
  rw [lever,transpose_smul,transpose_add,← (A.net.face _).tr,← (A.net.face _).tr]
  cases q <;> simp [Crown.ladder,Crown.down,Crown.up,lever]

theorem stamp_sum (x : Grid n d) (t : ℝ) (q : Bool) :
    ∑ i : Bool, ∑ j : Bool, stamp A.net (x,i) (x,j) t q =
      (polarity q * (8 * shape A.l t)) • A.lever x q := by
  simp only [Fintype.sum_bool,stamp,Prod.mk.injEq,Bool.false_eq_true,Bool.true_eq_false,
    true_and,ite_false,ite_true,add_zero,zero_add,onSite,lever]
  change (polarity q * (2 * shape A.l t)) • _ + (polarity q * (2 * shape A.l t)) • _ = _
  module

theorem stripe_sum (H : Sq κ) (a t b : ℝ) (x : Grid n d) (q k : Bool) :
    ∑ i : Bool, ∑ j : Bool, stripe H a t b (stem (A.M (x,i)) q k) (stem (A.M (x,j)) q k) =
      stripe H a t b (A.strand x q k) (A.strand x q k) := by
  simp only [Fintype.sum_bool,Optic.stripe,Optic.frame,Optic.two,strand,mul_add,add_mul,mul_sub,sub_mul]
  module

end ArrayData

end Dimer
end Mol
end Plaquette
