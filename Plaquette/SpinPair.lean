module

public import Plaquette.Axial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Algebraic form of the projected energy. The equal-polarity edge
is used on every unordered pair within a molecule. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ] [DecidableEq κ]

def jj := J center 2 tuned
def zz := anis center 2 tuned
def ff := Local.bias center 2 tuned
def cc := constant center 2 tuned

theorem jj_range : 73.6 < jj ∧ jj < 78.6 := ⟨tuneJ.1,tuneJ.2.1⟩

theorem zz_range : 66 < zz ∧ zz < jj :=
  ⟨tuneJ.2.2.2,by unfold jj zz; linarith only [center_matches.exchange.2.2]⟩

theorem ff_range : |ff| ≤ 2.6 := by
  unfold ff Local.bias
  rw [abs_le]
  constructor <;> linarith only [center_matches.bound22.1,center_matches.bound22.2,
    center_matches.bound44.1,center_matches.bound44.2]

theorem cc_range : -23 < cc ∧ cc ≤ 0 := by
  have h := zz_range.1
  unfold zz at h
  unfold cc constant
  constructor
  · linarith only [h,tune24]
  · unfold anis at h ⊢
    linarith only [h,center_matches.bound22.1,center_matches.bound44.1]

omit [DecidableEq κ] in
def spinTerm (c j z f : ℝ) (P Q X U Y V Z W : Sq κ) :=
  (-c) • (P*Q) - z • (Z*W) + j • (X*U - Y*V) - f • (Z*Q + P*W)

set_option maxHeartbeats 800000 in
omit [DecidableEq κ] in
theorem spin_algebra (c j z f : ℝ) (l r : Bool → Bool → Sq κ) :
    (∑ a : Labels, ∑ b : Labels, (-spinLink c j z f) a b •
      (l a.1 b.1 * r a.2 b.2)) =
    spinTerm c j z f (l true true + l false false) (r true true + r false false)
      ((1/2:ℝ) • (l true false + l false true)) ((1/2:ℝ) • (r true false + r false true))
      ((1/2:ℝ) • (l true false - l false true)) ((1/2:ℝ) • (r true false - r false true))
      ((1/2:ℝ) • (l true true - l false false)) ((1/2:ℝ) • (r true true - r false false)) := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,Matrix.neg_apply,spinLink,of_apply]
  norm_num [transverse,sp,sz,count,spinTerm,Matrix.smul_mul,Matrix.mul_smul,
    mul_add,add_mul,mul_sub,sub_mul]
  module

theorem map_spin (L R : Rep κ) (p : Bool) (c j z f : ℝ) :
    fromPair L R (-spinLink c j z f) =
      spinTerm c j z f L.P R.P (L.x p) (R.x p) L.y R.y L.z R.z := by
  have he := spin_algebra c j z f (fun a b => L.atSite (unit a b))
    (fun a b => R.atSite (unit a b))
  rw [fromPair]
  unfold axes
  refine he.trans ?_
  simp only [Rep.P,both_atoms,Rep.x,Rep.y,Rep.z,rx,ry,rz,map_add,map_sub,map_smul]
  have ht (A B : Sq κ) : polarity p • A * polarity p • B = A*B := by
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,force,one_smul]
  rw [spinTerm,spinTerm,ht]

theorem reward_same (L R : Rep κ) (p : Bool) :
    reward L R p p = spinTerm cc jj zz ff L.P R.P (L.x p) (R.x p) L.y R.y L.z R.z := by
  rw [reward,gain_same,center_matches.K_spin,map_spin L R p]
  rfl

end Lattice
end Plaquette
