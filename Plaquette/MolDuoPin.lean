module

public import Plaquette.MolDuoSeat
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Exact two-square columns at every level crossing in the rectangle. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {J : Type} [Fintype J] [DecidableEq J]
open scoped Kronecker

variable {l : Levels} {d U : ℝ}

variable {M : Tag J → Rep κ} {i j : Tag J} {A B : Op Orb} {X Y : Sq κ}

namespace Duo
variable {L R D F : Rep κ} {v w : Labels} {g β b γ : ℝ}

theorem two_induction {P : Two → Prop}
    (hs : ∀ f : Fock Orb → Two, (∀ i, P (f i)) → P (∑ i, f i))
    (hc : ∀ x y, P (vecMulVec x y)) (X : Two) : P X := by
  have he : ∑ k, vecMulVec (X.col k) (Pi.single k 1) = X := by
    ext i j
    simp [Matrix.sum_apply,vecMulVec_apply,Pi.single_apply]
  rw [← he]
  exact hs _ fun _ => hc _ _

variable (l)
theorem entry_decomp (a : Bool) (x : Vec) :
    (∑ k, x k • entry l a (Pi.single k 1)) = entry l a x := by
  ext i j
  simp [Matrix.sum_apply,entry,vecMulVec_apply,Pi.single_apply]

theorem entry_add (a : Bool) (x y : Vec) : entry l a (x+y) = entry l a x + entry l a y := add_vecMulVec ..

theorem entry_scale (a : Bool) (u : ℝ) (x : Vec) : entry l a (u • x) = u • entry l a x :=
  smul_vecMulVec ..


variable (L R : Rep κ) (v w : Labels)

def pin : Two →ₗ[ℝ] Sq κ where
  toFun X := ∑ k, L.atSite (entry l v.1 (X.col k)) * R.atSite (entry l v.2 (Pi.single k 1))
  map_add' X Y := by
    have he (k) : (X+Y).col k = X.col k + Y.col k := rfl
    simp only [he,entry_add,map_add,Matrix.add_mul,sum_add_distrib]
  map_smul' r X := by
    have he (k) : (r • X).col k = r • X.col k := rfl
    simp only [he,entry_scale,map_smul,Matrix.smul_mul,RingHom.id_apply,smul_sum]

def row2 := L.atSite (peg l v.1 w.1) * R.atSite (peg l v.2 w.2)
theorem pin_pure (x y : Vec) :
    pin l L R v (vecMulVec x y) = L.atSite (entry l v.1 x) * R.atSite (entry l v.2 y) := by
  have he (k) : (vecMulVec x y).col k = y k • x := by
    ext i
    exact mul_comm (x i) (y k)
  change ∑ k, L.atSite (entry l v.1 ((vecMulVec x y).col k)) *
    R.atSite (entry l v.2 (Pi.single k 1)) = _
  conv_rhs => rw [← entry_decomp l v.2 y,map_sum,Matrix.mul_sum]
  simp only [he,entry_scale,map_smul,Matrix.smul_mul,Matrix.mul_smul]

theorem bed2_eq : bed2 L R l = ∑ v, row2 l L R v v := by
  rw [bed2,low_peg,map_sum,map_sum,Matrix.sum_mul,Fintype.sum_prod_type]
  simp only [row2,Matrix.mul_sum]

variable {L R} (h : Apart L R)
include h

theorem pin_bed (X : Two) : pin l L R v X * bed2 L R l = pin l L R v X := by
  induction X using two_induction with
  | hs f ih => rw [map_sum,Matrix.sum_mul]; exact sum_congr rfl fun i _ => ih i
  | hc x y =>
    rw [pin_pure,bed2,Matrix.mul_assoc,← Matrix.mul_assoc _ (L.atSite _),
      (h.left (low_pass l) _).symm.eq,Matrix.mul_assoc (L.atSite _) (R.atSite _),
      ← map_mul,entry_pass,← Matrix.mul_assoc,← map_mul,entry_pass]

theorem pin_gram (X Y : Two) :
    (pin l L R v X)ᵀ * pin l L R w Y = br X Y • row2 l L R v w := by
  induction X using two_induction with
  | hs f ih =>
    rw [map_sum,transpose_sum,Matrix.sum_mul,br_sum,sum_smul]
    exact sum_congr rfl fun i _ => ih i
  | hc x y =>
    induction Y using two_induction with
    | hs f ih =>
      rw [map_sum,Matrix.mul_sum,sum_br,sum_smul]
      exact sum_congr rfl fun i _ => ih i
    | hc z t =>
      rw [pin_pure,pin_pure,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc _ (L.atSite _),
        ← L.tr,← map_mul,entry_sq,map_smul,Matrix.smul_mul,Matrix.mul_smul,
        ← R.tr,← Matrix.mul_assoc,(h.left (peg_even l _ _) _).symm.eq,Matrix.mul_assoc,
        ← map_mul,entry_sq,map_smul,Matrix.mul_smul,smul_smul,br_tensor,row2]

theorem pin_inter (X : Two) :
    sum2 L R l U d * pin l L R v X = pin l L R v (joint (base l U d) X) := by
  induction X using two_induction with
  | hs f ih =>
    rw [joint_sum,map_sum,map_sum,Matrix.mul_sum]
    exact sum_congr rfl fun i _ => ih i
  | hc x y =>
    rw [joint_rank,map_add,pin_pure,pin_pure,pin_pure,sum2,Matrix.add_mul,
      ← Matrix.mul_assoc,← map_mul,← Matrix.mul_assoc (R.atSite _),
      (h.right (base_pass l U d) _).symm.eq,Matrix.mul_assoc (L.atSite _) (R.atSite _),← map_mul]
    simp only [entry,mul_vecMulVec]

end Duo

end Cellar
end Mol
end Plaquette
