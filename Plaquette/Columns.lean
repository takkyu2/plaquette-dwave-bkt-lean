module

public import Plaquette.SpinUnits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A column of a two-square operator with ground input. Fixing the
order of the two factors suffices also for odd-odd output states. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Lattice
open Tensor Local


theorem two_induction {P : Two → Prop}
    (hs : ∀ f : Fock Orb → Two, (∀ i, P (f i)) → P (∑ i, f i))
    (hc : ∀ x y, P (vecMulVec x y)) (X : Two) : P X := by
  have he : ∑ k, vecMulVec (X.col k) (Pi.single k 1) = X := by
    ext i j
    simp [Matrix.sum_apply,vecMulVec_apply,Pi.single_apply]
  rw [← he]
  exact hs _ fun _ => hc _ _

theorem seat_decomp (a : Bool) (x : Vec) :
    (∑ k, x k • seat a (Pi.single k 1)) = seat a x := by
  ext i j
  simp [Matrix.sum_apply,seat,vecMulVec_apply,Pi.single_apply]

theorem seat_add (a : Bool) (x y : Vec) : seat a (x+y) = seat a x + seat a y := add_vecMulVec ..

theorem seat_scale (a : Bool) (u : ℝ) (x : Vec) : seat a (u • x) = u • seat a x :=
  smul_vecMulVec ..


variable {κ : Type} [Fintype κ] [DecidableEq κ]

variable (L R : Rep κ) (v w : Labels)

def column : Two →ₗ[ℝ] Sq κ where
  toFun X := ∑ k, L.atSite (seat v.1 (X.col k)) * R.atSite (seat v.2 (Pi.single k 1))
  map_add' X Y := by
    have he (k) : (X+Y).col k = X.col k + Y.col k := rfl
    simp only [he,seat_add,map_add,Matrix.add_mul,sum_add_distrib]
  map_smul' r X := by
    have he (k) : (r • X).col k = r • X.col k := rfl
    simp only [he,seat_scale,map_smul,Matrix.smul_mul,RingHom.id_apply,smul_sum]

def axes := L.atSite (unit v.1 w.1) * R.atSite (unit v.2 w.2)
def bed := L.atSite sieve * R.atSite sieve
def pairH := L.atSite exactH + R.atSite exactH

theorem column_pure (x y : Vec) :
    column L R v (vecMulVec x y) = L.atSite (seat v.1 x) * R.atSite (seat v.2 y) := by
  have he (k) : (vecMulVec x y).col k = y k • x := by
    ext i
    exact mul_comm (x i) (y k)
  change ∑ k, L.atSite (seat v.1 ((vecMulVec x y).col k)) *
    R.atSite (seat v.2 (Pi.single k 1)) = _
  conv_rhs => rw [← seat_decomp v.2 y,map_sum,Matrix.mul_sum]
  simp only [he,seat_scale,map_smul,Matrix.smul_mul,Matrix.mul_smul]

theorem bed_eq : bed L R = ∑ v, axes L R v v := by
  rw [bed,sieve_eq,map_sum,map_sum,Matrix.sum_mul,Fintype.sum_prod_type]
  simp only [axes,Matrix.mul_sum]

theorem column_basis : column L R v (basis center w) = axes L R w v := by
  rw [basis,column_pure]
  rfl

variable {L R} (h : Apart L R)
include h

theorem bed_proj : Projection (bed L R) where
  symm := by
    rw [IsSymm,bed,transpose_mul,(L.proj (low_proj center)).symm.eq,
      (R.proj (low_proj center)).symm.eq]
    exact (h.left sieve_even _).symm.eq
  idem := by
    rw [bed,Matrix.mul_assoc,← Matrix.mul_assoc _ (L.atSite _),
      (h.left sieve_even sieve).symm.eq,Matrix.mul_assoc (L.atSite _) (R.atSite _),
      (R.proj (low_proj center)).idem,← Matrix.mul_assoc,(L.proj (low_proj center)).idem]

theorem column_bed (X : Two) : column L R v X * bed L R = column L R v X := by
  induction X using two_induction with
  | hs f ih => rw [map_sum,Matrix.sum_mul]; exact sum_congr rfl fun i _ => ih i
  | hc x y =>
    rw [column_pure,bed,Matrix.mul_assoc,← Matrix.mul_assoc _ (L.atSite _),
      (h.left sieve_even _).symm.eq,Matrix.mul_assoc (L.atSite _) (R.atSite _),
      ← map_mul,seat_r,← Matrix.mul_assoc,← map_mul,seat_r]

theorem column_gram (X Y : Two) :
    (column L R v X)ᵀ * column L R w Y = br X Y • axes L R v w := by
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
      rw [column_pure,column_pure,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc _ (L.atSite _),
        ← L.tr,← map_mul,seat_sq,map_smul,Matrix.smul_mul,Matrix.mul_smul,
        ← R.tr,← Matrix.mul_assoc,(h.left (unit_even _ _) _).symm.eq,Matrix.mul_assoc,
        ← map_mul,seat_sq,map_smul,Matrix.mul_smul,smul_smul,br_tensor,axes]

theorem column_inter (X : Two) :
    pairH L R * column L R v X = column L R v (joint exactH X) := by
  induction X using two_induction with
  | hs f ih =>
    rw [joint_sum,map_sum,map_sum,Matrix.mul_sum]
    exact sum_congr rfl fun i _ => ih i
  | hc x y =>
    rw [joint_rank,map_add,column_pure,column_pure,column_pure,pairH,Matrix.add_mul,
      ← Matrix.mul_assoc,← map_mul,← Matrix.mul_assoc (R.atSite _),
      (h.right H_even _).symm.eq,Matrix.mul_assoc (L.atSite _) (R.atSite _),← map_mul]
    simp only [seat,mul_vecMulVec]

end Lattice
end Plaquette
