module

public import Plaquette.Transmission
public import Plaquette.CAR
import Mathlib.Tactic.Abel

/-! Strict propagation range for a nested commutator, with no
particle-number or noninteracting reduction. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Mirror
open Tensor

section Grading

variable {ι : Type} [Fintype ι]

def anti (X Y : Sq ι) := X*Y + Y*X = 0

variable {X Y Z A : Sq ι}

theorem anti.flip (h : anti X Y) : anti Y X := by rw [anti,add_comm]; exact h

theorem anti.zero : anti (0 : Sq ι) Y := by simp [anti]

theorem anti.add (h : anti X Y) (k : anti Z Y) : anti (X+Z) Y := by
  rw [anti,add_mul,mul_add,add_add_add_comm,h,k,add_zero]

theorem anti.scale (h : anti X Y) (t : ℝ) : anti (t • X) Y := by
  rw [anti,Matrix.smul_mul,Matrix.mul_smul,← smul_add,h,smul_zero]

theorem anti.comm (h : anti X Y) (k : anti X Z) : Commute (Y*Z) X := by
  have hl := neg_eq_iff_add_eq_zero.mpr h
  have hr := neg_eq_iff_add_eq_zero.mpr k
  rw [Commute,SemiconjBy,Matrix.mul_assoc,← hr,mul_neg,← Matrix.mul_assoc,← hl,
    neg_mul,neg_neg,Matrix.mul_assoc]

theorem anti.bracket (h : anti X Y) (k : Commute A Y) : anti (bracket A X) Y := by
  have he : Y*X = -(X*Y) := (neg_eq_iff_add_eq_zero.mpr h).symm
  rw [anti,Mirror.bracket,sub_mul,mul_sub,Matrix.mul_assoc,Matrix.mul_assoc X,k.eq,
    ← Matrix.mul_assoc X,← Matrix.mul_assoc Y,← k.eq,Matrix.mul_assoc A Y,he,
    ← Matrix.mul_assoc Y X,he,mul_neg,neg_mul]
  abel

end Grading

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def quiet (X : Op ι) (o : ι → ℕ) (i : ι) :=
  anti X (create o i) ∧ anti X (create o i)ᵀ

theorem isolated {o : ι → ℕ} (ho : Function.Injective o) {i j : ι} (h : i ≠ j) :
    quiet (create o i) o j := by
  refine ⟨car_pp _ ho _ _,?_⟩
  apply anti.flip
  exact (car_mp _ ho _ _).trans (ite_eq_right (Ne.symm h))

theorem isolatedTr {o : ι → ℕ} (ho : Function.Injective o) {i j : ι} (h : i ≠ j) :
    quiet (create o i)ᵀ o j := by
  refine ⟨(car_mp _ ho _ _).trans (ite_eq_right h),?_⟩
  have he := congrArg Matrix.transpose (car_pp o ho j i)
  simpa only [anti,transpose_add,transpose_mul,transpose_zero] using he

def Inside (o : ι → ℕ) (p : ι → Prop) (A : Op ι) :=
  ∀ X, (∀ i, p i → quiet X o i) → Commute A X

namespace Inside

variable {o : ι → ℕ} {p q : ι → Prop} {A B : Op ι} {i j : ι}

theorem add (h : Inside o p A) (k : Inside o p B) : Inside o p (A+B) :=
  fun X hx => (h X hx).add_left (k X hx)

theorem mul (h : Inside o p A) (k : Inside o p B) : Inside o p (A*B) :=
  fun X hx => (h X hx).mul_left (k X hx)

theorem scale (h : Inside o p A) (a : ℝ) : Inside o p (a • A) :=
  fun X hx => (h X hx).smul_left a

theorem sub (h : Inside o p A) (k : Inside o p B) : Inside o p (A-B) :=
  fun X hx => (h X hx).sub_left (k X hx)

theorem sum {α : Type} {s : Finset α} {f : α → Op ι} (h : ∀ i ∈ s, Inside o p (f i)) :
    Inside o p (∑ i ∈ s, f i) :=
  fun X hx => Commute.sum_left _ _ _ fun i hi => h i hi X hx

theorem enlarge (h : Inside o p A) (hp : ∀ i, p i → q i) : Inside o q A :=
  fun X hx => h X fun i hi => hx i (hp i hi)

theorem hopping (hi : p i) (hj : p j) : Inside o p (hop o i j) :=
  fun _ hx => (hx i hi).1.comm (hx j hj).2

theorem occ (hi : p i) : Inside o p (number i) := by
  rw [← occupancy o]; exact hopping hi hi

theorem outside (h : Inside o p A) (ho : Function.Injective o) (hn : ¬ p i) :
    Commute A (create o i) ∧ Commute A (create o i)ᵀ :=
  ⟨h _ fun _ hj => isolated ho (fun he => hn (he.symm ▸ hj)),
   h _ fun _ hj => isolatedTr ho (fun he => hn (he.symm ▸ hj))⟩

end Inside
end Mirror
end Plaquette
