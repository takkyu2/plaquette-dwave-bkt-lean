module

public import Plaquette.RoseSurface
public import Plaquette.Transit
public import Plaquette.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A real pair of operators exchanging under commutation with the seam count. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Tensor
namespace Rose
set_option synthInstance.maxSize 4096

open Matrix Filter Topology
open Phase (sn cs size)
variable {I : Type} [Fintype I] {j : I → ℝ} {A B X Y : Sq I}

def step (j : I → ℝ) (A B : Sq I) := ∀ i k, (j i - j k) * A i k = B i k

def Spin (j : I → ℝ) (A B : Sq I) := step j A B ∧ step j B A

omit [Fintype I] in
theorem step_sum {E : Type} [Fintype E] {A B : E → Sq I} (h : ∀ i, step j (A i) (B i)) :
    step j (∑ i, A i) (∑ i, B i) := by
  intro i k
  simp only [Matrix.sum_apply,Finset.mul_sum]
  exact sum_congr rfl fun a _ => h a i k

theorem step_left (h : step j A B) (hx : Shift j X 0) : step j (X*A) (X*B) := by
  intro i k
  rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
  refine sum_congr rfl fun m _ => ?_
  by_cases he : X i m = 0
  · simp [he]
  rw [sub_eq_zero.mp (hx _ _ he),mul_left_comm,h m k]

omit [Fintype I] in
theorem Spin.sum {E : Type} [Fintype E] {A B : E → Sq I} (h : ∀ i, Spin j (A i) (B i)) :
    Spin j (∑ i, A i) (∑ i, B i) :=
  ⟨step_sum fun i => (h i).1,step_sum fun i => (h i).2⟩

theorem Spin.left (h : Spin j A B) (hx : Shift j X 0) : Spin j (X*A) (X*B) :=
  ⟨step_left h.1 hx,step_left h.2 hx⟩

omit [Fintype I]

theorem Spin.leaf {c u v : ℝ} (hc : c^2 = 1) (hu : Shift j A c) (hv : v = c*u) :
    Spin j (u • A) (v • A) := by
  subst v
  constructor <;> intro i k <;> simp only [Matrix.smul_apply,smul_eq_mul] <;>
    by_cases he : A i k = 0
  · simp [he]
  · rw [hu _ _ he,mul_assoc]
  · simp [he]
  · rw [hu _ _ he]
    linear_combination u * A i k * hc

theorem Spin.pair (h : Spin j A B) : Spin j (Aᵀ - A) (-(Bᵀ + B)) := by
  constructor <;> intro i k <;>
    simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.neg_apply,Matrix.transpose_apply]
  · rw [mul_sub,h.1 i k,← h.1 k i]; ring
  · rw [mul_neg,mul_add,h.2 i k,← h.2 k i]; ring

end Rose
end Surface
end Plaquette
