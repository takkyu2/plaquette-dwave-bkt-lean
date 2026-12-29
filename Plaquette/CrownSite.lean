module

public import Plaquette.PolarBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! An explicit product space for a finite collection of matrix spins. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crown
open Filter Topology
variable {t w v u x y r q n γ : ℝ}

open Matrix NormedSpace Tensor
open scoped Matrix.Norms.L2Operator
variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {A C R S Z P Q X Y : Sq κ} {f : Sq κ →ₗ[ℝ] ℝ}

variable {J : Type} [Fintype J] [DecidableEq J] {i j : J}

abbrev Leaf (J κ : Type) := Sq (J → κ)

def weave (F : J → Sq κ) : Leaf J κ := of fun a b => ∏ i, F i (a i) (b i)

omit [Fintype κ] [DecidableEq κ] [DecidableEq J] in
theorem weave_apply (F : J → Sq κ) (a b : J → κ) :
    weave F a b = ∏ i, F i (a i) (b i) := rfl

omit [Fintype κ] [DecidableEq J] in
theorem weave_one : weave (fun _ : J => (1 : Sq κ)) = 1 := by
  ext a b
  rw [weave_apply,Matrix.one_apply]
  by_cases h : a = b
  · subst b;simp
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  rw [ite_eq_right h]
  exact prod_eq_zero (mem_univ i) (by simp [hi])

omit [DecidableEq κ] in
theorem weave_mul (F G : J → Sq κ) : weave F * weave G = weave (fun i => F i * G i) := by
  ext a b
  simp only [Matrix.mul_apply,weave_apply,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i k => F i (a i) k * G i k (b i))).symm

omit [DecidableEq κ] in
theorem weave_trace (F : J → Sq κ) : (weave F).trace = ∏ i, (F i).trace := by
  simp only [trace,diag_apply,weave_apply]
  exact (Fintype.prod_sum (fun i k => F i k k)).symm

omit [Fintype κ] [DecidableEq κ] [DecidableEq J] in
theorem weave_tr (F : J → Sq κ) : (weave F)ᵀ = weave (fun i => (F i)ᵀ) := by ext; rfl

def post (i : J) (A : Sq κ) (j : J) := if i = j then A else 1

omit [Fintype κ] in
theorem post_entry (i : J) (A : Sq κ) (a b : J → κ) :
    weave (post i A) a b = A (a i) (b i) * ∏ j ∈ univ.erase i, (1:Sq κ) (a j) (b j) := by
  rw [weave_apply,← mul_prod_erase _ _ (mem_univ i)]
  simp only [post,ite_true]
  exact congrArg (A (a i) (b i) * ·) (prod_congr rfl fun j hj => by
    rw [ite_eq_right (mem_erase.mp hj).1.symm])

def atLeaf (i : J) : Sq κ →ₐ[ℝ] Leaf J κ where
  toFun A := weave (post i A)
  map_one' := by simp only [show post i (1:Sq κ) = fun _ => 1 by ext;simp [post],weave_one]
  map_mul' A B := by
    rw [weave_mul]
    congr 1
    funext j; unfold post;split <;> simp
  map_zero' := by ext; simp [post_entry]
  map_add' A B := by ext; simp [post_entry,add_mul]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
    have hh : weave (post i (1:Sq κ)) = 1 := by
      rw [show post i (1:Sq κ) = fun _ => 1 by ext;simp [post],weave_one]
    rw [← hh]
    ext; simp [post_entry,mul_assoc]

theorem atLeaf_eq (i : J) (A : Sq κ) : atLeaf i A = weave (post i A) := rfl

theorem atLeaf_tr (i : J) (A : Sq κ) : (atLeaf i A)ᵀ = atLeaf i Aᵀ := by
  rw [atLeaf_eq,weave_tr,atLeaf_eq]
  congr 1
  funext j;unfold post;split <;> simp

theorem atLeaf_far (h : i ≠ j) (A B : Sq κ) : Commute (atLeaf i A) (atLeaf j B) := by
  rw [Commute,SemiconjBy,atLeaf_eq,atLeaf_eq,weave_mul,weave_mul]
  congr 1
  funext k
  by_cases h₁ : i = k
  · subst k;simp [post,h.symm]
  simp [post,h₁]

end Crown
end Plaquette
