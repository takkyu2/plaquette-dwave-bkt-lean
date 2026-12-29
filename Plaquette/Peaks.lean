module

public import Plaquette.Peierls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! The top eigenvalue and Schur's bound for symmetric correlation matrices. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace PairScale
open Filter Topology Matrix
set_option synthInstance.maxSize 4096
variable {n k : ℕ} {a t : ℝ}

def Peak {J : Type} [Fintype J] (A : Matrix J J ℝ) (r : ℝ) :=
  (∃ v, v ⬝ᵥ v = 1 ∧ A *ᵥ v = r • v) ∧
  ∀ v, v ⬝ᵥ (A *ᵥ v) ≤ r * (v ⬝ᵥ v)

open Tensor Plaquette.Lattice
variable {J : Type} [Fintype J] {A : Matrix J J ℝ}

theorem peak_exists [Nonempty J] [DecidableEq J] (h : A.IsSymm) : ∃ r, Peak A r := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (level h) univ_nonempty
  exact ⟨level h i,⟨mode h i,mode_norm h i,mode_eigen h i⟩,
    diagonal_cap h (fun j => hi j (mem_univ _))⟩

theorem Peak.lower [Nonempty J] (h : Peak A t) (hl : ∀ i, a ≤ ∑ j, A i j) : a ≤ t := by
  have hv := h.2 (fun _ => 1)
  have hm := sum_le_sum (s:=univ) (fun i _ => hl i)
  simp only [mulVec,dotProduct,mul_one,one_mul,sum_const,card_univ,nsmul_eq_mul] at hv hm
  exact le_of_mul_le_mul_left (hm.trans (hv.trans_eq (mul_comm ..)))
    (by exact_mod_cast (Fintype.card_pos (α:=J)))

theorem schur (hs : A.IsSymm) (hu : ∀ i, ∑ j, |A i j| ≤ a) (v : J → ℝ) :
    |v ⬝ᵥ (A *ᵥ v)| ≤ a * (v ⬝ᵥ v) := by
  let W := fun i j => |A i j| * (v i)^2
  have hw : ∑ i, ∑ j, W i j ≤ a * (v ⬝ᵥ v) := by
    simp only [W,← Finset.sum_mul,dotProduct,Finset.mul_sum]
    exact sum_le_sum fun i _ => by rw [← sq];exact mul_le_mul_of_nonneg_right (hu i) (sq_nonneg _)
  have hp (i j : J) : |v i * (A i j * v j)| ≤ (W i j + W j i)/2 := by
    have he : A j i = A i j := congrFun (congrFun hs.eq i) j
    simp only [W,he,abs_mul]
    have hx := mul_nonneg (abs_nonneg (A i j)) (sq_nonneg (|v i|-|v j|))
    rw [sub_sq,sq_abs,sq_abs] at hx
    linarith
  simp only [dotProduct,mulVec,Finset.mul_sum] at *
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun j _ => hp i j)).trans ?_
  simp only [← Finset.sum_div,sum_add_distrib]
  rw [sum_comm (f:=fun i j => W j i)]
  linarith

theorem Peak.upper (h : Peak A t) (hs : A.IsSymm) (hu : ∀ i, ∑ j, |A i j| ≤ a) : |t| ≤ a := by
  obtain ⟨v,hv,he⟩ := h.1
  have hh := schur hs hu v
  rwa [he,dotProduct_smul,hv,smul_eq_mul,mul_one,mul_one] at hh

end PairScale
end Plaquette
