module

public import Plaquette.EstimateLink
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The tensor product of the physical two-dimensional ground spaces,
and the exact reduced inverse with that four-dimensional kernel removed. -/

@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Local
open Tensor

abbrev Labels := Bool × Bool

def state (l : Levels) (a : Bool) := if a then bUnit l else sUnit l
def basis (l : Levels) (i : Labels) := vecMulVec (state l i.1) (state l i.2)
def P (l : Levels) (X : Two) : Two := ∑ i, br (basis l i) X • basis l i

theorem norm_state (l : Levels) (a b : Bool) :
    state l a ⬝ᵥ state l b = if a = b then 1 else 0 := by
  cases a <;> cases b <;>
    simp [state,b_normal,s_normal,sb_orth,dotProduct_comm (bUnit l) (sUnit l)]

theorem norm_basis (l : Levels) (i j : Labels) :
    br (basis l i) (basis l j) = if i = j then 1 else 0 := by
  rw [basis,basis,br_tensor,norm_state,norm_state]
  obtain ⟨a,b⟩ := i
  obtain ⟨c,d⟩ := j
  cases a <;> cases b <;> cases c <;> cases d <;> simp

theorem P_basis (l : Levels) (i : Labels) : P l (basis l i) = basis l i := by
  simp [P,norm_basis,ite_smul]

theorem P_P (l : Levels) (X : Two) : P l (P l X) = P l X := by
  have he (i : Labels) : br (basis l i) (P l X) = br (basis l i) X := by
    simp [P,sum_br,smul_br,norm_basis]
  exact sum_congr rfl fun i _ => by rw [he]

theorem P_adj (l : Levels) (X Y : Two) : br (P l X) Y = br X (P l Y) := by
  rw [P,P,br_sum,sum_br]
  exact sum_congr rfl fun i _ => by rw [br_smul,smul_br,br_comm X,mul_comm]

theorem P_prod (l : Levels) (x y : Vec) :
    P l (vecMulVec x y) = vecMulVec (project l x) (project l y) := by
  rw [P,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,basis,br_tensor]
  ext a b
  simp [state,project,vecMulVec_apply]
  ring

variable {l : Levels} {U d : ℝ}

theorem Matches.basis_zero (h : Matches l U d) (i : Labels) :
    joint (base l U d) (basis l i) = 0 := by
  have he (a : Bool) : base l U d *ᵥ state l a = 0 := by
    cases a
    · exact h.s_zero
    · exact h.b_zero
  rw [basis,joint_rank,he,he]
  simp

theorem Matches.P_zero (h : Matches l U d) (X : Two) : joint (base l U d) (P l X) = 0 := by
  simp only [P,joint_sum,joint_smul,h.basis_zero,smul_zero,sum_const_zero]

theorem Matches.at_zero (h : Matches l U d) (i : Fock Orb)
    (hi : level (sym l U d) i = 0) :
    project l (mode (sym l U d) i) = mode (sym l U d) i := by
  apply (h.kernel_iff _).mp
  rw [← base,mode_eigen (sym l U d),hi,zero_smul]

theorem Matches.fourier_P (h : Matches l U d) (X : Two) (i j : Fock Orb) :
    fourier (sym l U d) (P l X) i j =
      if omega (sym l U d) i j = 0 then fourier (sym l U d) X i j else 0 := by
  split
  next e =>
    unfold omega at e
    have hi := h.nonneg i
    have hj := h.nonneg j
    rw [fourier_apply,← P_adj,P_prod,h.at_zero i (by linarith),
      h.at_zero j (by linarith),fourier_apply]
  next e =>
    have hz := fourier_joint (sym l U d) (P l X) i j
    rw [h.P_zero,fourier_apply,zero_br] at hz
    exact (mul_eq_zero.mp hz.symm).resolve_left e

theorem Matches.pair_kernel (h : Matches l U d) (X : Two) :
    joint (base l U d) X = 0 ↔ P l X = X := by
  constructor
  · intro hz
    apply fourier_inj (sym l U d)
    ext i j
    rw [h.fourier_P]
    split
    · rfl
    next he =>
      have ht := fourier_joint (sym l U d) X i j
      rw [hz,fourier_apply,zero_br] at ht
      exact ((mul_eq_zero.mp ht.symm).resolve_left he).symm
  · intro hp
    rw [← hp,h.P_zero]

def G (l : Levels) (U d : ℝ) (X : Two) := green (sym l U d) X

theorem Matches.reduced (h : Matches l U d) (X : Two) :
    joint (base l U d) (G l U d X) = X - P l X ∧
    G l U d (joint (base l U d) X) = X - P l X ∧
    P l (G l U d X) = 0 ∧ G l U d (P l X) = 0 := by
  have he (i j : Fock Orb) : fourier (sym l U d) (X - P l X) i j =
      fourier (sym l U d) X i j - fourier (sym l U d) (P l X) i j := by
    rw [fourier_apply,sub_br,← fourier_apply,← fourier_apply]
  have hz (i j : Fock Orb) : fourier (sym l U d) 0 i j = 0 := by
    rw [fourier_apply,zero_br]
  refine ⟨?_,?_,?_,?_⟩ <;> apply fourier_inj (sym l U d) <;> ext i j
  · rw [he,G,fourier_joint,fourier_green,h.fourier_P]
    split
    next e => simp [e]
    next e => rw [sub_zero,mul_div_cancel₀ _ e]
  · rw [he,G,fourier_green,fourier_joint,h.fourier_P]
    split
    next e => simp [e]
    next e => rw [sub_zero,mul_div_cancel_left₀ _ e]
  · rw [hz,G,h.fourier_P,fourier_green]
    split
    next e => rw [e,div_zero]
    · rfl
  · rw [hz,G,fourier_green,h.fourier_P]
    split
    next e => rw [e,div_zero]
    · rw [zero_div]

end Local
end Plaquette
