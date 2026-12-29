module

public import Plaquette.Beam
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Solve the first commutator equation on each physical edge.
Range in the joint Hamiltonian fixes the inverse on the zero eigenspace. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
theorem in_range_zero {A X : Sq κ} (ha : A.IsSymm) (hx : A * X = 0)
    (hr : ∃ Y, A * Y = X) : X = 0 := by
  obtain ⟨Y,hy⟩ := hr
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  rw [conjTranspose_eq_transpose_of_trivial]
  conv_lhs => lhs; rw [← hy,transpose_mul,ha.eq]
  rw [Matrix.mul_assoc,hx,mul_zero]

omit [DecidableEq κ] in
theorem vanish_range {A X B : Sq κ} (ha : A.IsSymm) (hr : ∃ Y, A * Y = X)
    (he : Commute A B) (hb : B * (A * X) = 0) : B * X = 0 := by
  refine in_range_zero ha ?_ ?_
  · rw [← Matrix.mul_assoc,he.eq,Matrix.mul_assoc,hb]
  · obtain ⟨Y,rfl⟩ := hr
    exact ⟨B * Y,by rw [← Matrix.mul_assoc,he.eq,Matrix.mul_assoc]⟩

omit [DecidableEq κ] in
theorem commute_range {A X B : Sq κ} (ha : A.IsSymm) (hr : ∃ Y, A * Y = X)
    (he : Commute A B) (hb : Commute (A * X) B) : Commute X B := by
  apply sub_eq_zero.mp
  refine in_range_zero ha ?_ ?_
  · rw [Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,he.eq,Matrix.mul_assoc B,hb.eq,sub_self]
  · obtain ⟨Y,rfl⟩ := hr
    exact ⟨Y * B - B * Y,by rw [Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,he.eq,
      Matrix.mul_assoc B]⟩

theorem sent_inverse (p q : Bool) (i : Labels) :
    joint exactH (green exactSym (sent p q i)) = sent p q i :=
  (sent_band _ _ _).solve (by norm_num [edgeGap])

theorem sent_inverse₂ (X : Two) :
    joint exactH (green exactSym (green exactSym X)) = green exactSym X := by
  apply fourier_inj exactSym
  ext i j
  rw [fourier_joint,fourier_green,fourier_green]
  by_cases he : omega exactSym i j = 0
  · simp [he]
  · exact mul_div_cancel₀ _ he

variable (L R : Rep κ) (p q : Bool)

def mixer := ∑ i, column L R i (green exactSym (sent p q i))

def fromPair (B : Sq Labels) : Sq κ := ∑ i, ∑ j, B i j • axes L R i j
def reward := fromPair L R (bondGain p q)

theorem pairH_sym : (pairH L R).IsSymm := L.H_sym.add R.H_sym

variable {L R} (h : Apart L R)
include h

theorem mixer_bed : mixer L R p q * bed L R = mixer L R p q := by
  simp only [mixer,Matrix.sum_mul,column_bed _ h]

theorem mixer_eq : pairH L R * mixer L R p q = beam L R p q * bed L R := by
  rw [mixer,Matrix.mul_sum,beam_columns p q h]
  exact sum_congr rfl fun i _ => by rw [column_inter i h,sent_inverse]

theorem mixer_range : ∃ Y, pairH L R * Y = mixer L R p q := by
  refine ⟨∑ i, column L R i (green exactSym (green exactSym (sent p q i))),?_⟩
  rw [mixer,Matrix.mul_sum]
  exact sum_congr rfl fun i _ => by rw [column_inter i h,sent_inverse₂]

theorem combine_gram (U V : Labels → Two) :
    (∑ i, column L R i (U i))ᵀ * (∑ j, column L R j (V j)) =
      fromPair L R (Matrix.of fun i j => br (U i) (V j)) := by
  rw [transpose_sum,Matrix.sum_mul,fromPair]
  apply sum_congr rfl
  intro i _
  simp only [Matrix.mul_sum,of_apply]
  exact sum_congr rfl fun j _ => column_gram i j h (U i) (V j)

theorem mixer_reward :
    bed L R * beam L R p q * mixer L R p q = reward L R p q := by
  have he : bed L R * beam L R p q = (∑ i, column L R i (sent p q i))ᵀ := by
    rw [← beam_columns p q h,transpose_mul,(bed_proj h).symm.eq,(beam_sym _ _ h).eq]
  rw [he]
  exact combine_gram h (sent p q) (fun i => green exactSym (sent p q i))

end Lattice
end Plaquette
