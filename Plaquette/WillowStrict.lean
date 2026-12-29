module

public import Plaquette.WillowEnergy
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The flux cannot be removed by an infinitesimal change of basis in the half box. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor
open scoped Kronecker
namespace Willow
open Cedar
set_option synthInstance.maxSize 4096

variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
    {A C D X : Sq κ} {T : ι → Sq κ} {r w : ι → ℝ} {e : ℝ}

def Obstruction (A : Sq κ) (T : ι → Sq κ) (w : ι → ℝ) :=
  ∀ X : Sq κ, A*X = X*A → (∀ i, mismatch X (T i) (w i) = 0) → False

theorem positive (hs : (lift A T r).IsSymm) (hr : ∀ i, 0 < r i) (hc : C.PosDef)
    (he : action A T r C = e • C) (ho : Obstruction A T w) {Y : Sq κ}
    (hu : source A T r w C Y e) :
    0 < 2 * br C (changeAt T r w Y) + br C (changeAt T r (w*w) C) := by
  let X := Y*C⁻¹
  have hx : X*C = Y := by
    unfold X
    rw [mul_assoc,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hc.isUnit),mul_one]
  rw [← hx] at hu ⊢
  rw [← cost hs hc he hu]
  let q (i : ι) := mismatch X (T i) (w i)
  have hn (i : ι) (_ : i ∈ univ) : 0 ≤ r i * br C (q i*C*(q i)ᵀ) :=
    mul_nonneg (hr i).le (strict hc _).1
  refine lt_of_le_of_ne (sum_nonneg hn) ?_
  intro hz
  have hm (i : ι) : mismatch X (T i) (w i) = 0 :=
    (strict hc _).2 ((mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hn).mp hz.symm i (mem_univ _))).resolve_left
      (hr i).ne')
  rw [source,flat hm,he,mul_smul_comm,add_eq_left] at hu
  exact ho X (sub_eq_zero.mp (hc.isUnit.mul_left_inj.mp (hu.trans (zero_mul C).symm))) hm

omit [Fintype ι] in
theorem two_faces (N : Sq κ) (ha : A*N = N*A)
    (hgen : ∀ S : Subalgebra ℝ (Sq κ), A ∈ S →
      (∀ i, mismatch N (T i) (w i) = 0 → T i ∈ S) → ∀ X, X ∈ S)
    (ht : ∃ i, mismatch N (T i) (w i) ≠ 0) : Obstruction A T w := by
  intro X hX hT
  have hh (i) (hi : mismatch N (T i) (w i) = 0) : T i * (X-N) = (X-N) * T i := by
    have hc := sub_eq_zero.mpr ((hT i).trans hi.symm)
    unfold mismatch at hc
    rw [mul_sub,sub_mul,← sub_eq_zero]
    convert hc using 1
    abel
  have hu : ∀ B, B*(X-N) = (X-N)*B := hgen (commutant (X-N))
    (by change A*(X-N) = (X-N)*A; rw [mul_sub,sub_mul,hX,ha]) hh
  obtain ⟨i,hi⟩ := ht
  apply hi
  have hz := hu (T i)
  rw [mul_sub,sub_mul] at hz
  have he : mismatch N (T i) (w i) = mismatch X (T i) (w i) := by
    rw [mismatch,mismatch,← sub_eq_zero]
    convert sub_eq_zero.mpr hz.symm using 1
    abel
  exact he.trans (hT i)

end Willow
end Plaquette
