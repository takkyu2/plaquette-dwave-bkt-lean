module

public import Plaquette.CrownFixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Replacing an unused specified spin by its group mean costs at most twice the occupied fraction. -/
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

open Plaquette.Lattice
variable {μ : Sq κ →ₗ[ℝ] ℝ} {a b c d ε : ℝ}

variable {K X Y B U V : Double J} {s z : ℝ} {l p : ℕ}

omit [DecidableEq J] in
theorem mean_fee {f : J → ℝ} (D : Finset J) (a z : ℝ)
    (ha : |a| ≤ z) (hf : ∀ i, |f i| ≤ z) (he : ∀ i ∉ D, f i=a) :
    |∑ i, (a-f i)| ≤ D.card * (2*z) := by
  rw [← sum_subset (subset_univ D) (fun i _ hi => by rw [he i hi,sub_self])]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have hh (i : J) : |a-f i| ≤ 2*z := (abs_sub a (f i)).trans (by linarith [hf i])
  simpa using sum_le_sum (s:=D) (fun i _ => hh i)

variable [Nonempty J] {D : Finset (Tag J)}

theorem sample_move (hk : K.IsSymm) (c : Bool) (hi : (c,i) ∉ D)
    (hx : Fixed D X) (hy : Fixed D Y) (hu : Path K t X) (hv : Path K s Y)
    (hs : t+s=1) (A : Note) (hp : D.card ≤ p) :
    |(X * tag (c,i) A.ink * Y).trace - (X * group J c A.ink * Y).trace| ≤
      p*(2/pop J) * (exp K).trace := by
  let f (j : J) := (X * tag (c,j) A.ink * Y).trace
  let E := D.image Prod.snd
  have hf (j : J) : |f j| ≤ (exp K).trace := Path.bound hk
    ((hu.cat (.mark ((tag_norm _ _).trans A.norm))).cat hv) (by linarith)
  have he (j : J) (hj : j ∉ E) : f j = f i := (swap_available c hi
    (fun h => hj (mem_image.mpr ⟨(c,j),h,rfl⟩)) hx hy A.ink).symm
  have hz := exp_trace_pos hk
  have hh := mean_fee E _ _ (hf i) hf he
  have ha : (X * group J c A.ink * Y).trace = (pop J)⁻¹ * ∑ j, f j := by
    rw [group_average,Matrix.mul_smul,Matrix.smul_mul,trace_smul,smul_eq_mul,
      Finset.mul_sum,Finset.sum_mul,trace_sum]
  have hpc : (E.card:ℝ) ≤ p := Nat.cast_le.mpr (card_image_le.trans hp)
  have hpos := pop_pos J
  rw [ha]
  change |f i - (pop J)⁻¹ * ∑ j, f j| ≤ _
  have hvv : f i - (pop J)⁻¹ * ∑ j, f j = (pop J)⁻¹ * ∑ j, (f i-f j) := by
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_sub]
    rw [show (Fintype.card J:ℝ)=pop J from rfl,inv_mul_cancel_left₀ hpos.ne']
  rw [hvv,abs_mul,abs_of_pos (inv_pos.mpr hpos)]
  refine (mul_le_mul_of_nonneg_left (hh.trans
    (mul_le_mul_of_nonneg_right hpc (by positivity))) (inv_pos.mpr hpos).le).trans_eq ?_
  ring

end Crown
end Plaquette
