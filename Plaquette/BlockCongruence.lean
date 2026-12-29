module

public import Plaquette.Forms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Strict positivity from an inexact triangular solve.
Only one triangle of A B is constrained, including one-sided pivots.
Equal indices in the ordering are allowed for disjoint blocks. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Forge

open Matrix Tensor
variable {ι : Type} [Fintype ι] {A B : Sq ι}

structure Triangular (A B : Sq ι) (w : ι → ℕ) : Prop where
  small (i j : ι) : |B i j| ≤ 2199023255552
  below (i j : ι) : w i ≤ w j → i ≠ j → B i j = 0
  diag (i : ι) : B i i = 274877906944
  pivot (i : ι) : 274877906944000 ≤ (A * B) i i
  residual (i j : ι) : w j ≤ w i → i ≠ j → |(A * B) i j| ≤ 16384

namespace Triangular
variable {w : ι → ℕ} (u : Triangular A B w) (n : Fintype.card ι ≤ 16384)
include u n

theorem partial_sum (i j : ι) (h : w j ≤ w i) :
    |(Bᵀ * (A * B)) i j - B i i * (A * B) i j| ≤
      16384 * 2199023255552 * 16384 := by
  classical
  rw [Matrix.mul_apply,← add_sum_erase _ _ (mem_univ i),transpose_apply,
    add_sub_cancel_left]
  have sz : ((univ.erase i).card : ℝ) ≤ 16384 := by
    exact_mod_cast (card_le_card (erase_subset i univ)).trans (by simpa using n)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (2199023255552 * 16384 : ℝ) ?_).trans ?_
  · intro k hk
    rw [transpose_apply,abs_mul]
    have ke := (mem_erase.mp hk).1
    rcases le_or_gt (w k) (w i) with b|b
    · rw [u.below k i b ke,abs_zero,zero_mul]
      norm_num
    · exact mul_le_mul (u.small _ _) (u.residual _ _ (h.trans b.le)
        (fun e => by rw [e] at b; exact b.not_ge h)) (abs_nonneg _) (by norm_num)
  · rw [nsmul_eq_mul,← mul_assoc]
    gcongr


theorem off (i j : ι) (h : w j ≤ w i) (e : i ≠ j) :
    |(Bᵀ * (A * B)) i j| ≤ 16385 * 2199023255552 * 16384 := by
  have t := mul_le_mul (u.small i i) (u.residual i j h e) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at t
  have q := abs_add_le ((Bᵀ * (A * B)) i j - B i i * (A * B) i j) (B i i * (A * B) i j)
  rw [sub_add_cancel] at q
  linarith only [t,q,u.partial_sum n i j h]

theorem positive (a : A.IsSymm) (x : ι → ℝ) :
    x ⬝ᵥ x ≤ (B *ᵥ x) ⬝ᵥ (A *ᵥ (B *ᵥ x)) := by
  classical
  let G := Bᵀ * (A * B)
  have gs : Gᵀ = G := by
    simp only [G,transpose_mul,transpose_transpose,a.eq,mul_assoc]
  let D := Matrix.diagonal (fun i => G i i)
  have bd (i j : ι) : |(D - G) i j| ≤ 16385 * 2199023255552 * 16384 := by
    by_cases e : i = j
    · subst j
      simp [D]
    · rw [Matrix.sub_apply,show D i j = 0 from diagonal_apply_ne _ e,zero_sub,abs_neg]
      rcases le_total (w j) (w i) with h|h
      · exact u.off n i j h e
      · rw [← gs,transpose_apply]
        exact u.off n j i h (Ne.symm e)
  have b : Bound (D-G) (16384 * (16385 * 2199023255552 * 16384)) := by
    have c : (Fintype.card ι : ℝ) ≤ 16384 := by exact_mod_cast n
    constructor <;> intro i <;>
      refine (sum_le_card_nsmul _ _ (16385 * 2199023255552 * 16384 : ℝ)
        (fun j _ => bd _ _)).trans ?_ <;>
      rw [nsmul_eq_mul,card_univ] <;> gcongr
  have q := b.quad x
  have g : x ⬝ᵥ (G *ᵥ x) = (B *ᵥ x) ⬝ᵥ (A *ᵥ (B *ᵥ x)) := by
    rw [show G = Bᵀ * (A * B) from rfl,← mulVec_mulVec,dotProduct_mulVec,
      vecMul_transpose,← mulVec_mulVec]
  rw [sub_mulVec,dotProduct_sub,g] at q
  have t : (1 + 16384 * (16385 * 2199023255552 * 16384)) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (D *ᵥ x) := by
    rw [dotProduct,Finset.mul_sum,dotProduct]
    refine sum_le_sum fun i _ => ?_
    have p := (abs_le.mp (u.partial_sum n i i le_rfl)).1
    rw [u.diag] at p
    have lower : 1 + 16384 * (16385 * 2199023255552 * 16384) ≤ G i i := by
      unfold G
      linarith only [p,u.pivot i]
    have dx : (D *ᵥ x) i = G i i * x i := by
      simp [D,mulVec,dotProduct,diagonal_apply]
    rw [dx]
    nlinarith only [mul_le_mul_of_nonneg_right lower (mul_self_nonneg (x i))]
  linarith only [q,t]

theorem nonneg (a : A.IsSymm) (x : ι → ℝ) : 0 ≤ x ⬝ᵥ (A *ᵥ x) := by
  have sur : Function.Surjective B.mulVecLin := by
    apply LinearMap.injective_iff_surjective.mp
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro v hv
    have s := u.positive n a v
    rw [mulVecLin_apply] at hv
    rw [hv,zero_dotProduct] at s
    exact dotProduct_self_eq_zero.mp (s.antisymm (quad_self _))
  obtain ⟨v,rfl⟩ := sur x
  exact (quad_self v).trans (u.positive n a v)

end Triangular

end Forge
end Plaquette
