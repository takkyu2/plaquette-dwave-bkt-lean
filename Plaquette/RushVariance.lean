module

public import Plaquette.RushFinal
public import Plaquette.RushDiagonal
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! An extensive lower bound on the electron-number variance for every real twist. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Charge
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {ι κ J : Type} [Fintype κ] [DecidableEq κ]
  {A B C D X Y W H : CM κ} {K R a b t u v : ℝ} {s : Bool} {z : ℂ}

variable [Fintype ι] [DecidableEq ι] [Fintype J] {P I E : Type} [Fintype P] [DecidableEq P]
  {n : ℕ} {f g : J → ι}

variable [Fintype I] [Fintype E] (c : Cell P I E) (β : ℝ) (w : Bond n → ℝ)

def mean (Y : CM (Fock ι)) :=
  (∑ i : Fock ι, diagonalWeight Y i * i.card) / massT Y

def var (Y : CM (Fock ι)) := spread Y (mean Y) / massT Y

theorem spread_of_tail {B : ℝ} (hp : 0 < B)
    (htail : ∀ t : ℝ, |t| ≤ Real.pi → count (Mode n P) * t^2 * ‖eval (field c β w) (tag _ t)‖ ≤
      B * massT (field c β w))
    (hN : 2 * B ≤ count (Mode n P)) (u : ℝ) :
    count (Mode n P) * massT (field c β w) ≤ 2 * B * spread (field c β w) u := by
  let t := Real.sqrt (2*B / count (Mode n P))
  have h : 0 < count (Mode n P) := by linarith
  have hs : t^2 = 2*B / count (Mode n P) := Real.sq_sqrt (by positivity)
  have ht : |t| ≤ Real.pi := by
    refine le_trans ?_ (show (1:ℝ) ≤ Real.pi by linarith [Real.pi_gt_three])
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs,hs,one_pow]
    exact (div_le_one h).mpr hN
  have hw := htail t ht
  have he : count (Mode n P) * t^2 = 2 * B := by
    rw [hs,mul_div_cancel₀ _ h.ne']
  rw [he,mul_comm 2,mul_assoc] at hw
  have hb := le_of_mul_le_mul_left hw hp
  have ha := near (field_herm c β w) u t
  have hj : massT (field c β w) ≤ t^2 * spread (field c β w) u := by linarith
  exact (mul_le_mul_of_nonneg_left hj h.le).trans_eq (by rw [← mul_assoc,he])

theorem spread_le (hN : 2 * factorT c β ≤ count (Mode n P)) (u : ℝ) :
    count (Mode n P) * massT (field c β w) ≤ 2 * factorT c β * spread (field c β w) u :=
  spread_of_tail c β w (factorT_pos ..) (fun _ => plain c β w) hN u

theorem massT_pos [Nonempty κ] (h : H.IsHermitian) : 0 < massT H := by
  have hs : (dbl H).IsSymm := by rw [IsSymm,dbl_star,h.eq]
  have hp := exp_trace_pos hs
  rw [← dbl_exp,dbl_trace] at hp
  exact lt_of_lt_of_le (pos_of_mul_pos_right hp (by norm_num)) (Complex.re_le_norm _)

theorem variance_lower (hN : 2 * factorT c β ≤ count (Mode n P)) :
    count (Mode n P) / (2 * factorT c β) ≤ var (field c β w) := by
  rw [var,div_le_div_iff₀ (mul_pos (by norm_num) (factorT_pos c β))
    (massT_pos (field_herm c β w)),mul_comm (spread ..)]
  exact spread_le c β w hN _


end Charge
end Plaquette
