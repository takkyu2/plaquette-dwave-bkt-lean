module

public import Plaquette.RecoverBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! On a marked bond the two independent shifts are paid by separate weighted sums. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seed
open scoped Classical
open Matrix Finset Test Polymer Coarse
open Height hiding flat
variable {n j k : ℕ} {X Y : Label n} {o x y : Site n} {s h b p q r : ℝ}
    {I J : Flow n} {ψ φ : Face n} {m : Site n → ℤ}

namespace Coat
open Pool Coarse.Choices Harmonic Filter Topology
variable {a z t l d ε : ℝ} {i N M : ℕ} {w : Winding} {π₀ : Picture n}

variable {F H : Errors n} {G : ℤ → ℝ} {A B : Part n} {u v b c : Current n}

theorem bill_flow (d : ℝ) (hb : On A b) :
    Real.exp (d * weight (realJ b)) = bill d A b := by
  have he : weight (realJ b) = ∑ e, |(b e:ℝ)| := by
    rw [weight,Fintype.sum_prod_type,sum_comm];rfl
  rw [he,← sum_subset (subset_univ A) (by intro e _ he; simp [hb _ he]),mul_sum,
    Real.exp_sum]
  exact prod_congr rfl fun _ _ => by rw [Theta.toll,mul_comm]

theorem bill_add (hd : 0 ≤ d) (A : Part n) (u v : Current n) :
    bill d A (u+v) ≤ bill d A u * bill d A v := by
  rw [bill,bill,bill,← prod_mul_distrib]
  exact prod_cost (fun _ _ => (Theta.toll_pos ..).le) (fun _ _ => Theta.toll_add hd _ _)

def paid (a : ℝ) (F : Errors n) (G : ℤ → ℝ) (r : Tile n) :=
  |store F G r| * Real.exp (rate a * weight (realJ (load r)))

theorem paid_le (ha : Big a) (F : Errors n) (G : ℤ → ℝ) (hu : On A u) (hv : On A v) :
    paid a F G (A,u,v) ≤ |F A u| * bill (rate a) A u *
       ∏ e ∈ A, (|G (v e)| * Theta.toll (rate a) (v e)) := by
  have hh : On A (u+v) := fun x hx => by simp [hu x hx,hv x hx]
  simp only [paid,store,load,bill_flow _ hh,abs_mul,abs_prod,prod_mul_distrib]
  exact (mul_le_mul_of_nonneg_left (bill_add (prices ha).1.le A u v)
    (mul_nonneg (abs_nonneg _) (prod_nonneg (fun _ _ => abs_nonneg _)))).trans_eq
      (by unfold bill;ring)

theorem budget.paid (hf : budget a F) (ha : Big a) (A : Part n) (N i : ℕ) :
    ∑ u ∈ box A N, ∑ v ∈ box A (Theta.breadth i), Coat.paid a F (inverse a i) (A,u,v)
      ≤ small a ^ A.card * rent a ^ A.card := by
  refine le_trans (b:=(∑ u ∈ box A N, |F A u| * bill (rate a) A u) *
    ∑ v ∈ box A (Theta.breadth i), ∏ e ∈ A, |inverse a i (v e)| * Theta.toll (rate a) (v e))
      ?_ ?_
  · rw [sum_mul_sum]
    exact sum_le_sum fun u hu => sum_le_sum fun v hv =>
      paid_le ha _ _ (mem_box.mp hu).1 (mem_box.mp hv).1
  rw [box_prod _ _ (fun _ k => |inverse a i k| *Theta.toll (rate a) k),prod_const]
  exact mul_le_mul (hf _ _) (pow_le_pow_left₀ (Theta.price_nonneg ..) (inverse_bill ha i) _)
    (pow_nonneg (Theta.price_nonneg ..) _) (pow_nonneg (small_pos ha).le _)

end Coat

end Seed
end Plaquette
