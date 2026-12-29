module

public import Plaquette.FerryShape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! An absolute box bound for the newly marked bond, including the original unmarked Gaussian. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Ferry
open scoped Classical
open Filter Topology Polymer Harmonic Seed.Coat Coarse.Choices
variable {n N d m : ℕ} {e f : Bond n} {c : ℤ} {A B : Part n}
  {u v : Current n} {F H : Errors n} {a δ r ε : ℝ} {x y z : Site n} {w w₀ : Winding}

def spare (a : ℝ) := fee (Theta.target a - rate a)

theorem extra (ha : Big a) : 0 < Theta.target a - rate a := by
  have h := Theta.Width.low_pos ha
  unfold rate Seed.Circuit.decay Theta.rate
  linarith [Theta.Width.start ha]

theorem small_sum (ha : Big a) (N : ℕ) :
    ∑ k ∈ Theta.band N, |base a k| * Theta.toll (rate a) k ≤ spare a := by
  have hs := sum_shell (extra ha)
  unfold spare
  rw [← hs.tsum_eq]
  refine le_trans (sum_le_sum fun k _ => ?_) (hs.summable.sum_le_tsum _ fun _ _ => (Real.exp_pos _).le)
  refine (mul_le_mul_of_nonneg_right
    (Seed.Circuit.bell_drop ((prices ha).1.le.trans (prices ha).2.1) le_rfl k)
      (Theta.toll_pos ..).le).trans_eq ?_
  rw [Theta.toll,Theta.toll,← Real.exp_add]
  congr 1;ring

theorem spare_nn (ha : Big a) : 0 ≤ spare a :=
  (sum_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (Theta.toll_pos ..).le)).trans (small_sum ha 0)

theorem one_sum (ha : Big a) (e : Bond n) (N : ℕ) :
    ∑ v ∈ box {e} N, |base a (v e)| * bill (rate a) {e} v ≤ spare a := by
  have h := box_prod ({e}:Part n) N (fun _ k => |base a k| * Theta.toll (rate a) k)
  simp only [prod_singleton] at h
  simpa only [bill,prod_singleton] using h.trans_le (small_sum ha N)

theorem erased (hf : Seed.Coat.budget a F) (ha : Big a) (he : e ∈ A) (N : ℕ) :
    ∑ u ∈ box A N, |base a (u e) * F (A.erase e) (cut (A.erase e) u)| * bill (rate a) A u ≤
      small a ^ (A.erase e).card * spare a := by
  set B := A.erase e
  have hh : Disjoint B {e} := by simp [B]
  have hA : A = B ∪ {e} := by rw [union_singleton,insert_erase he]
  refine le_trans ?_ (mul_le_mul (hf B N) (one_sum ha e N)
    (sum_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (bill_pos ..).le))
    (pow_nonneg (small_pos ha).le _))
  rw [hA,box_sum hh,sum_mul_sum]
  refine sum_le_sum fun u hu => sum_le_sum fun v hv => ?_
  have h₁ := (mem_box.mp hu).1
  have h₂ := (mem_box.mp hv).1
  have hb : bill (rate a) (B∪{e}) (u+v) = bill (rate a) B u * bill (rate a) {e} v := by
    unfold bill
    rw [prod_union hh]
    congr 1
    · exact prod_congr rfl fun f hf => by simp [h₂ f (disjoint_left.mp hh hf)]
    exact prod_congr rfl fun f hf => by simp [h₁ f (disjoint_left.mp hh.symm hf)]
  rw [hb,(cut_pair hh h₁ h₂).1,Pi.add_apply,h₁ e (notMem_erase _ _),zero_add,abs_mul]
  exact le_of_eq (by ring)

end Ferry
end Plaquette
