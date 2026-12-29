module

public import Plaquette.EmptyWind
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Uniformly averaging over all closed unit orientations. The arbitrary choice in the existence proof affects no coefficient. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Veil
open scoped Classical
open Harmonic Polymer Seed.Coat Filter Topology
variable {n : ℕ} {A B T U : Part n} {w : Winding} {e f : Bond n}
  {j k : Current n} {x y : Site n} {p q r a b d : ℝ}

open Height
variable {u v t : Current n} {F H : Errors n} {N : ℕ}

def tick (k : Current n) : ℝ := if Clear (stains k) ∧ closed k then 1 else 0
def point (j k : Current n) : ℝ := if stains j = stains k then tick k else 0
def pile (A : Part n) (j : Current n) := ∑ k ∈ box A 1, point j k
def share (A : Part n) (k : Current n) := tick k / pile A k

theorem point_nn (j k : Current n) : 0 ≤ point j k := by
  unfold point tick;split_ifs <;> norm_num

theorem pile_nn (A : Part n) (j : Current n) : 0 ≤ pile A j :=
  sum_nonneg fun _ _ => point_nn _ _

theorem share_nn (A : Part n) (k : Current n) : 0 ≤ share A k := by
  exact div_nonneg (by unfold tick; split <;> norm_num) (pile_nn _ _)

theorem share_info (h : share A k ≠ 0) : Clear (stains k) ∧ closed k := by
  by_contra hh; simp [share,tick,hh] at h

theorem share_period (hk : k ∈ box A 1) (h : share A k ≠ 0) : dir k = 0 := by
  apply clear_period (share_info h).1 _ (share_info h).2
  refine mem_box.mpr ⟨?_,(mem_box.mp hk).2⟩
  intro e he
  have hs := (mem_box.mp hk).2 e
  obtain ⟨z,hz⟩ := not_not.mp (mt stain_iff.mpr he)
  obtain ⟨h₁,h₂⟩ := abs_le.mp hs
  omega

theorem Arrows.stains_eq (hj : Arrows A j) : stains j = A := by
  ext e
  rw [stain_iff]
  by_cases h : e ∈ A
  · have hv := hj e
    rw [ite_eq_left h] at hv
    rcases (abs_eq (by decide : (0:ℤ) ≤ 1)).mp hv with he|he <;> simp [he,h]
  simp [h,hj.on _ h]

theorem pile_pos (ha : stains j ⊆ A) (hc : Clear (stains j)) (hj : Tame j 0 0) :
    0 < pile A j := by
  obtain ⟨k,hk,he⟩ := orient hj
  refine sum_pos' (fun _ _ => point_nn _ _) ⟨k,hk.box ha,?_⟩
  simp [point,tick,hk.stains_eq,hc,he]

theorem share_sum (A : Part n) (j : Current n) :
    (∑ k ∈ box A 1, if stains j = stains k then share A k else 0) = pile A j / pile A j := by
  conv => rhs; lhs; unfold pile
  rw [sum_div]
  refine sum_congr rfl fun k _ => ?_
  unfold point
  split
  · rename_i he
    have hh : pile A j = pile A k := by simp [pile,point,he]
    rw [hh];rfl
  rw [zero_div]

theorem share_le (A : Part n) (j : Current n) :
    (∑ k ∈ box A 1, if stains j = stains k then share A k else 0) ≤ 1 := by
  rw [share_sum]
  by_cases h : pile A j = 0
  · simp [h]
  rw [div_self h]


end Veil
end Plaquette
