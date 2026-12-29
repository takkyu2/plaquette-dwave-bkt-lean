module

public import Plaquette.Potential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr

/-! A unit source spread successively onto centered intervals. The last interval is the whole even cycle. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crystal
namespace Flow
set_option synthInstance.maxSize 4096


variable {d : ℕ}


def loc (x : Cycle d) (k i : ℕ) := x - (k:Cycle d) + i

theorem loc_inj (x : Cycle d) (k : ℕ) {i j : ℕ}
    (hi : i < 2*(d+1)) (hj : j < 2*(d+1)) :
    loc x k i = loc x k j ↔ i = j := by
  refine ⟨fun he => ?_,fun h => by rw [h]⟩
  have ht := congrArg ZMod.val (add_left_cancel he)
  rwa [ZMod.val_natCast_of_lt hi,ZMod.val_natCast_of_lt hj] at ht

theorem loc_next (x : Cycle d) (k i : ℕ) :
    loc x k i + 1 = loc x k (i+1) := by simp [loc,add_assoc]

theorem loc_shrink (x : Cycle d) (k i : ℕ) :
    loc x (k+1) (i+1) = loc x k i := by simp [loc]; abel

theorem loc_wrap (x : Cycle d) : loc x (d+1) (2*(d+1)) = loc x (d+1) 0 := by
  simp [loc,Cycle]

def count (d k : ℕ) := min (2*k+1) (2*(d+1))
def size (d k : ℕ) := (count d k : ℝ)

theorem size_pos (d k : ℕ) : 0 < size d k := by
  unfold size count; exact_mod_cast (by omega : 0 < min (2*k+1) (2*(d+1)))

theorem count_of_le {k : ℕ} (hk : k ≤ d) : count d k = 2*k+1 := by unfold count; omega
theorem count_last (d : ℕ) : count d (d+1) = 2*(d+1) := by unfold count; omega

theorem size_of_le {k : ℕ} (hk : k ≤ d) : size d k = 2*(k:ℝ)+1 := by
  rw [size,count_of_le hk]; push_cast; rfl

theorem size_last (d : ℕ) : size d (d+1) = 2*((d:ℝ)+1) := by
  rw [size,count_last]; push_cast; rfl

def launch (x : Cycle d) (k n : ℕ) (c : ℕ → ℝ) (y : Cycle d) :=
  ∑ i ∈ range n, c i * atomAt (loc x k i) y

theorem launch_pair (x : Cycle d) (k n : ℕ) (c : ℕ → ℝ) (f : Cycle d → ℝ) :
    (∑ y, launch x k n c y * f y) = ∑ i ∈ range n, c i * f (loc x k i) := by
  simp only [launch,Finset.sum_mul]
  rw [sum_comm]
  simp [atomAt]

theorem launch_at (x : Cycle d) (k n : ℕ) (c : ℕ → ℝ)
    (hn : n ≤ 2*(d+1)) {i : ℕ} (hi : i < n) :
    launch x k n c (loc x k i) = c i := by
  unfold launch
  rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
  · simp [atomAt]
  intro j hj he
  have hh := (loc_inj x k (lt_of_lt_of_le (mem_range.mp hj) hn) (lt_of_lt_of_le hi hn)).not.mpr he
  simp [atomAt,hh]

def rho (x : Cycle d) (k : ℕ) := launch x k (count d k) (fun _ => (size d k)⁻¹)

theorem rho_sum (x : Cycle d) (k : ℕ) : ∑ y, rho x k y = 1 := by
  have he := launch_pair x k (count d k) (fun _ => (size d k)⁻¹) (fun _ => 1)
  simp only [mul_one,sum_const,nsmul_eq_mul,card_range] at he
  exact he.trans (mul_inv_cancel₀ (size_pos d k).ne')

theorem rho_pos (x : Cycle d) (k : ℕ) (y : Cycle d) : 0 ≤ rho x k y := by
  have hh := size_pos d k
  unfold rho launch atomAt
  refine sum_nonneg fun _ _ => mul_nonneg (by positivity) ?_
  split <;> norm_num

theorem rho_cap (x : Cycle d) (k : ℕ) (y : Cycle d) : rho x k y ≤ (size d k)⁻¹ := by
  by_cases h : ∃ i, i < count d k ∧ loc x k i = y
  · obtain ⟨i,hi,rfl⟩ := h
    exact (launch_at x k _ _ (min_le_right _ _) hi).le
  · have he (i : ℕ) (hi : i ∈ range (count d k)) : loc x k i ≠ y :=
      fun hh => h ⟨i,mem_range.mp hi,hh⟩
    rw [rho,launch,sum_eq_zero (fun i hi => by simp [atomAt,he i hi])]
    exact inv_nonneg.mpr (size_pos _ _).le

theorem rho_zero (x : Cycle d) : rho x 0 = atomAt x := by
  funext y
  simp [rho,launch,count_of_le (Nat.zero_le _),size_of_le (Nat.zero_le _),loc]

theorem rho_end (x y : Cycle d) : rho x (d+1) y = (size d (d+1))⁻¹ := by
  let z := y - (x - ((d+1:ℕ) : Cycle d))
  have he : loc x (d+1) z.val = y := by rw [loc,ZMod.natCast_zmod_val]; unfold z; abel
  calc
    _ = rho x (d+1) (loc x (d+1) z.val) := by rw [he]
    _ = _ := launch_at _ _ _ _ (min_le_right _ _) (lt_min ((ZMod.val_lt z).trans (Nat.lt_succ_self _)) (ZMod.val_lt z))

end Flow

end Crystal
end Plaquette
