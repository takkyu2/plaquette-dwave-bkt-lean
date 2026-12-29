module

public import Plaquette.CubeShare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr

/-! The energy increment includes the interaction with every earlier shell. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crystal
namespace Flow
set_option synthInstance.maxSize 4096


variable {d : ℕ}


variable {k j : ℕ} (x : Cube d)

def footprint (d k : ℕ) :=
  (size d k)⁻¹*(size d k)⁻¹ + (size d (k+1))⁻¹*(size d k)⁻¹ +
    (size d (k+1))⁻¹*(size d (k+1))⁻¹

theorem work_cap (hj : j ≤ k) (hk : k ≤ d) (hp : 0 < k) :
    work (spread x j) (spread x k) ≤ share j k * footprint d k := by
  conv_lhs => arg 2; rw [spread,ite_eq_right hp.ne']
  rw [work,Fin.sum_univ_three]
  apply le_trans (add_le_add (add_le_add (spread_leg x 0 hj hk) (spread_leg x 1 hj hk))
    (spread_leg x 2 hj hk))
  norm_num [start,finish,footprint]; exact le_of_eq (by ring)

theorem work_add (U V W : Wire d) : work (U+V) W = work U W + work V W := by
  simp only [work,product,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem work_next (U V : Wire d) :
    work (U+V) (U+V) = work U U + 2*work U V + work V V := by
  rw [work_add,work_symm U (U+V),work_symm V (U+V),work_add,work_add,work_symm V U]
  ring

theorem work_sum (F : ℕ → Wire d) (W : Wire d) (k : ℕ) :
    work (∑ j ∈ range k, F j) W = ∑ j ∈ range k, work (F j) W := by
  induction k with
  | zero => simp [work,product]
  | succ k ih => rw [sum_range_succ,sum_range_succ,work_add,ih]

def river (k : ℕ) := ∑ j ∈ range k, spread x j

theorem river_charge (f : Profile d) :
    work (river x (d+1)) (gradient f) = f x - expectation f := by
  rw [river,work_sum]
  have he : ∀ k ∈ range (d+1), work (spread x k) (gradient f) =
      product (massAt x k) f - product (massAt x (k+1)) f :=
    fun k hk => spread_charge x (Nat.le_of_lt_succ (mem_range.mp hk)) f
  rw [sum_congr rfl he,Finset.sum_range_sub',mass_start,mass_end]

theorem share_total (k : ℕ) :
    2 * (∑ j ∈ range k, share j k) + share k k =
      2*((k:ℝ)+1)^2/(3*((2*k+1)*(2*k+3))) := by
  have hh (m : ℕ) : ∑ j ∈ range m, 2*((j:ℝ)+1) = m*((m:ℝ)+1) := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring
  simp only [share,← Finset.sum_div,hh]
  ring

def outlay (d k : ℕ) :=
  (2*((k:ℝ)+1)^2/(3*((2*k+1)*(2*k+3)))) * footprint d k

theorem river_more (hk : k ≤ d) (hp : 0 < k) :
    work (river x (k+1)) (river x (k+1)) ≤ work (river x k) (river x k) + outlay d k := by
  have he (j) (hj : j ∈ range k) := work_cap x (mem_range.mp hj).le hk hp
  have hh := sum_le_sum he
  rw [← Finset.sum_mul,← work_sum] at hh
  rw [river,sum_range_succ,work_next,river,outlay,← share_total]
  linarith only [hh,work_cap x le_rfl hk hp]

theorem river_origin (hd : 1 ≤ d) : work (river x 1) (river x 1) ≤ 44/243 := by
  rw [river,Finset.sum_range_one]
  change work (radial x) (radial x) ≤ _
  rw [work,Fin.sum_univ_three]
  linarith only [radial_cap x 0 hd,radial_cap x 1 hd,radial_cap x 2 hd]

end Flow

end Crystal
end Plaquette
