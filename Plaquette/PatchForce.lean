module

public import Plaquette.PatchLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The limiting inverse is an exact constraint. At a given current at most one of the finitely many physical labels survives. -/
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

def flag (a : ℝ) (A : Part n) (b j : Current n) :=
  ∏ e, quilt a A b Theta.point e (j e)

def outer (a : ℝ) (A : Part n) (j : Current n) := ∏ e ∈ Aᶜ, base a (j e)
def window (a : ℝ) (N : ℕ) (F : Errors n) (A : Part n) (j : Current n) :=
  if cut A j ∈ box A N then F A (cut A j) * outer a A j else 0

theorem flag_eq (a : ℝ) (hb : On A b) (j : Current n) :
    flag a A b j = if b = cut A j then outer a A j else 0 := by
  rw [flag,patch_prod]
  by_cases h : b = cut A j
  · rw [ite_eq_left h,prod_eq_one,one_mul]
    · rfl
    intro e he
    simp [h,cut,he,Theta.point]
  have hh : ∃ e ∈ A, j e ≠ b e := by
    by_contra! hh
    exact h (funext fun e => by
      by_cases he : e ∈ A
      · simp [cut,he,hh e he]
      simp [cut,he,hb _ he])
  obtain ⟨e,he,hne⟩ := hh
  rw [ite_eq_right h,prod_eq_zero he,zero_mul]
  simp [Theta.point,sub_ne_zero.mpr hne]

theorem flag_sum (ha : Big a) (hb : On A b) :
    Summable fun j : Height.Sector x y w => flag a A b j.val := by
  refine Summable.of_norm_bounded (base_sum ha b) fun j => ?_
  rw [Real.norm_eq_abs,flag_eq a hb]
  have hp (e : Bond n) : 0 ≤ base a (j.val e - b e) := Theta.bell_nonneg ..
  split
  · rename_i h
    rw [outer,abs_of_nonneg (show 0 ≤ ∏ e ∈ Aᶜ, base a (j.val e) from prod_nonneg fun _ _ => Theta.bell_nonneg ..),← prod_mul_prod_compl A]
    have h₀ : (∏ e ∈ A, base a (j.val e - b e)) = 1 :=
      prod_eq_one fun e he => by simp [h,cut,he,base,Theta.bell]
    rw [h₀,one_mul]
    exact (prod_congr rfl fun e he => by rw [hb e (mem_compl.mp he),sub_zero]).le
  rw [abs_zero]
  exact prod_nonneg fun e _ => hp e

theorem window_eq (ha : Big a) (x y : Site n) (w : Winding) (A : Part n)
    (N : ℕ) (F : Errors n) :
    ∑' j : Height.Sector x y w, window a N F A j.val =
      ∑ b ∈ box A N, F A b * swatch a A b Theta.point x y w := by
  unfold swatch Circuit.block
  simp_rw [← tsum_mul_left]
  erw [← Summable.tsum_finsetSum (s:=box A N) (fun b hb =>
    (flag_sum (x:=x) (y:=y) (w:=w) ha (mem_box.mp hb).1).mul_left (F A b))]
  refine tsum_congr fun j => ?_
  change _ = ∑ b ∈ box A N, F A b * flag a A b j.val
  by_cases hh : cut A j.val ∈ box A N
  · rw [sum_eq_single_of_mem _ hh]
    · rw [flag_eq a (cut_on A _),ite_eq_left rfl,window,ite_eq_left hh]
    intro b hb he
    rw [flag_eq a (mem_box.mp hb).1,ite_eq_right he,mul_zero]
  rw [window,ite_eq_right hh]
  symm
  exact sum_eq_zero (fun b hb => by
    rw [flag_eq a (mem_box.mp hb).1,ite_eq_right (show b ≠ cut A j.val from fun he => hh (he ▸ hb)),mul_zero])

end Coat

end Seed
end Plaquette
