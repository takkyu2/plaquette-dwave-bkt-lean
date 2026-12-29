module

public import Plaquette.BellCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Convolution with a finite kernel acts on arbitrary tests. Translate the second support without boundary errors. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Theta
open Filter Topology Real
open Coarse.Choices
open scoped Classical

variable {u v w a b c t x y q s h d r p M N : ℝ} {j k l m : ℤ} {i n L : ℕ}

variable {f g F G : ℤ → ℝ} {S : Set ℝ} {A B : ℝ → ℤ → ℝ} {z : ℝ}


theorem in_sum (hm : m ∈ band n) (hj : j ∈ band i) : m+j ∈ band (n+i) := by
  simp only [band,mem_Icc,Nat.cast_add] at *
  omega

theorem con_translate (hm : m ∈ band n) (hg : ∀ j ∉ band i, g j = 0) (F : ℤ → ℝ) :
    ∑ k ∈ band (n+i), g (k-m) * F k = ∑ j ∈ band i, g j * F (m+j) := by
  have hu : (band i).map (Equiv.addLeft m).toEmbedding ⊆ band (n+i) := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hk
    exact in_sum hm hj
  rw [← sum_subset hu,sum_map]
  · simp
  intro k _ hk
  have he : k-m ∉ band i := fun h => hk (mem_map.mpr ⟨_,h,by simp⟩)
  rw [hg _ he,zero_mul]

theorem con_test (n : ℕ) (hg : Small i g) (f F : ℤ → ℝ) :
    ∑ k ∈ band (n+i), con n f g k * F k =
      ∑ m ∈ band n, f m * ∑ j ∈ band i, g j * F (m+j) := by
  simp only [con,sum_mul,mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  rw [← mul_sum,con_translate hm hg.vanish]

theorem con_assoc (n : ℕ) (hg : Small i g) (f F : ℤ → ℝ) :
    con (n+i) (con n f g) F = con n f (con i g F) := by
  funext k
  rw [con,con_test n hg]
  simp only [con,sub_add_eq_sub_sub]


end Theta
end Plaquette
