module

public import Plaquette.PatchSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The inverse approximants converge in each sector. No constants in this passage need to be uniform in the torus. -/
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

theorem base_sum (ha : Big a) (b : Current n) :
    Summable fun j : Height.Sector x y w => ∏ e, base a (j.val e - b e) := by
  refine (Circuit.array_sum (fun e k => base a (k - b e)) ?_).subtype _
  exact fun e => Summable.of_norm_bounded (Circuit.toll_sum (prices ha).1 (b e) 1)
    (fun k => by rw [Real.norm_eq_abs,one_mul];exact base_bound ha _)

theorem box_eq (ha : Big a) (hb : On A b) (x y : Site n) (w : Winding) (M : ℕ) (G : ℤ → ℝ) :
    boxwork a M G x y w A b = swatch a A b (Theta.con M G (base a)) x y w := by
  unfold boxwork Circuit.fixed swatch Circuit.block
  simp_rw [← tsum_mul_left]
  erw [← Summable.tsum_finsetSum (s:=box A M) (fun v _ => (base_sum (x:=x) (y:=y) (w:=w) ha (b+v)).mul_left
    (∏ e ∈ A, G (v e)))]
  exact tsum_congr fun j => patch_con _ _ hb _ _ _

theorem invert (ha : Big a) (hb : On A b) (x y : Site n) (w : Winding) :
    Tendsto (fun i => boxwork a (Theta.breadth i) (inverse a i) x y w A b)
      atTop (𝓝 (swatch a A b Theta.point x y w)) := by
  let L (e : Bond n) (k : ℤ) := if e ∈ A then rent a * Theta.toll (-(rate a)) (k-b e)
    else Theta.toll (-(rate a)) k
  have hs (e : Bond n) : Summable (L e) := by
    by_cases he : e ∈ A
    · simp only [show L e = fun k => rent a * Theta.toll (-(rate a)) (k-b e) by funext;simp [L,he]]
      exact Circuit.toll_sum (prices ha).1 _ _
    rw [show L e = fun k => Theta.toll (-(rate a)) k by funext;simp [L,he]]
    exact (sum_shell (prices ha).1).summable
  simp_rw [box_eq ha hb]
  refine Circuit.block_limit x y w (F:=fun i => quilt a A b (undo a i))
    (G:=quilt a A b Theta.point) hs ?_ ?_
  · intro i e k
    by_cases he : e ∈ A
    · simpa only [quilt,L,he,ite_true] using undo_bound ha i (k-b e)
    simpa only [quilt,L,he,ite_false] using base_bound ha k
  intro e k
  by_cases he : e ∈ A
  · simpa only [quilt,he,ite_true] using undo_limit ha (k-b e)
  simp only [quilt,he,ite_false]
  exact tendsto_const_nhds

end Coat

end Seed
end Plaquette
