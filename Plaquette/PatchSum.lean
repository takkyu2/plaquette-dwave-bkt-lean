module

public import Plaquette.PatchBill
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A convolution restricted to the marked set, including the full Gaussian density on all other edges. -/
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

def quilt (a : ℝ) (A : Part n) (b : Current n) (g : ℤ → ℝ) (e : Bond n) (k : ℤ) :=
  if e ∈ A then g (k - b e) else base a k

def swatch (a : ℝ) (A : Part n) (b : Current n) (g : ℤ → ℝ)
    (x y : Site n) (w : Winding) := Circuit.block x y w (quilt a A b g)

theorem patch_prod (a : ℝ) (A : Part n) (b j : Current n) (g : ℤ → ℝ) :
    ∏ e, quilt a A b g e (j e) =
    (∏ e ∈ A, g (j e - b e)) * ∏ e ∈ Aᶜ, base a (j e) := by
  rw [← prod_mul_prod_compl A]
  exact congrArg₂ (·*·) (prod_congr rfl fun e he => by simp [quilt,he])
    (prod_congr rfl fun e he => by simp [quilt,mem_compl.mp he])

theorem patch_con (a : ℝ) (A : Part n) (hb : On A b) (j : Current n)
    (G : ℤ → ℝ) (M : ℕ) :
    (∑ v ∈ box A M, (∏ e ∈ A, G (v e)) * ∏ e, base a (j e - (b+v) e)) =
    ∏ e, quilt a A b (Theta.con M G (base a)) e (j e) := by
  rw [patch_prod,show (∏ e ∈ A, Theta.con M G (base a) (j e - b e)) =
    ∑ v ∈ box A M, ∏ e ∈ A, G (v e) * base a (j e - b e - v e) from
      (box_prod A M (fun e k => G k * base a (j e - b e - k))).symm,sum_mul]
  refine sum_congr rfl fun v hv => ?_
  rw [← prod_mul_prod_compl A (fun e => base a (j e - (b+v) e)),prod_mul_distrib,mul_assoc]
  refine congrArg (_*·) (congrArg₂ (·*·) (prod_congr rfl fun e _ => ?_) (prod_congr rfl fun e he => ?_))
  · rw [Pi.add_apply,sub_add_eq_sub_sub]
  rw [Pi.add_apply,(mem_box.mp hv).1 e (mem_compl.mp he),hb e (mem_compl.mp he),add_zero,sub_zero]

end Coat

end Seed
end Plaquette
