module

public import Plaquette.PatchForce
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! An exponential moment per marked bond pays for shifts; its pointwise consequence also permits removal of the physical cutoff. -/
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

def bill (d : ℝ) (A : Part n) (u : Current n) : ℝ := ∏ e ∈ A, Theta.toll d (u e)

def budget (a : ℝ) (F : Errors n) :=
  ∀ (A : Part n) (N : ℕ),
    ∑ u ∈ box A N, |F A u| * bill (rate a) A u ≤ small a ^ A.card

theorem bill_pos (d : ℝ) (A : Part n) (u : Current n) : 0 < bill d A u :=
  prod_pos fun _ _ => Theta.toll_pos ..

theorem bill_inv (d : ℝ) (A : Part n) (u : Current n) : bill (-d) A u = (bill d A u)⁻¹ := by
  simp [bill,Theta.toll,Real.exp_neg]

theorem bill_cut (d : ℝ) (A : Part n) (u : Current n) : bill d A (cut A u) = bill d A u :=
  prod_congr rfl fun _ he => by simp [cut,he]

theorem budget.one (hf : budget a F) (hb : On A b) :
    |F A b| ≤ small a ^ A.card * bill (-(rate a)) A b := by
  obtain ⟨N,hN⟩ := (Circuit.eventually_grid (e:=id) tendsto_id b).exists
  rw [bill_inv,← div_eq_mul_inv,le_div_iff₀ (bill_pos ..)]
  exact (single_le_sum (f:=fun r => |F A r| * bill (rate a) A r) (fun r _ => mul_nonneg (abs_nonneg _) (bill_pos ..).le)
    (mem_box.mpr ⟨hb,mem_grid.mp hN⟩)).trans (hf A N)

def value (a : ℝ) (F : Errors n) (A : Part n) (j : Current n) :=
  F A (cut A j) * outer a A j

theorem budget.value_le (hf : budget a F) (ha : Big a) (A : Part n) (j : Current n) :
    |value a F A j| ≤ small a ^ A.card * bill (-(rate a)) univ j := by
  rw [value,abs_mul,outer,abs_prod]
  have hh := hf.one (cut_on A j)
  rw [bill_cut] at hh
  have he : bill (-(rate a)) univ j =
      bill (-(rate a)) A j * bill (-(rate a)) Aᶜ j := (prod_mul_prod_compl A _).symm
  rw [he,← mul_assoc]
  exact mul_le_mul hh (prod_cost (fun _ _ => abs_nonneg _) (fun e _ => base_bound ha _))
    (prod_nonneg fun _ _ => abs_nonneg _) ((abs_nonneg _).trans hh)

theorem bill_sum (ha : Big a) (x y : Site n) (w : Winding) :
    Summable fun j : Height.Sector x y w => bill (-(rate a)) univ j.val :=
  (Circuit.array_sum (fun _ => Theta.toll (-(rate a))) (fun _ => (sum_shell (prices ha).1).summable)).subtype _

end Coat

end Seed
end Plaquette
