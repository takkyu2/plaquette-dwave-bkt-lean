module

public import Plaquette.Twice
public import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Only fixed even winding ratios have to converge. Exponential domination retains the full second moment. -/
@[expose] public section
noncomputable section
open Finset Filter Topology
namespace Plaquette
namespace PairLimit
open Harmonic



variable {f : ℕ → Winding → ℝ} {g : Winding → ℝ} {M : ℝ}

def Vanishes (f : ℕ → Winding → ℝ) : Prop :=
  ∀ j ∉ Set.range twice, Tendsto (fun n => f n j) atTop (𝓝 0)

def Envelope (f : ℕ → Winding → ℝ) (M : ℝ) : Prop :=
  ∀ n j, |f n j| ≤ M*Real.exp (-2*size j)

theorem combine (ho : Vanishes f)
    (he : ∀ j, Tendsto (fun n => f n (twice j)) atTop (𝓝 (g j))) (j : Winding) :
    Tendsto (fun n => f n j) atTop (𝓝 (pairPart g j)) := by
  by_cases hj : j ∈ Set.range twice
  · obtain ⟨k,rfl⟩ := hj
    rw [pairPart_twice]; exact he k
  simp only [pairPart,hj,dite_false]
  exact ho j hj

theorem summable (h : Envelope f M) (n : ℕ) : Summable (f n) :=
  Summable.of_norm_bounded
    ((shell_sum (s:=2) (by norm_num)).mul_left M).summable
    (fun j => by rw [Real.norm_eq_abs]; exact h n j)

theorem sum_limit (ho : Vanishes f) (h : Envelope f M)
    (he : ∀ j, Tendsto (fun n => f n (twice j)) atTop (𝓝 (g j))) :
    Tendsto (fun n => ∑' j, f n j) atTop (𝓝 (∑' j, g j)) := by
  rw [← all_pairs]
  exact tendsto_tsum_of_dominated_convergence
    ((shell_sum (s:=2) (by norm_num)).mul_left M).summable
    (combine ho he) (Eventually.of_forall fun n j => by rw [Real.norm_eq_abs]; exact h n j)

theorem square_limit (ho : Vanishes f) (h : Envelope f M)
    (he : ∀ j, Tendsto (fun n => f n (twice j)) atTop (𝓝 (g j))) (a : Bool) :
    Tendsto (fun n => ∑' j, square a j * f n j)
      atTop (𝓝 (∑' j : Winding, (j a:ℝ)^2 * g j)) := by
  rw [← sum_square]
  exact tendsto_tsum_of_dominated_convergence
    ((shell_sum (s:=1) (by norm_num)).mul_left M).summable
    (fun j => (combine ho he j).const_mul _) (Eventually.of_forall fun n j =>
      price_square a (h n j))

end PairLimit
end Plaquette
