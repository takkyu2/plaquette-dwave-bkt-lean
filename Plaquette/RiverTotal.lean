module

public import Plaquette.RiverWind
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Summable total and quadratic errors with explicit side dependence. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace River
open Filter Topology Harmonic Horizon PairLimit Brook
variable {n d j : ℕ} {u w : Winding} {U V ε a z : ℝ}
  {K M p α b t L : ℝ} {x y : Site n} {i : Bool}
  {f g : Winding → ℝ} {A B C D F G : ℝ}

def raw := ∑' w, Horizon.shell w
def second (i : Bool) := ∑' w, square i w * Horizon.shell w
def all := raw+second true+second false

theorem series : Summable Horizon.shell := (shell_sum (s:=1) (by norm_num)).summable

theorem raw_nn : 0 ≤ raw := tsum_nonneg fun _ => (shell_pos _).le
theorem second_nn (i : Bool) : 0 ≤ second i :=
  tsum_nonneg fun _ => mul_nonneg (sq_nonneg _) (shell_pos _).le
theorem all_nn : 0 ≤ all := by unfold all;linarith [raw_nn,second_nn true,second_nn false]

def error (p : ℝ) (n : ℕ) := loss p n * all

theorem err_nn (p : ℝ) (n : ℕ) : 0 ≤ error p n := mul_nonneg (loss_pos ..).le all_nn

theorem Paired.sum (h : Paired p n f g) (hf : HasSum f F) (hg : HasSum g G) :
    |F-G| ≤ error p n := by
  refine (integrate h (hf.sub hg) (series.hasSum.mul_left (loss p n))).trans ?_
  exact mul_le_mul_of_nonneg_left (show raw ≤ all by
    unfold all;linarith [second_nn true,second_nn false]) (loss_pos p n).le

theorem Paired.weight (h : Paired p n f g)
    (hf : HasSum (fun w => square i w * f w) F)
    (hg : HasSum (fun w => square i w * g w) G) :
    |F-G| ≤ error p n := by
  have h₁ : second i ≤ all := by
    unfold all;cases i <;> linarith [raw_nn,second_nn true,second_nn false]
  refine le_trans (integrate ?_ (hf.sub hg) ((charge_exact i).hasSum.mul_left (loss p n)))
    (mul_le_mul_of_nonneg_left h₁ (loss_pos ..).le)
  intro w
  rw [← mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ square i w from sq_nonneg _),
    mul_left_comm (loss p n)]
  exact mul_le_mul_of_nonneg_left (h w) (sq_nonneg _)

end River
end Plaquette
