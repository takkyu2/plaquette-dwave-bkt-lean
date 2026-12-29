module

public import Plaquette.CellPrice
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Size-independent exchange constants on the closed parameter window. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {J : Type} [Fintype J] [DecidableEq J]
open scoped Kronecker

open Local
variable {l : Levels} {d U : ℝ}

variable {M : Tag J → Rep κ} {i j : Tag J} {A B : Op Orb} {X Y : Sq κ}

open Beads
variable {r t q γ w a b c u v s δ ε : ℝ} {p n : ℕ} {f : ℕ → Tag J}
  {D : Finset (Tag J)} {Y₁ Y₂ : Double J} {z : Seen (Tag J)}
  {E : Corner (Deck J) κ} {H : Sq κ}

variable {β g : ℝ}

theorem square_ranges (h : Matches l U d) :
    |Local.J l U d| ≤ 400 ∧ |anis l U d| ≤ 400 ∧ |Local.bias l U d| ≤ 3 ∧
    |Local.constant l U d| ≤ 400 := by
  obtain ⟨hx,hy,hz⟩ := h.exchange
  have ht := h.J_upper
  have he : 2*B24 l U d = anis l U d + B22 l U d + B44 l U d := by unfold anis;ring
  rw [Local.constant,Local.bias,abs_le,abs_le,abs_le,abs_le]
  constructor <;> [skip;constructor <;> [skip;constructor]]
  all_goals constructor <;> linarith [h.bound22.1,h.bound22.2,h.bound44.1,h.bound44.2]

def offset (l : Levels) (U d γ : ℝ) := (Local.J l U d + anis l U d)*γ^2-Local.constant l U d
def outside (l : Levels) (U d γ : ℝ) :=
  Local.constant l U d + anis l U d*γ^2 + 2*Local.bias l U d*γ

theorem adjust_cost (h : Matches l U d) (hγ : |γ| ≤ 201/500) :
    |offset l U d γ| ≤ 1200 ∧ |outside l U d γ| ≤ 806 := by
  have hv (a : ℝ) : |a*γ| ≤ |a| := by
    rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) (by linarith)
  have he (a : ℝ) : |a*γ^2| ≤ |a| := by
    rw [sq,← mul_assoc];exact (hv _).trans (hv _)
  obtain ⟨hj,ha,hb,hc⟩ := square_ranges h
  constructor
  · rw [offset]
    exact (abs_sub ..).trans ((add_le_add ((he _).trans ((abs_add_le ..).trans
      (add_le_add hj ha))) hc).trans (by norm_num))
  rw [outside]
  have hh := hv (2*Local.bias l U d)
  rw [abs_mul 2,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
  refine (abs_add_le ..).trans ((add_le_add ((abs_add_le ..).trans
    (add_le_add hc ((he _).trans ha))) hh).trans ?_)
  linarith

def tax (L R : Rep κ) (l : Levels) (U d γ : ℝ) :=
  (-detune l U d γ) • (L.atSite volts + R.atSite volts) + offset l U d γ • (1:Sq κ)

def taxPrice := 148 * (‖volts‖ + ‖volts‖) + 1200

theorem tax_cost [Nonempty κ] (h : Matches l U d) (hγ : |γ| ≤ 201/500) (L R : Rep κ) :
    ‖tax L R l U d γ‖ ≤ taxPrice := by
  have hv (L : Rep κ) := embedded_norm L.atSite (fun _ => (L.tr _).symm) volts
  have ht := by_scale (adjust_cost h hγ).1 (norm_one (α:=Sq κ)).le
  rw [mul_one] at ht
  exact plus_cap (by_scale ((abs_neg _).trans_le (h.detune_bound hγ)) (plus_cap (hv L) (hv R))) ht

end Cellar
end Plaquette
