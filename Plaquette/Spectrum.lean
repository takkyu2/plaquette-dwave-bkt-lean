module

public import Plaquette.Placed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! A normalized Gram form for arbitrary left and right insertion profiles. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker Matrix.Norms.Operator
open NormedSpace Filter Topology


variable {C α : Type} [Fintype C] [DecidableEq C]


namespace Phase
variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [DecidableEq ι]


variable {U : Type} [Fintype U] {N M : ℕ}

def normalized (M N : ℕ) (w : U → ℝ) : Index U M N → ℝ :=
  (gain M N)⁻¹ • weigh w

omit [Fintype U] in
theorem normalized_add (p q : U → ℝ) :
    normalized M N (p+q) = normalized M N p + normalized M N q := by
  rw [normalized,normalized,normalized,weigh_plus,smul_add]

omit [Fintype U] in
theorem normalized_zero : normalized M N (0 : U → ℝ) = 0 := by
  funext i; simp [normalized,weigh]

omit [Fintype U] in
theorem normalized_sub (p q : U → ℝ) :
    normalized M N (p-q) = normalized M N p - normalized M N q := by
  rw [normalized,normalized,normalized,weigh_minus,smul_sub]

variable (a : Slice C κ (Clock N)) (D : Index U M N → Duo κ (Clock N))

def pulseV (n : ℕ) := fun i => a.singleV (reel N) (D i) n
def pulseW (n : ℕ) := fun i j => a.doubleV (reel N) (D i) (D j) n

def snapshot (n : ℕ) (p q : U → ℝ) :=
  measure (a.vacuum (reel N) n) (pulseV a D n) (pulseW a D n)
    (normalized M N p) (normalized M N q)

theorem snapshot_limit [Nonempty κ] {P : Sq κ} (h : Graded a P)
    (hd : ∀ i, OddD P (D i)) (p q : U → ℝ) :
    Tendsto (fun n => snapshot a D n p q) atTop
      (𝓝 (a.responseForm (reel N) D (weigh p) (weigh q) P / gain M N ^ 2)) := by
  have he := (a.converge_gram (reel N) D (weigh p) (weigh q) P h hd).const_mul ((gain M N)⁻¹^2)
  rw [inv_pow,inv_mul_eq_div] at he
  refine he.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [snapshot,normalized]
  rw [measure_scale,inv_pow]
  rfl

end Phase

end Surface
end Plaquette
