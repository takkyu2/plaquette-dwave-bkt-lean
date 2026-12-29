module

public import Plaquette.WireBias
public import Plaquette.MolIntraValid
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Electron number on one end of an edge. Its adjoint action counts individual hops and spin ladders. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar
open Plaquette.Cellar.Wire

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {J : Type} [Fintype J] [DecidableEq J]
open scoped Kronecker

variable {l : Levels} {d U : ℝ}

variable {M : Tag J → Rep κ} {i j : Tag J} {A B : Op Orb} {X Y : Sq κ}

open Beads
variable {r t q γ w a b c u v s δ ε : ℝ} {p n : ℕ} {f : ℕ → Tag J}
  {D : Finset (Tag J)} {Y₁ Y₂ : Double J} {z : Seen (Tag J)}
  {E : Corner (Deck J) κ} {H : Sq κ}

variable {β g : ℝ}

namespace Wire
variable {D F : Rep κ} {z w' : ℂ} {C Z : CM κ}

open Plaquette.Mol.Cellar.Duo

theorem lie_map (E : Rep κ) (A B : Op Orb) :
    lie (E.atSite A) (E.atSite B) = E.atSite (lie A B) := by
  rw [lie,lie,map_sub,map_mul,map_mul]

abbrev N (D : Rep κ) := D.atSite numberOp
def tilt (D : Rep κ) (z : ℂ) := charged (N D) z

theorem N_bound (D : Rep κ) : ‖N D‖ ≤ ‖numberOp‖ :=
  embedded_norm D.atSite (fun _ => (D.tr _).symm) _

theorem tilt_far (h : Apart D F) (z : ℂ) (A : Op Orb) :
    tilt F z (D.atSite A) = tint κ (D.atSite A) :=
  charged_fixed (h.right num_even _).symm z

theorem tilt_base (F : Rep κ) (l : Levels) (U d : ℝ) (z : ℂ) :
    tilt F z (oneH F l U d) = tint κ (oneH F l U d) := by
  apply charged_fixed
  have he := bracket (base_shift l U d)
  rw [zero_smul,add_zero] at he
  exact (show Commute numberOp (base l U d) from he).map F.atSite

theorem peg_lie (l : Levels) (x y : Bool) :
    lie numberOp (peg l x y) = (Mol.count x - Mol.count y) • peg l x y := by
  rw [lie,peg,mul_vecMulVec,vecMulVec_mul,← mulVec_transpose,number_sym.eq]
  simp only [number_ket,smul_vecMulVec,vecMulVec_smul,sub_smul]

theorem tilt_peg (F : Rep κ) (l : Levels) (x y : Bool) (z : ℂ) :
    tilt F z (F.atSite (peg l x y)) =
      Complex.exp (z*(↑(Mol.count x - Mol.count y):ℂ)) • tint κ (F.atSite (peg l x y)) :=
  charged_eigen (by rw [N,lie_map,peg_lie,map_smul]) _

theorem tilt_diag (F : Rep κ) (l : Levels) (u : Bool → ℝ) (z : ℂ) :
    tilt F z ((place F l).op (diagonal u)) = tint κ ((place F l).op (diagonal u)) := by
  rw [placed]
  simp only [map_sum,map_smul,tilt_peg]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · simp [h]
  simp [diagonal_apply_ne _ h]

theorem tilt_low (F : Rep κ) (l : Levels) (z : ℂ) :
    tilt F z (oneP F l) = tint κ (oneP F l) := by
  rw [oneP,← placed_one]
  exact tilt_diag F l (fun _ => 1) z

theorem up_peg (F : Rep κ) (l : Levels) : (place F l).op up = F.atSite (peg l true false) := by
  change F.atSite ((row l).extend up) = _
  rw [Crown.up,Crown.down,transpose_single,Units.single,one_smul]; rfl

theorem down_peg (F : Rep κ) (l : Levels) : (place F l).op down = F.atSite (peg l false true) := by
  change F.atSite ((row l).extend down) = _
  rw [Crown.down,Units.single,one_smul]; rfl

theorem tilt_up (F : Rep κ) (l : Levels) (z : ℂ) :
    tilt F z ((place F l).op up) = Complex.exp (2*z) • tint κ ((place F l).op up) := by
  rw [up_peg,tilt_peg]
  norm_num [Mol.count,mul_comm z]

theorem tilt_down (F : Rep κ) (l : Levels) (z : ℂ) :
    tilt F z ((place F l).op down) = Complex.exp (-(2*z)) • tint κ ((place F l).op down) := by
  rw [down_peg,tilt_peg]
  norm_num [Mol.count,mul_comm z]

theorem tilt_act (F : Rep κ) (t : Bool) (i : Orb) (z : ℂ) :
    tilt F z (F.atSite (act1 t i)) = Complex.exp (z*polarity t) • tint κ (F.atSite (act1 t i)) :=
  charged_eigen (by rw [N,lie_map,count_act,map_smul]) _

theorem tilt_field (F : Rep κ) (t : Bool) (i : Channel) (z : ℂ) :
    tilt F z (F.atSite (field F i t)) = Complex.exp (z*polarity t) • tint κ (F.atSite (field F i t)) := by
  simp only [field,arm_eq,map_sub,tilt_act,smul_sub]

end Wire

end Cellar
end Mol
end Plaquette
