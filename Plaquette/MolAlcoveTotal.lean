module

public import Plaquette.MolAlcoveNumber
public import Plaquette.MolTotalBit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing

/-! Exact average charge per molecule in a fixed sector. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mol
open scoped Plaquette.Seven
open Matrix Tensor NormedSpace Mol.Cellar.Duo
open Plaquette.Alcove (mean mass State positive upper slice slice_proj weights leakage
  mean_one swap swap_identity minute)
namespace Alcove
open Mol.Track Mol.Seam Plaquette.Track
set_option synthInstance.maxSize 4096
variable {τ : Type} [Fintype τ] [DecidableEq τ] {n r m q : ℕ}
    {l : Levels} {U d β g lam b : ℝ} {j k : ℤ}
    {f : Amplify (Space n r m) τ} {V : Bond n → Sq τ} {Y : Sq τ}

abbrev Tiles (n r m : ℕ) := Site n × Face r m
def tiles (n r m : ℕ) : ℝ := Fintype.card (Tiles n r m)

theorem tiles_pos (n r m : ℕ) : 0 < tiles n r m := by
  unfold tiles
  exact_mod_cast (Fintype.card_pos (α:=Tiles n r m))

theorem all_modes (n r m : ℕ) :
    (Fintype.card (Modes n r m):ℝ) = 14 * tiles n r m := by
  simp only [tiles,Tiles,Face,Modes,Mode,Molecule.Orb,Molecule.card_atom,Fintype.card_prod,Fintype.card_bool,
    Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem total_number (n r m : ℕ) :
    (∑ p : Tiles n r m, (install (fixture p.1 p.2) false).atSite numberOp) =
      diagonal (fun i : Space n r m => (i.card:ℝ)) := by
  simp only [Seam.tally_number]
  ext i j
  rw [Matrix.sum_apply]
  by_cases he : i = j
  · subst j
    simp only [diagonal_apply_eq]
    rw [Fintype.sum_prod_type]
    have hx (x : Site n) : (∑ z : Face r m, (Seam.tally (fixture x z) i:ℝ)) =
        charge (Plaquette.field (fun y => if y = x then 1 else 0)) i := by
      rw [← Nat.cast_sum]; exact count_real x i
    simp only [hx,charge,Plaquette.field]
    rw [sum_comm]
    simp
  simp [diagonal_apply_ne _ he]

theorem fixed_charge [Nonempty τ] {K : Sq τ} (h : State K (slice f j)) :
    (∑ p : Tiles n r m, mean K (slice f j) (ambient (fixture p.1 p.2) f numberOp)) = j := by
  simp only [ambient,AlgHom.comp_apply,← map_sum,total_number]
  let N := diagonal (fun i : Space n r m => (i.card:ℝ))
  have hh : Charge.Ladder.panel (Modes n r m) j * N =
      (j:ℝ) • Charge.Ladder.panel (Modes n r m) j := by
    rw [Charge.Ladder.panel,show N = diagonal (fun i : Space n r m => (i.card:ℝ)) by rfl,
      diagonal_mul_diagonal,← diagonal_smul]
    congr 1
    funext i
    by_cases he : (i.card:ℤ) = j
    · subst j; simp
    simp [he]
  have he : slice f j * f.op N = (j:ℝ) • slice f j := by rw [slice,← map_mul,hh,map_smul]
  change (exp K * (slice f j * f.op N)).trace / _ = _
  rw [he,Matrix.mul_smul,trace_smul,smul_eq_mul,mul_div_assoc]
  exact (congrArg ((j:ℝ)*·) (div_self h.pos.ne')).trans (mul_one _)

end Alcove
end Mol
end Plaquette
