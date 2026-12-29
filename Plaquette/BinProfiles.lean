module

public import Plaquette.BinContact
public import Plaquette.BinFramed
public import Plaquette.OpticCenter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-! The normalized two-charge, two-orbital family of orthogonal time profiles and the exact per-block price. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Matrix Tensor Mirror
open scoped Matrix.Norms.L2Operator
open Plaquette.Lattice Plaquette.Lattice.Time Mol.Optic
open NormedSpace Filter Topology
set_option synthInstance.maxSize 4096
variable {κ : Type} [Fintype κ] [DecidableEq κ]

namespace Bins
variable {N m : ℕ} {β δ : ℝ}

abbrev Profile (m : ℕ) := Bool × Bool × Fin m
abbrev Field (κ : Type) := Bool → Bool → Bool → Sq κ
variable (l : Mol.Levels)

def slope (δ : ℝ) (p : Profile m) := Mol.polarity p.1 * mult l δ p.2.2
def pen (δ : ℝ) (u : Fin N) (p : Profile m) (A : Field κ) :=
  tag u (vec l δ p.2.2) (A p.1 p.2.1)
def paper (H : Sq κ) (δ : ℝ) (p : Profile m) (A : Field κ) :=
  sequence H δ (A p.1 p.2.1) (vec l δ p.2.2) univ
def photo (H : Sq κ) (m : ℕ) (δ : ℝ) (A : Field κ) :=
  ∑ p : Profile m, slope l δ p • paper l H δ p A

theorem slope_sq (m : ℕ) (δ : ℝ) :
    (∑ p : Profile m, slope l δ p ^ 2) = 4 * ∑ a : Fin m, mult l δ a ^ 2 := by
  simp only [Profile,Fintype.sum_prod_type,Fintype.sum_bool,slope,Mol.polarity,ite_true,
    Bool.false_eq_true,ite_false,neg_one_mul,one_mul,neg_sq]
  ring

theorem slope_l1 (hm : Mol.Optic.Mesh m δ) :
    (∑ p : Profile m, |slope l δ p|) ≤ 4 * (m:ℝ) := by
  simp only [Profile,Fintype.sum_prod_type,Fintype.sum_bool,slope,Mol.polarity,ite_true,
    Bool.false_eq_true,ite_false,neg_one_mul,one_mul,abs_neg]
  linarith only [mult_l1 l m δ (hm.big l)]

theorem photo_eq [Nonempty κ] (H : Sq κ) (m : ℕ) (δ : ℝ) (A : Field κ) :
    photo l H m δ A = ∑ q, Mol.Optic.blend l δ (fun i j : Fin m =>
      ∑ k, Mol.polarity q • doubleBin H (A q k) δ i j) := by
  simp only [photo,Profile,Fintype.sum_prod_type,slope,paper,mul_smul,← Finset.smul_sum,weighted_bins]
  refine sum_congr rfl fun q _ => ?_
  simp only [Mol.Optic.blend,Finset.smul_sum,smul_comm (Mol.polarity q)]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

end Bins
end Surface
end Plaquette
