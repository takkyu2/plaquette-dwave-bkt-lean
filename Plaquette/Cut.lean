module

public import Plaquette.Atomic
public import Plaquette.Component
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Cutting out a single square, with the chemical potential measured
from the crossing. No replacement of the thermal state is involved. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Square
set_option synthInstance.maxSize 4096

variable {n r m q : ℕ} (x : Site n) (z : Face r m)

theorem far_atom {x y : Site n} {z w : Face r m} (h : (y,w) ≠ (x,z))
    (U d μ : ℝ) (A : Op Local.Orb) :
    Commute (Wedge.embed (place y w) (Local.localH U d μ)) (Wedge.embed (place x z) A) := by
  let f := Wedge.embed (place y w)
  let B := Wedge.embed (place x z) A
  have hn (i : Local.Orb) : Commute (f (number i)) B := by
    unfold f
    rw [Wedge.number_eq]
    exact Wedge.off_number _ (separate h _) _
  have ht (i j : Fin 4) : Commute (f (both (Local.transfer2 i j).mat)) B := by
    have hh (i j : Fin 4) : Commute (f (Local.transfer2 i j).mat) B := by
      rw [Local.tr2_eq,map_sum]
      refine Commute.sum_left _ _ _ fun b _ => ?_
      unfold f
      rw [Wedge.hop_eq]
      exact Wedge.off_commute _ (separate h _) (separate h _) _
    rw [both,Local.tr2_flip,map_add]
    exact (hh i j).add_left (hh j i)
  change Commute (f _) B
  simp only [Local.localH,Local.bare,Local.unit_eq,Local.diag_eq,Local.doubles_eq,
    Local.electrons_eq,map_add,map_sub,map_neg,map_smul,map_sum,map_mul]
  exact (((Commute.sum_left _ _ _ fun i _ => ht i _).neg_left.add_left
    (((ht 0 2).add_left (ht 1 3)).neg_left.smul_left d)).add_left
      ((Commute.sum_left _ _ _ fun i _ => (hn _).mul_left (hn _)).smul_left U)).sub_left
        ((Commute.sum_left _ _ _ fun i _ => (hn _).add_left (hn _)).smul_left μ)

def chemical (l : Local.Levels) (μ : ℝ) : Op (Modes n r m) :=
  (Local.mu l.X l.Y - μ) • Wedge.embed (place x z) Local.electrons.mat

theorem chemical_bound (l : Local.Levels) (μ : ℝ) :
    Bound (chemical x z l μ) (8 * |Local.mu l.X l.Y - μ|) := by
  rw [chemical,Local.electrons_eq,map_sum]
  have h (j : Fin 4) : Bound (Wedge.embed (place x z)
      (number (Local.slot j false) + number (Local.slot j true))) (1+1) := by
    rw [map_add,Wedge.number_eq,Wedge.number_eq,← occupancy order,← occupancy order]
    exact (hop_bound _ _ _).add (hop_bound _ _ _)
  refine ((Bound.sum_const h).smul _).mono ?_
  rw [Fintype.card_fin]
  push_cast
  exact le_of_eq (by ring)

theorem cut_atoms (l : Local.Levels) (U d μ : ℝ) (A : Op Local.Orb) :
    Commute ((∑ y : Site n, atoms r m U d μ y) -
      Wedge.embed (place x z) (Local.base l U d) - chemical x z l μ)
      (Wedge.embed (place x z) A) := by
  let B (p : Site n × Face r m) := Wedge.embed (place p.1 p.2) (Local.localH U d μ)
  have he : (∑ y : Site n, atoms r m U d μ y) = ∑ p, B p := by
    rw [Fintype.sum_prod_type B]; rfl
  have hd : B (x,z) - Wedge.embed (place x z) (Local.base l U d) - chemical x z l μ =
      Local.bottom l.X l.Y • (1 : Op (Modes n r m)) := by
    simp only [B,Local.base,Local.shifted,Local.localH,chemical,add_zero,map_sub,map_smul,map_one,
      sub_smul]
    abel
  rw [he,← add_sum_erase _ _ (mem_univ (x,z)),add_comm (B (x,z)),
    add_sub_assoc,add_sub_assoc,hd]
  exact (Commute.sum_left _ _ _ fun p hp => far_atom (mem_erase.mp hp).1 U d μ A).add_left
    ((Commute.one_left _).smul_left _)

end Square
end Plaquette
