module

public import Plaquette.FarGram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Disjoint parallel bonds, their mass, and the Dirichlet cost of their summed source. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
namespace Far
open Surface Plaquette.Lattice Time Layer Filter Topology
open Crystal (step)
set_option synthInstance.maxSize 4096
variable {n d : ℕ}

variable {R : ℕ} {X Y : Fin R → Grid n d}

def charge (X Y : Fin R → Grid n d) := ∑ i, (atomAt (X i) - atomAt (Y i))

theorem charge_zero (X Y : Fin R → Grid n d) : ∑ x, charge X Y x = 0 := by
  simp only [charge,Finset.sum_apply,Pi.sub_apply]
  rw [sum_comm]
  simp [sum_sub_distrib,atomAt]

theorem charge_mass (X Y : Fin R → Grid n d) : Time.mass (charge X Y) ≤ 2*R := by
  simp only [Time.mass,charge,Finset.sum_apply]
  refine le_trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _) ?_
  rw [sum_comm]
  have hh := sum_le_sum (s:=univ) fun i _ => mass_sub_points (X i) (Y i)
  simpa only [Time.mass,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,mul_comm (R:ℝ)] using hh

theorem occur (hx : Function.Injective X) (x : Grid n d) : |∑ i, atomAt (X i) x| ≤ 1 := by
  by_cases he : ∃ i, X i = x
  · obtain ⟨i,rfl⟩ := he
    simp [atomAt,hx.eq_iff]
  simp [atomAt,show ∀ i, X i ≠ x from not_exists.mp he]

theorem charge_sq (hx : Function.Injective X) (hy : Function.Injective Y) :
    ∑ x, charge X Y x ^ 2 ≤ 4*R := by
  have ht (x : Grid n d) : |charge X Y x| ≤ 2 := by
    simp only [charge,Finset.sum_apply,Pi.sub_apply,sum_sub_distrib]
    exact (abs_sub _ _).trans (by linarith only [occur hx x,occur hy x])
  have he (x : Grid n d) : charge X Y x ^ 2 ≤ 2*|charge X Y x| := by
    rw [← sq_abs,sq]
    exact mul_le_mul_of_nonneg_right (ht x) (abs_nonneg _)
  refine (sum_le_sum fun x _ => he x).trans ?_
  rw [← Finset.mul_sum]
  change 2 * Time.mass (charge X Y) ≤ _
  linarith only [charge_mass X Y]

theorem segment (hx : Function.Injective X) (j : Fin n) (f : Profile n d) :
    ∑ i, bondAt f f (X i) (step j (X i)) ≤ dir f f := by
  have he : ∑ i, bondAt f f (X i) (step j (X i)) =
      ∑ x ∈ univ.image X, bondAt f f x (step j x) :=
    by rw [sum_image hx.injOn]
  rw [he]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => bond_nonneg ..)) ?_
  exact single_le_sum (f:=fun a : Fin n => ∑ x, bondAt f f x (step a x))
    (fun _ _ => sum_nonneg fun _ _ => bond_nonneg ..) (mem_univ j)

def Parallel (j : Fin n) (X Y : Fin R → Grid n d) :=
  (∀ i, Y i = step j (X i)) ∨ (∀ i, X i = step j (Y i))

theorem budget (hx : Function.Injective X) (hy : Function.Injective Y)
    {j : Fin n} (h : Parallel j X Y) {f : Profile n d} (hf : lap f = charge X Y) :
    dir f f ≤ R := by
  have he : dir f f = ∑ i, (f (X i) - f (Y i)) := by
    rw [← lap_apply,hf]
    simp only [charge,Finset.sum_apply,Pi.sub_apply,Finset.sum_mul]
    rw [sum_comm]
    simp [sub_mul,sum_sub_distrib,atomAt,ite_mul]
  have hh : ∑ i, bondAt f f (X i) (Y i) ≤ dir f f := by
    rcases h with h|h
    · simp only [h]; exact segment hx j f
    simpa only [h,bond_rev f f (step j _)] using segment hy j f
  have hs := sum_le_sum (s:=univ) fun (i : Fin R) _ =>
    show 2 * (f (X i) - f (Y i)) ≤ bondAt f f (X i) (Y i) + 1 by
      rw [bondAt]; linarith only [sq_nonneg (f (X i)-f (Y i)-1)]
  rw [← Finset.mul_sum,← he,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,
    mul_one] at hs
  linarith only [hh,hs]

end Far
end Crystal
end Plaquette
