module

public import Plaquette.SevenMirror
public import Plaquette.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Spin-resolved particle counts and invariance of each joint number sector. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seven
open Tensor Matrix

def oneSpin (b : Bool) (i : Orb) : ℝ := if i.val / 7 = b.toNat then 1 else 0
def nSpin (b : Bool) (s : Fock Orb) : ℝ := charge (oneSpin b) s
def total (s : Fock Orb) : ℝ := (s.card : ℝ)

theorem spin_at (b t : Bool) (i : Fin 7) :
    oneSpin b (slot i t) = if t = b then 1 else 0 := by
  have hi := Nat.div_eq_of_lt i.isLt
  cases b <;> cases t <;> simp [oneSpin,slot,Nat.add_div_right,hi]

theorem total_eq (s : Fock Orb) : total s = nSpin false s + nSpin true s := by
  have h (i : Orb) : oneSpin false i + oneSpin true i = 1 := by
    unfold oneSpin
    simp only [Bool.toNat_false,Bool.toNat_true]
    split_ifs <;> first | omega | norm_num
  unfold total nSpin charge
  rw [← sum_add_distrib]
  simp [h]

theorem full (b : Bool) : Matrix.diagonal (nSpin b) = ∑ i, number (slot i b) := by
  have h (s : Fock Orb) :
      nSpin b s = ∑ i : Fin 7, if slot i b ∈ s then (1:ℝ) else 0 := by
    let E : (Fin 7 × Bool) ≃ Orb := Equiv.ofBijective (Function.uncurry slot)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨slot_injective,by simp [Orb]⟩)
    unfold nSpin charge
    have g : ∑ i ∈ s, oneSpin b i = ∑ i, if i ∈ s then oneSpin b i else 0 := by
      rw [← sum_filter]; simp
    rw [g,← Equiv.sum_comp E,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    rw [Fintype.sum_bool]
    change (if slot i true ∈ s then oneSpin b (slot i true) else 0) +
        (if slot i false ∈ s then oneSpin b (slot i false) else 0) = _
    cases b <;> simp [spin_at]
  ext s t
  rw [Matrix.sum_apply]
  by_cases e : s = t
  · subst t; simp [number,h]
  · simp [number,diagonal_apply_ne _ e]

theorem ph_count (b : Bool) :
    particleHole.push (diagonal (nSpin b)) = (7:ℝ) • (1 : Op Orb) - diagonal (nSpin b) := by
  rw [full,map_sum]
  simp only [symmetric_num,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin]
  rw [Equiv.sum_comp exchange (fun j => number (slot j b))]
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  norm_num

theorem ph_total : particleHole.push (diagonal total) =
    (14:ℝ) • (1 : Op Orb) - diagonal total := by
  have e : diagonal total = diagonal (nSpin false) + diagonal (nSpin true) := by
    rw [diagonal_add]
    apply congrArg diagonal
    exact funext total_eq
  rw [e,map_add,ph_count,ph_count]
  module

theorem link_shift (b : Bool) (i j : Fin 7) : Shift (nSpin b) (link i j).mat 0 := by
  have h (i j : Fin 7) : Shift (nSpin b) (transfer2 i j).mat 0 := by
    rw [tr2_eq]
    refine Shift.sum fun t _ => ?_
    have u := hop_shift Fin.val (oneSpin b) (slot j t) (slot i t)
    rw [spin_at,spin_at,sub_self] at u
    exact u
  rw [link,Rule.times_mat]
  exact ((h i j).add (h j i)).smul _

theorem spin_shift (b : Bool) (U d μ t α : ℝ) : Shift (nSpin b) (h U d μ t α) 0 := by
  have n := number_shift (oneSpin b)
  have p : Shift (nSpin b) repulsion.mat 0 := by
    rw [repulsion_eq]
    refine Shift.sum fun i _ => ?_
    rw [sub_eq_add_neg,← neg_one_smul ℝ]
    have a := n (slot i false)
    have f := n (slot i true)
    have g := a.mul f
    rw [add_zero] at g
    exact ((g.smul (2:ℝ)).add ((a.add f).smul (-1)))
  have a (i : Fin 7) : Shift (nSpin b) (nSite i).mat 0 := by
    rw [nSite_eq]
    exact (n _).add (n _)
  simp only [h,arms,hub,diagonals,corners,auxiliary,Rule.add,Rule.times]
  repeat' first | exact p | exact a _ | exact link_shift b _ _ | apply Shift.add | apply Shift.smul

theorem total_shift (U d μ t α : ℝ) : Shift total (h U d μ t α) 0 := by
  intro i j e
  rw [total_eq,total_eq]
  linarith only [spin_shift false U d μ t α i j e,spin_shift true U d μ t α i j e]

end Seven
end Plaquette
