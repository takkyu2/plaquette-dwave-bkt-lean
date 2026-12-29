module

public import Plaquette.SpinCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Factor the partition function of the excitation penalty under fermionic locality. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


namespace Net
variable {κ I E : Type} [Fintype κ] [DecidableEq κ] [DecidableEq I]
    [Fintype E] (G : Net κ I E)


open Time

def excitations (s : Finset I) := ∑ i ∈ s, (G.site i).Q

theorem excitations_tr (s : Finset I) : (G.excitations s).IsSymm := by
  rw [IsSymm,excitations,transpose_sum]
  exact sum_congr rfl fun i _ => (G.site i).Q_proj.symm.eq

theorem excitations_off {i : I} {s : Finset I} (h : i ∉ s) (A : Op Orb) :
    Commute (G.excitations s) ((G.site i).atSite A) :=
  Commute.sum_left _ _ _ fun j hj =>
    (Commute.one_left _).sub_left ((G.outside (show j ≠ i by
      rintro rfl; contradiction)).left sieve_even A)

theorem count_trace (s : Finset I) (t : ℝ) :
    (heat (G.excitations s) t).trace =
      ((2+254*Real.exp (-t))/256)^s.card * Fintype.card κ := by
  induction s using Finset.induction with
  | empty => simp [excitations,heat]
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi,pow_succ',mul_assoc,← ih,
      show G.excitations (insert i s) = (G.site i).Q + G.excitations s from sum_insert hi,
      heat_shift (((Commute.one_right _).sub_right (G.excitations_off hi sieve)).symm)]
    exact trace_charge _ (fun A => (heat_through (G.excitations_off hi A).symm t).symm) _

theorem count_bound [Fintype I]
    (hκ : (Fintype.card κ:ℝ) = 256^(Fintype.card I)) (t : ℝ) :
    (heat (G.excitations univ) t).trace = (2+254*Real.exp (-t))^(Fintype.card I) := by
  rw [G.count_trace,hκ,card_univ,← mul_pow,div_mul_cancel₀ _ (by norm_num)]


end Net
end Lattice
end Plaquette
