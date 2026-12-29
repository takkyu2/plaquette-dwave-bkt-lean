module

public import Plaquette.Vertices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! The local chemical potential, on-site repulsion and all hopping
signs under the real particle-hole transformation. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Crystal
open Tensor Local Plaquette.Lattice Mirror
set_option synthInstance.maxSize 4096


variable {n d M : ℕ}


variable {ι : Type} [Fintype ι] [DecidableEq ι] (e : Orb ↪ ι) (p : Bool)

theorem num_installed (i : Orb) :
    (install e p).atSite (number i) = if p then 1-number (e i) else number (e i) := by
  rw [← occupancy Fin.val,map_mul,← show act1 false i = create Fin.val i from rfl,
    act_tr,install_act,install_act]
  cases p
  · exact occupancy order _
  · exact vacancy order _

def hubAt (i j : Orb) : Op Orb :=
  number i + number j - (2:ℝ) • (number i * number j)

theorem hub_installed (i j : Orb) :
    (install e p).atSite (hubAt i j) = hub (e i) (e j) := by
  rw [hubAt,map_sub,map_add,map_smul,map_mul,num_installed,num_installed,hub]
  cases p
  · rfl
  · simp only [ite_true,sub_mul,mul_sub,mul_one,one_mul]
    module

theorem hop_installed {i j : Orb} (h : i ≠ j) :
    (install e p).atSite (hop Fin.val i j) =
      if p then -(hop order (e j) (e i)) else hop order (e i) (e j) := by
  change (install e p).atSite (act1 false i * act1 true j) = _
  rw [map_mul,install_act,install_act]
  cases p
  · rfl
  · exact anti_mode true false (e.injective.ne h)

theorem both_installed {i j : Fin 4} (h : i ≠ j) :
    (install e p).atSite (both (transfer2 i j).mat) =
      polarity p • ∑ b, corrHop (e (slot i b)) (e (slot j b)) := by
  have he (s : Bool) : slot i s ≠ slot j s :=
    fun hh => h (congrArg Prod.fst (show (i,s) = (j,s) from slot_injective hh))
  rw [both,tr2_flip,tr2_eq,tr2_eq,map_add,map_sum,map_sum,← sum_add_distrib,smul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [hop_installed _ _ (he s).symm,hop_installed _ _ (he s),corrHop]
  cases p <;> simp [polarity]
  abel

theorem repulsion :
    (install e p).atSite ((2:ℝ) • doubles.mat - electrons.mat) =
      -∑ i, hub (e (slot i false)) (e (slot i true)) := by
  have h : (2:ℝ) • doubles.mat - electrons.mat =
      -∑ i, hubAt (slot i false) (slot i true) := by
    simp only [doubles_eq,electrons_eq,hubAt,sum_sub_distrib,← smul_sum,neg_sub]
  rw [h,map_neg,map_sum]
  simp only [hub_installed]

theorem square_formula (δ : ℝ) :
    (install e p).atSite (localH 2 δ 1) =
    -((∑ i, hub (e (slot i false)) (e (slot i true))) +
      ∑ j : Fin 4 ⊕ Fin 2, ∑ b, (polarity p * (Sum.elim (fun _ => 1) (fun _ => δ) j)) •
        corrHop (e (slot (ends j).1 b)) (e (slot (ends j).2 b))) := by
  have hh : localH 2 δ 1 =
      ((2:ℝ) • doubles.mat - electrons.mat) + unitEdges.mat + δ • diagEdges.mat := by
    rw [localH,bare,one_smul]
    abel
  rw [hh,map_add,map_add,map_smul,repulsion,unit_eq,diag_eq,map_neg,map_neg,map_sum,
    map_add,Fintype.sum_sum_type,Fin.sum_univ_two]
  have hf (i : Fin 4) : i ≠ i+1 := (ends_ne (.inl i))
  simp only [Sum.elim_inl,Sum.elim_inr,ends,mul_one,both_installed _ _ (hf _),
    both_installed _ _ (show (0:Fin 4) ≠ 2 by decide),
    both_installed _ _ (show (1:Fin 4) ≠ 3 by decide),
    smul_sum,smul_add,smul_smul,mul_comm δ (polarity p),smul_neg]
  abel

end Crystal
end Plaquette
