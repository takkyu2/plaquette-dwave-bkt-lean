module

public import Plaquette.MolAlcoveLinks
public import Plaquette.MolAlcoveTight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! The unshifted molecular crystal and the deformed physical bonds in the same charge sector. -/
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
variable {τ : Type} [Fintype τ] [DecidableEq τ] {n r m : ℕ}
    {l : Levels} {U d β g b : ℝ} {j k : ℤ}
    {f : Amplify (Space n r m) τ} {V : Bond n → Sq τ} {Y : Sq τ}

open Mol.Cellar.Wire
open Square (changeEdge twoWay)
variable {P : Tuning} {c : ℝ} {x y : Site n}

open Plaquette.Odd Net
open scoped symmDiff
variable {w a : LinkField n} {t : Bond n → ℝ}

theorem assemble (h : Cheap P r m c) (h₀ : P.γ = 0)
    (hb : Mild β (P.g*reachCost r m))
    {V : Bond n → Sq (Seam.Labels n r m)} (hf : ∀ e, Incident e (V e) (P.g * enlarged m))
    (hn : ∀ x z e, Neutral (fixture x z) (doubled n r m) P.l (V e)) :
    Crystal (doubled n r m) P.l P.U P.d β (P.g*reachCost r m)
      (Flux.home (hub P r m c) n + ∑ e, V e) := by
  refine ⟨h.matchL,hb,mul_nonneg h.pos (reach_nn ..),?_⟩
  intro x z
  refine ⟨(doubled n r m).op (weak P r m c x) + ∑ e ∈ starAt x, V e,?_,?_,?_⟩
  · refine (((doubled n r m).bound (h.weak_bound x)).add (Bound.sum
      (b:=fun _ => P.g * enlarged m) (d:=starAt x) (fun e _ => (hf e).cost))).mono ?_
    rw [sum_const,nsmul_eq_mul,reachCost,mul_add,add_le_add_iff_left,mul_left_comm P.g]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast stars_card x)
      (mul_nonneg h.pos (enlarged_nn m))
  · intro A
    have hw : Commute ((∑ e, V e) - ∑ e ∈ starAt x, V e)
        ((localRep x z).atSite A) := by
      rw [← sum_sdiff_eq_sub (subset_univ _)]
      exact Commute.sum_left _ _ _ fun e he => (hf e).far x (mem_sdiff.mp he).2 z A
    have hc := home_cut P h.enough c x z A
    rw [Seam.seat,Seam.retain,smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul] at hc
    change Commute (_ - (localRep x z).atSite (Mol.base P.l P.U P.d) - _)
      ((localRep x z).atSite A)
    convert hc.add_left hw using 1
    abel
  have he : detune P r m x = 0 := by simp [detune,Mol.Track.chemical,bias,h₀]
  rw [weak,he,zero_add]
  exact (inner _ _ x z P h.enough c).add (Neutral.sum fun e _ => hn x z e)

theorem real_sector (h : Cheap P r m c) (h₀ : P.γ = 0)
    (hb : Mild β (P.g*reachCost r m))
    (hf : ∀ e, Incident e (changeEdge (hub P r m c) w a e) (t e * (P.g*(enlarged m/2))))
    (ht : ∀ e, t e ≤ 1) :
    Crystal (doubled n r m) P.l P.U P.d β (P.g*reachCost r m)
      ((doubled n r m).op (H (hub P r m c) n) + ∑ e, changeEdge (hub P r m c) w a e) := by
  have he := assemble h h₀ hb (V:=fun e => (doubled n r m).op (both
      (transfer (hub P r m c) e)) + changeEdge (hub P r m c) w a e)
    (fun e => h.combined (hf e) (ht e)) (by
      intro x z e
      have ht' := outer (doubled n r m) P.l x z P c e
      rw [both,map_add,Amplify.adj]
      exact (ht'.add ht'.tr).add (varying P.l x z P c w a e))
  rw [sum_add_distrib,← add_assoc,Flux.home,← doubled_op] at he
  rw [H,map_add,map_sum,map_sum]
  rw [map_sum] at he
  exact he

end Alcove
end Mol
end Plaquette
