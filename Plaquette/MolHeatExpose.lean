module

public import Plaquette.MolHeatRadius
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The same local channel works after a complex modification of all intercell hopping weights. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Matrix Tensor NormedSpace
namespace Seam
open Plaquette.Odd Net
open scoped symmDiff Matrix.Norms.Operator

open Mol.Track
open Molecule (Atom Inside)
set_option synthInstance.maxSize 4096
variable {n r m : ℕ} {l : Levels} {U d g μ β τ b γ : ℝ}

open Plaquette.Track Plaquette.Mol.Cellar Plaquette.Mol.Cellar.Wire
open Molecule (viaF M)
variable {P : Tuning} {c : ℝ} {x y : Site n}


def Exposed (P : Tuning) (m r : ℕ) (H : Sq (Labels n r m)) :=
  ∀ (x : Site n) (z : Face r m), ∃ W, Bound W (P.g*reachCost r m) ∧
    ∀ B, Commute (H - (localRep x z).atSite (Mol.base P.l P.U P.d) - W)
      ((localRep x z).atSite B)

theorem Cheap.expose (h : Cheap P r m c)
    {V : Bond n → Sq (Labels n r m)} (hf : ∀ e, Incident e (V e) (P.g * enlarged m)) :
    Exposed P m r (Flux.home (hub P r m c) n + ∑ e, V e) := by
  intro x z
  refine ⟨(doubled n r m).op (weak P r m c x) + ∑ e ∈ starAt x, V e,?_,?_⟩
  · refine (((doubled n r m).bound (h.weak_bound x)).add (Bound.sum
      (b:=fun _ => P.g * enlarged m) (d:=starAt x) (fun e _ => (hf e).cost))).mono ?_
    rw [sum_const,nsmul_eq_mul,reachCost,mul_add,add_le_add_iff_left,mul_left_comm P.g]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast stars_card x)
      (mul_nonneg h.pos (enlarged_nn m))
  intro A
  have hw : Commute ((∑ e, V e) - ∑ e ∈ starAt x, V e)
      ((localRep x z).atSite A) := by
    rw [← sum_sdiff_eq_sub (subset_univ _)]
    exact Commute.sum_left _ _ _ fun e he => (hf e).far x (mem_sdiff.mp he).2 z A
  have hc := home_cut P h.enough c x z A
  rw [seat,retain,smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul] at hc
  convert hc.add_left hw using 1
  abel

variable {G : Sq (Labels n r m)} [Nonempty (Labels n r m)]

theorem Exposed.local_bound (he : Exposed P m r G) (hl : Matches P.l P.U P.d) (hp : 0 ≤ P.g)
    (hh : G.IsSymm) (hβ : 0 ≤ β) (x : Site n) :
    β * Gibbs.avg ((-β) • G) ((2:ℝ) • paycell r m P.l P.U P.d x) ≤
      Fintype.card (Face r m) * debt β (P.g*reachCost r m) := by
  rw [paycell,smul_sum,map_sum,Finset.mul_sum]
  refine le_trans (b:=∑ _ : Face r m, debt β (P.g*reachCost r m)) ?_
    (le_of_eq (by rw [sum_const,card_univ,nsmul_eq_mul]))
  refine sum_le_sum fun z _ => ?_
  obtain ⟨W,hw,hc⟩ := he x z
  rw [seat,retain,smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul]
  exact bare_cost _ hl hh hβ hw (mul_nonneg hp (reach_nn r m)) hc


end Seam
end Mol
end Plaquette
