module

public import Plaquette.MolCellTotal
public import Plaquette.CellPrice
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A uniform bound for the one-vertex exponent and the four-site energy. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {J : Type} [Fintype J] [DecidableEq J]
open scoped Kronecker

variable {l : Levels} {d U : ℝ}

variable {M : Tag J → Rep κ} {i j : Tag J} {A B : Op Orb} {X Y : Sq κ}

open Beads
variable {q : Twins.Mix} {r t γ w a b c u v s δ ε : ℝ} {p n : ℕ} {f : ℕ → Tag J}
  {D : Finset (Tag J)} {Y₁ Y₂ : Double J} {z : Seen (Tag J)}
  {E : Corner (Deck J) κ} {H : Sq κ}

variable {β g : ℝ}

def blockPrice := 2*‖Seven.repulsion.mat‖ + ‖Seven.arms.mat‖ + 2*‖Seven.hub.mat‖ +
  1*‖Seven.diagonals.mat‖ + 1*‖Seven.corners.mat‖ + 1*‖Seven.auxiliary.mat‖ + 13

theorem blockPrice_pos : 0 < blockPrice := by unfold blockPrice; positivity

theorem base_cost (h : Matches l U d) : ‖base l U d‖ ≤ blockPrice := by
  have hr : Seven.rad ≤ 0.001 := by norm_num [Seven.rad]
  have ha : |U/2| ≤ 2 := by
    rw [← h.first,abs_le]
    constructor <;> linarith [abs_le.mp l.box.rep]
  have hb : |l.t| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp l.box.endpt]
  have hc : |d| ≤ 1 := by
    rw [← h.second,abs_le]
    constructor <;> linarith [abs_le.mp l.box.dia]
  have hd : |l.μ| ≤ 1 := l.box.pot.trans (by linarith)
  have he : |l.α| ≤ 1 := l.box.aux.trans (by linarith)
  have hg : |l.data.E| ≤ 13 := by
    have d := abs_le.mp l.data.u.close6.energy
    unfold Seven.star at d
    rw [abs_le]
    constructor <;> linarith only [d.1,d.2]
  have k := by_scale hg (norm_one (α:=Op Orb)).le
  rw [mul_one] at k
  rw [base,Seven.Prism.energy,Seven.h]
  exact minus_cap (plus_cap (plus_cap (plus_cap (plus_cap (plus_cap (by_scale ha le_rfl)
    le_rfl) (by_scale hb le_rfl)) (by_scale hc le_rfl)) (by_scale hd le_rfl))
    (by_scale he le_rfl)) k

omit [DecidableEq J] in
theorem core_cost (M : Tag J → Rep κ) (h : Matches l U d) :
    ‖core M l U d‖ ≤ Fintype.card (Tag J) * blockPrice :=
  sum_norm fun i => (embedded_norm (M i).atSite (fun _ => ((M i).tr _).symm) _).trans (base_cost h)


theorem cross_cost (J : Type) [Fintype J] [DecidableEq J] [Nonempty J]
    (h : Twins.Range t q w r γ) :
    ‖engine J t (t*q.v) γ‖ ≤ pop J * 3000 := by
  have ht : |t/2| ≤ 70 := by rw [abs_le];constructor <;> linarith [h.high,h.cap]
  have hq : |t*q.v| ≤ 200 := by
    rw [abs_le];constructor <;> nlinarith [h.high,h.cap,q.length.1,q.length.2]
  have hv : |t+t*q.v| ≤ 400 := (abs_add_le ..).trans (by
    rw [abs_of_pos (show 0 < t by linarith [h.high])];linarith [h.cap])
  have hγ : |γ| ≤ 1 := by linarith [h.inside]
  have h₁ : |(t+t*q.v)*γ| ≤ 400 := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hγ).trans hv
  have h₂ : |(t+t*q.v)*γ^2| ≤ 400 := by
    rw [sq,← mul_assoc,abs_mul];exact (mul_le_of_le_one_right (abs_nonneg _) hγ).trans h₁
  have u := fun b => (norm_group J b _).trans norm_up
  have v := fun b => (norm_group J b _).trans norm_down
  have z := fun b => (norm_group J b _).trans norm_axial
  rw [engine,Crown.cross,group_tr,group_tr,up_tr]
  refine by_scale (abs_of_pos (pop_pos J)).le ?_
  exact (minus_cap (plus_cap (minus_cap (by_scale ht (plus_cap
    (product_le (u false) (v true)) (product_le (v false) (u true))))
    (by_scale hq (product_le (z false) (z true)))) (by_scale h₁ (plus_cap (z false) (z true))))
    (by_scale h₂ (norm_one (α:=Double J)).le)).trans (by norm_num)


theorem oven_cost (J : Type) [Fintype J] [DecidableEq J] [Nonempty J]
    (h : Twins.Range t q w r γ) : ‖Twins.oven J t q γ‖ ≤ enginePrice J := by
  have ha : |t*(1-q.j)/8| ≤ 100 := by
    rw [abs_le];constructor <;> nlinarith [h.high,h.cap,q.pair.1,q.pair.2]
  have hb : |t*(q.v-q.w)/4| ≤ 100 := by
    rw [abs_le];constructor <;> nlinarith [h.high,h.cap,q.length.1,q.length.2,q.stagger.1,q.stagger.2]
  have u : ‖liftDiff J‖ ≤ 2 := (minus_cap ((norm_group ..).trans norm_up)
    ((norm_group ..).trans norm_up)).trans (by norm_num)
  have v : ‖axDiff J‖ ≤ 2 := (minus_cap ((norm_group ..).trans norm_axial)
    ((norm_group ..).trans norm_axial)).trans (by norm_num)
  have d (X : Double J) (e : ‖X‖ ≤ 2) : ‖square X‖ ≤ 4 :=
    (product_le ((norm_tr _).le.trans e) e).trans (by norm_num)
  rw [Twins.oven]
  exact (plus_cap (cross_cost J h) (by_scale (abs_of_pos (pop_pos J)).le
    (minus_cap (by_scale ha (plus_cap (d _ u) (d _ ((norm_tr _).le.trans u))))
      (by_scale hb (d _ v))))).trans (by unfold enginePrice;linarith only [pop_pos J])

end Cellar

end Mol
end Plaquette
