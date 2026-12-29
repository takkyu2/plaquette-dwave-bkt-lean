module

public import Plaquette.FrostBound
public import Plaquette.RimeGain
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! One row of the two-molecule source at the sharper angular cost. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mol.Dimer.Fold.Frost
open Matrix Tensor Plaquette.Lattice Surface Crystal Mirror Surface.Bins Mol.Optic
open scoped Plaquette.Seven Kronecker Matrix.Norms.L2Operator
set_option synthInstance.maxSize 4096
variable {n d R K N m : ℕ} {g β δ : ℝ} {X ι κ : Type}
    [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable (S : Solid n) (hd : 0 < d) (he : Even d) (hg : 0 < g) (w : Window K m δ β)
  (a : Fin n) (b : Cycle d)
set_option maxHeartbeats 1000000

theorem single_charge :
    Rose.Charge (cut S hd he hg w a b)
      (fun _ : Unit => Tide.attenuate (probe S.l δ K m)) (dial S hd he hg w a b) unitCharge where
  unit i := by cases h : i.2.1 <;> norm_num [unitCharge,h,Mol.polarity]
  swap _ := Tide.attenuate_swap (c:=unitCharge) (charged S.l δ (0 : Fin 1))
  shift k i := near S a g δ k i

include he hg w in
theorem one_bound (hb : 0 < β)
    (ht : 1000 ≤ K*Optic.unit m δ*g^2*Flow.length d^(n-2))
    (hu : 0.0007 ≤ Q S hd g β δ K m (spread n d)) :
    1/10^44*g^2*Flow.length d^(n-2) ≤
      Mirror.response β (twistZ (S.physical d g) a b g S.ξ S.ζ β) := by
  have ht' := mul_pos (mul_pos w.npos w.mesh.upos) (sq_pos_of_pos hg)
  obtain ⟨r,h⟩ := Tide.row S.lower ht' (by linarith only [ht])
  apply h.force ht' hb (by linarith only [mul_le_mul_of_nonneg_right w.total (sq_nonneg g)])
  obtain ⟨k,rfl⟩ : ∃ k : Cycle d, b = k+1 := ⟨b-1,by abel⟩
  have hs := (S.transfer hd).total_sym g
  have hz := Z_pos S hd g β
  have hp : Tide.BlockPrice (Tide.attenuate (probe S.l δ K m)) (rent S.l m δ)
      (Optic.metric δ S.ξ S.ζ g) (1/100) 1 r n d :=
    h.block ((price_bound S w.mesh w.many hg).trans (by norm_num)) (rent_nn ..) fun i => (budget_eq _ w.mesh w.many i).le
  rw [← reading S hd] at hu
  exact Rose.single_stiffness (cut S hd he hg w) invol
    (Tide.attenuate_flip (flip S.l δ K m))
    (uniform_on S hd _ hs hz w w.many id) hp S.lower a
    (single_charge S hd he hg w a (k+1))
    (loss S hd he hg a (k+1) hb) (twist S hd he hg w a (k+1))
    (by norm_num [Tide.threshold]) (h.signal (Or.inr ⟨hu,ht⟩))

end Mol.Dimer.Fold.Frost
end Plaquette
