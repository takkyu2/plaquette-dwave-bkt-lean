module

public import Plaquette.OpticMark
public import Plaquette.CrownNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Width of the isolated seven-site generator in any ambient electronic algebra. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open Matrix Tensor Plaquette.Lattice
open scoped Plaquette.Seven Matrix.Norms.L2Operator
namespace Optic
open Real
set_option synthInstance.maxSize 4096

open Time
open Mol.Cellar
variable {κ I E : Type} [Fintype κ] [DecidableEq κ] [DecidableEq I] [Fintype E]
variable {G : Fabric κ I E} (F : G.Transfer)

theorem real_norm [Nonempty κ] {A : Sq κ} {w : ℝ} (h : A.IsSymm) (hc : Bound A w)
    (hp : 0 ≤ w) : ‖A‖ ≤ w := by
  refine (change_basis h _).trans ?_
  rw [fourier_base,l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg hp]
  intro j
  rw [Real.norm_eq_abs,abs_le]
  have ha := hc.quad (mode h j)
  have hb := hc.neg.quad (mode h j)
  rw [neg_mulVec,dotProduct_neg] at hb
  rw [mode_eigen,dotProduct_smul,smul_eq_mul,mode_norm,mul_one,mul_one] at ha hb
  exact ⟨neg_le.mp hb,ha⟩

open Seven in
theorem norm_core : ‖Seven.core‖ ≤ 70 := by
  refine real_norm (h_symm ..) ?_ (by norm_num)
  have ha : Bound arms.mat 16 := by
    simp only [arms,Rule.add]
    exact (((link_cap _ _).add (link_cap _ _)).add
      ((link_cap _ _).add (link_cap _ _))).mono (by norm_num)
  unfold Seven.core Seven.h
  exact ((((((rep_cap.smul _).add ha).add (hub_cap.smul _)).add
    (diag_cap.smul _)).add (pot_cap.smul _)).add (aux_cap.smul _)).mono (by norm_num)

theorem small_base (l : Levels) : ‖localK l‖ ≤ 100 := by
  have hm := real_norm ((Seven.h_symm ..).sub (show Seven.core.IsSymm from Seven.h_symm ..))
    l.box.change (by norm_num)
  have hn := plus_cap hm norm_core
  rw [sub_add_cancel] at hn
  have hg : |l.data.E| ≤ 13 := by
    have d := abs_le.mp l.data.u.close6.energy
    unfold Seven.star at d
    rw [abs_le]
    constructor <;> linarith only [d.1,d.2]
  have hh : ‖l.data.E • (1:Op Orb)‖ ≤ 13 := by
    rw [norm_smul,Real.norm_eq_abs,norm_one,mul_one]
    exact hg
  exact (minus_cap hn hh).trans (by norm_num)

theorem local_width (G : Fabric κ I E) (i : I) : ‖G.localH i‖ ≤ 100 :=
  (Crown.embedded_norm (G.site i).atSite (fun _ => ((G.site i).tr _).symm) _).trans
    (small_base G.lvl)

end Optic
end Mol
end Plaquette
