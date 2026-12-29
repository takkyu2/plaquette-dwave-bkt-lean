module

public import Plaquette.WatchMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! Double commutator of the actual normalized zero mode via the microscopic virial estimate. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

namespace Dimer
open Crystal Mirror
open Crystal (step)
set_option synthInstance.maxSize 4096
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n d : ℕ}


namespace Fold
open Surface
open Crystal (step)
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Surface.Bins Mol.Optic Time
variable {N m : ℕ} {β δ g : ℝ} {I J : Type}


open Crystal.Light (vol vol_pos)

def spread (n d : ℕ) : Grid n d → ℝ := fun _ => (vol n d)⁻¹

theorem spread_mass : Time.mass (spread n d) = 1 := by
  simp only [Time.mass,spread,abs_of_pos (inv_pos.mpr (vol_pos n d)),sum_const,
    card_univ,nsmul_eq_mul]
  exact mul_inv_cancel₀ (vol_pos n d).ne'

variable [Nonempty κ] (A : ArrayData κ n d) (F : A.net.Transfer)

theorem global_cost (g β : ℝ) {p : Index n d → ℝ} (hp : ∀ i, |p i| ≤ 1) (e : Link n d) :
    F.avg g β (A.net.cost p e) ≤ 110000 := by
  have hx : ‖A.net.W e‖ ≤ 25600 := by
    rw [← A.net.PTX]
    exact (product_le (product_le (short (A.net.P_proj e)) (A.net.T_norm e))
      (A.net.X_norm e)).trans (by norm_num)
  refine (le_abs_self _).trans (((F.law _ _).bound _).trans
    ((((A.net.on_W e).outer_pole p).pole_norm hp).trans ?_))
  have ht := (A.net.on_W e).pole_norm hp
  rw [A.net.ends_card] at ht ⊢
  norm_num at ht ⊢
  linarith only [hx,ht]

theorem global_double (hg : 0 < g) (hi : g ≤ 10^(-60:ℤ)) (hb : 0 < β)
    (hc : 1 ≤ β*g^2) :
    F.avg g β (double (F.total g) (A.test g (fun _ => 1))) ≤
      10^8*g^2*vol n d := by
  have hv (i : Index n d) : |flatten (fun _ => (1:ℝ)) i| ≤ 1 := by norm_num [flatten]
  have hm : (Fintype.card (Index n d):ℝ) = vol n d * 2 := by simp [Index,vol]
  have hh := (abs_le.mp (F.virial (F.law g β) hg.le hi (F.cold hg.le hb hc) hv)).2
  have ht := A.net.edge_count
  rw [hm] at ht
  have he := sum_le_sum (s:=univ) fun e _ => global_cost A F g β hv e
  rw [sum_const,nsmul_eq_mul,card_univ] at he
  norm_num only at hh
  rw [ArrayData.test]
  linarith only [hh,mul_le_mul_of_nonneg_right ht (sq_nonneg g),
    mul_le_mul_of_nonneg_left he (sq_nonneg g),mul_pos (vol_pos n d) (sq_pos_of_pos hg)]

theorem spread_double (hg : 0 < g) (hi : g ≤ 10^(-60:ℤ)) (hb : 0 < β)
    (hc : 1 ≤ β*g^2) :
    F.avg g β (double (F.total g) (mix (spread n d) (A.adjust g))) ≤
      10^8*g^2 / vol n d := by
  have hp := vol_pos n d
  have hx : mix (spread n d) (A.adjust g) = (vol n d)⁻¹ • A.test g (fun _ => 1) := by
    rw [← A.test_mix]
    simp only [mix,spread,one_smul,Finset.smul_sum]
  rw [hx,double,lie_smul,lie_scale,lie_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  field_simp
  exact (global_double A F hg hi hb hc).trans_eq (by ring)

end Fold


end Dimer
end Mol
end Plaquette
