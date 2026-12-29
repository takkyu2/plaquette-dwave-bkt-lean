module

public import Plaquette.FabricMatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! The first commutator of the residual transfer requires either two high projections or a small coefficient. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

namespace Fabric
variable {κ I E : Type} [Fintype κ] [DecidableEq κ] [DecidableEq I]
    [Fintype E] (G : Fabric κ I E)

namespace Transfer
variable {G} (F : G.Transfer)

variable [Fintype I]
def residualBond (e : E) := G.R e + F.diff e

omit [Fintype I] in
theorem small_diff (e : E) : ‖F.diff e‖ ≤ 10^(-30:ℤ) := F.small e

omit [Fintype I] in
theorem hop_norm (e : E) : ‖F.hop e‖ ≤ 33 := by
  have h := norm_sub_norm_le (F.hop e) (G.T e)
  have h' := F.small e
  norm_num at h'
  linarith only [h,h',G.T_norm e]

variable {p : I → ℝ} {μ : Sq κ →ₗ[ℝ] ℝ} {u : ℝ} (h : Law μ)
  (hu : 0 ≤ u) (hc : G.Cold μ u) (hp : ∀ i, |p i| ≤ 1)

theorem residual_off (p : I → ℝ) (e : E) :
    G.P e * lie (G.bend p) (lie (G.R e) (G.pole p)) * G.P e = 0 := by
  have hh : Commute (G.P e) (G.pole p) := G.pair_patch _ _ _
  have hl : G.P e * lie (G.R e) (G.pole p) = 0 := by
    rw [lie,mul_sub,← Matrix.mul_assoc,G.PR,← Matrix.mul_assoc,hh.eq,
      Matrix.mul_assoc,G.PR,mul_zero,zero_mul,sub_zero]
  have hr : lie (G.R e) (G.pole p) * G.P e = 0 := by
    rw [lie,sub_mul,Matrix.mul_assoc,hh.symm.eq,← Matrix.mul_assoc,G.RP,
      Matrix.mul_assoc,G.RP,zero_mul,mul_zero,sub_zero]
  rw [lie,mul_sub,sub_mul,Matrix.mul_assoc,Matrix.mul_assoc,hr,mul_zero,mul_zero,
    ← Matrix.mul_assoc (G.P e) (lie _ _),hl,zero_mul,zero_mul,sub_zero]

theorem two_poles {B : Sq κ} (hp : ∀ i, |p i| ≤ 1) (e : E) (hb : G.On (G.ends e) B) :
    ‖double B (G.pole p)‖ ≤ 4*‖B‖ := by
  have hl := (hb.inner_pole p).pole_norm hp
  have hr := hb.inner_norm hp
  rw [ends_card,Nat.cast_ofNat] at hl hr
  unfold double
  linarith only [hl,hr]

include h hu hc hp
theorem linear (e : E) :
    |μ (double (F.residualBond e) (G.pole p))| ≤ 800*u^2 + 8*10^(-30:ℤ)*u := by
  have hq : Commute (1-G.P e) (G.pole p) :=
    (Commute.one_left _).sub_left (G.pair_patch _ _ _)
  have hr : (1-G.P e) * double (G.R e) (G.pole p) * (1-G.P e) =
      double (G.R e) (G.pole p) := by rw [double,lie_clip hq,lie_clip' hq,G.RQ]
  have ha : |μ (double (G.R e) (G.pole p))| ≤ 2*u^2*400 := by
    apply (h.tail_self (G.P_proj e).compl hr).trans
    apply mul_le_mul _ ((two_poles hp _ (G.on_R e)).trans
      (by linarith only [G.R_norm e])) (norm_nonneg _) (by positivity)
    exact (G.q_pair h e).trans ((add_le_add (hc _) (hc _)).trans_eq (two_mul _).symm)
  have ht : Commute (G.gate (G.left e)) (G.pole p) := G.gate_patch _ _ _
  have hx : G.gate (G.left e) * double (F.diff e) (G.pole p) * G.gate (G.left e) = 0 := by
    rw [double,lie_clip ht,lie_clip' ht,F.diff_clear,zero_lie,lie_zero]
  have hl : Real.sqrt (μ (1-G.gate (G.left e))) ≤ u := Real.sqrt_le_iff.mpr ⟨hu,hc _⟩
  have hy := (h.tail_miss (G.gate_proj _) hx).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 2))
      ((two_poles hp _ (F.diff_on e)).trans (mul_le_mul_of_nonneg_left (F.small_diff e)
        (by norm_num))) (norm_nonneg _) (by positivity))
  rw [residualBond,double,lie_both,lie_add,map_add]
  exact (abs_add_le _ _).trans ((add_le_add ha hy).trans_eq (by ring))


end Transfer

end Fabric
end Mol
end Plaquette
