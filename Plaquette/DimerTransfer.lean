module

public import Plaquette.DimerSolid
public import Plaquette.DimerPortLocal
public import Plaquette.FabricFull
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Insert the complete hopping of the two-molecule crystal in the electronic variational estimates. -/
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


namespace Solid
variable (S : Solid n)


theorem attenuated_error (e : Link n d) :
    ‖attenuation S.ζ e • tunnel (src e) (dst e) S.ξ - beam (seat (src e)) (seat (dst e))‖ ≤
      44*S.ξ + 16*S.ζ := by
  let X := beam (seat (src e)) (seat (dst e))
  let Y := tunnel (src e) (dst e) S.ξ
  have hm : ‖attenuation S.ζ e • (Y-X)‖ ≤ 44*S.ξ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (S.atten_le e)).trans
      (tunnel_diff _ _ S.complement.1.le)
  have hs : ‖(attenuation S.ζ e-1) • X‖ ≤ 16*S.ζ := by
    rw [norm_smul,Real.norm_eq_abs,mul_comm]
    exact mul_le_mul (short_beam ..) (S.atten_close e) (abs_nonneg _) (by norm_num)
  rw [show attenuation S.ζ e • tunnel (src e) (dst e) S.ξ - beam (seat (src e)) (seat (dst e)) =
      attenuation S.ζ e • (Y-X) + (attenuation S.ζ e-1) • X by unfold X Y; module]
  exact plus_cap hm hs

variable (hd : 0 < d)

theorem small (e : Link n d) :
    ‖hop S.r S.ξ S.ζ e - (S.data hd).net.T e‖ ≤ 10^(-30:ℤ) := by
  change ‖coefficient S.r e • _ - coefficient S.r e • beam (seat (src e)) (seat (dst e))‖ ≤ _
  rw [← smul_sub,norm_smul,Real.norm_eq_abs]
  have hc : |coefficient S.r e| ≤ 2 := (S.data hd).amplitude e
  refine (mul_le_mul hc (S.attenuated_error e) (norm_nonneg _) (by norm_num)).trans ?_
  have hh := S.complement.2
  have hz := S.off.2
  norm_num at hh hz ⊢
  linarith only [hh,hz]

def transfer : (S.data hd).net.Transfer where
  hop := fun e => hop S.r S.ξ S.ζ e
  symm := fun e => ((tunnel_sym (distinct e) S.ξ).smul _).smul _
  rows := S.hop_rows hd
  near := by
    intro e i hi X
    rw [Fabric.at_end,not_or] at hi
    exact ((tunnel_far (i:=src e) (j:=dst e) (z:=i) hi.1 hi.2 S.ξ X).smul_right _).smul_right _
  clear := by
    intro e
    change Duo.oneP (seat (src e)) S.l * hop S.r S.ξ S.ζ e * Duo.oneP (seat (src e)) S.l = _
    simp only [hop,Matrix.mul_smul,Matrix.smul_mul,tunnel_clear (distinct e),smul_zero]
  small := S.small hd
  localize := by
    intro e B h
    exact ((tunnel_comm (B:=B) (i:=src e) (j:=dst e)
      (h _ ((Fabric.at_end _ _ _).mpr (Or.inl rfl)))
      (h _ ((Fabric.at_end _ _ _).mpr (Or.inr rfl))) S.ξ).smul_left _).smul_left _

def baseline (d : ℕ) : ℝ := Fintype.card (Index n d) * S.l.data.E

theorem placed (i : Index n d) :
    (S.data hd).net.localH i = (raw i).atSite
      (core S.l.U S.l.d S.l.μ S.l.t S.l.α (paint i.1) i.2) - S.l.data.E • (1 : Sq (Box n d)) := by
  change (seat i).atSite (base S.l S.l.U S.l.d) = _
  rw [base,Seven.Prism.energy,map_sub,map_smul,map_one,seat_h]

theorem total (g : ℝ) : (S.transfer hd).total g =
    h n d S.l.U S.l.d S.l.μ S.l.t S.l.α S.r S.ξ S.ζ g -
      S.baseline d • (1 : Sq (Box n d)) := by
  rw [Fabric.Transfer.total,Fabric.initial,h,h0,← sub_add_eq_add_sub]
  simp only [S.placed hd,sum_sub_distrib,← Finset.sum_smul,sum_const,card_univ,nsmul_eq_mul,
    baseline]
  rfl

end Solid

end Dimer
end Mol
end Plaquette
