module

public import Plaquette.WatchLayer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! A common phase scale and bounds on the electronic covariance of two arbitrary planes. -/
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


open Crystal.Layer

def spreadCost (n d : ℕ) (b : ℝ) := b⁻¹/width n d
def angle (n d : ℕ) (b : ℝ) := 10^7 * Real.sqrt (spreadCost n d b)

structure Band (n d : ℕ) (g β : ℝ) : Prop where
  side : 10^24 ≤ d
  even : Even d
  pos : 0 < g
  tiny : g ≤ 1/10^1000
  cold : Light.Aurora.start n d ≤ β*g^2
  deep : 10^28 ≤ β*g^2
  high : β*g^2 ≤ Light.vol n d / 10^20

namespace Band
variable (h : Band n d g β)
include h

theorem hd : 0 < d := by have := h.side; omega
theorem scale : 1 ≤ β*g^2 := by linarith only [h.deep]
theorem bpos : 0 < β*g^2 := by linarith only [h.scale]
theorem hb : 0 < β := pos_of_mul_pos_left h.bpos (sq_nonneg _)
theorem posCost : 0 < spreadCost n d (β*g^2) := div_pos (inv_pos.mpr h.bpos) (width_pos n d)
theorem small : spreadCost n d (β*g^2) ≤ 1/10^28 :=
  (div_le_self (inv_nonneg.mpr h.bpos.le) (width_one n d)).trans
    (by rw [← one_div];exact one_div_le_one_div_of_le (by norm_num) h.deep)

theorem turn : 0 < angle n d (β*g^2) :=
  mul_pos (by norm_num) (Real.sqrt_pos.mpr h.posCost)

theorem turn_sq : angle n d (β*g^2)^2 = 10^14*spreadCost n d (β*g^2) := by
  rw [angle,mul_pow,Real.sq_sqrt h.posCost.le]
  ring

theorem thin : angle n d (β*g^2) ≤ 1/10^7 := by
  nlinarith only [h.turn_sq,h.small]

theorem sides : 0 ≤ (β*g^2)⁻¹ := (inv_pos.mpr h.bpos).le

end Band

variable (S : Solid n) (h : Band n d g β) (w : Window N m δ β)
include h w

theorem toll_small : toll S.l m N δ S.ξ S.ζ g ≤ (β*g^2)⁻¹ := by
  rw [← one_div,le_div_iff₀ h.bpos,mul_comm]
  exact w.price S h.pos


theorem rise (a : Fin n) (i j : Cycle d) :
    Q S h.hd g β δ N m (plane a i-plane a j) ≤ spreadCost n d (β*g^2) :=
  (drop_upper a S.lower S.upper (by unfold toll;positivity)
    (spatial S h.hd h.even h.pos w.mesh w.le w.many) i j).trans
      (div_le_div_of_nonneg_right (toll_small S h w) (width_pos n d).le)

theorem fall (a : Fin n) (i j : Cycle d) :
    -spreadCost n d (β*g^2) ≤ Q S h.hd g β δ N m (plane a i-plane a j) :=
  drop_lower a S.lower S.upper h.sides (reflected w S h.hd h.even h.pos)
    (fun _ hv => clock_floor w (S.data h.hd) (S.transfer h.hd) h.pos h.tiny h.hb hv) i j

theorem covariance (a : Fin n) (i j : Cycle d) :
    0.0007 ≤ cov (Q S h.hd g β δ N m) (plane a i) (plane a j) ∧
    cov (Q S h.hd g β δ N m) (plane a i) (plane a j) ≤ 1.1 := by
  have hr := reflected w S h.hd h.even h.pos
  have hp : 0.0008 ≤ Q S h.hd g β δ N m (spread n d) :=
    long_lower (S.data h.hd) (S.transfer h.hd) w h.pos h.tiny h.hb h.scale h.high
      (S.warm_east h.hd h.even h.side h.pos h.tiny h.hb h.cold)
  have hu : Q S h.hd g β δ N m (plane a i) ≤ 1.001 :=
    long_upper (S.data h.hd) (S.transfer h.hd) w h.pos h.tiny h.scale (plane_mass a i)
  have hv := relative a S.lower S.upper hr (fall S h w a) i
  rw [plane_cov a hr i j i]
  constructor <;> linarith only [hp,hu,hv,h.small,rise S h w a i j,fall S h w a i j]

theorem covariance_gap (a : Fin n) (i j k l : Cycle d) :
    cov (Q S h.hd g β δ N m) (plane a i - plane a j) (plane a k - plane a l) ≤
      (1/10^12)*angle n d (β*g^2)^2 := by
  have hr := reflected w S h.hd h.even h.pos
  rw [cov_diff a hr,plane_cov a hr i k i,plane_cov a hr j l i,plane_cov a hr i l i,
      plane_cov a hr j k i,h.turn_sq]
  linarith only [fall S h w a i k,fall S h w a j l,rise S h w a i l,rise S h w a j k,h.posCost]

end Fold


end Dimer
end Mol
end Plaquette
