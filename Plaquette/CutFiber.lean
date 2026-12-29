module

public import Plaquette.CutCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-! Channel expansion and the ordered electron hopping polynomial. -/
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
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι]


def prong (k : Port) (b : Bool) : Orb := match k with
  | .inl j => pinEnd j.1 j.2 b
  | .inr a => a

def factor (k : Port) (b : Bool) : ℝ := match k with
  | .inl _ => Local.polarity b
  | .inr _ => if b then 0 else 1

def signal (v : Orb ↪ ι) (k : Port) (q : Bool) :=
  ∑ b, factor k b • modeOp q (v (prong k b))

def channel (v w : Orb ↪ ι) (k : Port) := ∑ b, ∑ c,
  (factor k b * factor k c) • corrHop (v (prong k b)) (w (prong k c))

def conduit (v w : Orb ↪ ι) (ξ : ℝ) := ∑ k, weight ξ k • channel v w k

theorem signal_eq (v : Orb ↪ ι) (k : Port) (q : Bool) :
    signal v k q = (install v false).atSite (source k q) := by
  cases k <;> simp [signal,factor,Local.polarity,prong,source,arm_eq,install_act,
    sub_eq_add_neg,add_comm]

theorem signal_grade (v : Orb ↪ ι) (k : Port) (q : Bool) :
    Grade (Mirror.parity ι) (signal v k q) (-1) :=
  Grade.sum fun _ _ => (mode_grade _ _).scale _

theorem channel_reverse (v w : Orb ↪ ι) (k : Port) : channel w v k = channel v w k := by
  rw [channel,channel,sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [corrHop,corrHop,add_comm,mul_comm]

theorem conduit_reverse (v w : Orb ↪ ι) (ξ : ℝ) :
    conduit w v ξ = conduit v w ξ := sum_congr rfl fun _ _ => by rw [channel_reverse]

theorem signal_product {v w : Orb ↪ ι} (h : ∀ i j, v i ≠ w j) (k : Port) :
    signal v k true * signal w k false - signal v k false * signal w k true =
      -channel v w k := by
  simp only [signal,Finset.mul_sum,Finset.sum_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    channel,← sum_sub_distrib,← sum_neg_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  rw [anti_mode true false (h _ _)]
  simp only [corrHop,Plaquette.hop,modeOp,ite_true,Bool.false_eq_true,ite_false,smul_neg,smul_add,
    mul_comm (factor k c) (factor k b)]
  abel

theorem actual_tunnel {i j : Index n d} (h : i ≠ j) (ξ : ℝ) :
    tunnel i j ξ = -(conduit (atMol i) (atMol j) ξ) := by
  rw [tunnel,conduit,← sum_neg_distrib]
  refine sum_congr rfl fun k _ => ?_
  change weight ξ k • ((install (atMol i) false).atSite (source k true) *
    (install (atMol j) false).atSite (source k false) -
    (install (atMol i) false).atSite (source k false) *
    (install (atMol j) false).atSite (source k true)) = _
  simp only [← signal_eq,signal_product (v:=atMol i) (w:=atMol j)
    (fun _ _ e => h (congrArg Prod.fst e)),smul_neg]

end Fold


end Dimer
end Mol
end Plaquette
