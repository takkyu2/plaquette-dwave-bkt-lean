module

public import Plaquette.TwinTail
public import Plaquette.WindTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Summing both electron winding numbers, or just one of them. All currents are retained. -/
@[expose] public section
noncomputable section
open Finset Filter Topology
namespace Plaquette
namespace Harmonic



open Matrix NormedSpace Flux
set_option synthInstance.maxSize 4096

variable {n : ℕ}
def view (a : Bool) : Winding ≃ ℤ × ℤ where
  toFun m := (m a, m (!a))
  invFun j := fun i => if i = a then j.1 else j.2
  left_inv m := by funext i; cases a <;> cases i <;> rfl
  right_inv _ := by cases a <;> rfl

def spike (a : Bool) (z : ℂ) : Angles := fun i => if i = a then z*Complex.I/2 else 0

theorem angle_spike (a : Bool) (z : ℂ) :
    traceField (angles (spike a z)) = (z • seam a : LinkField n) := by
  have h : -2*Complex.I*(z*Complex.I/2) = z := by
    rw [show -2*Complex.I*(z*Complex.I/2) = -(Complex.I*Complex.I)*z by ring]
    simp
  funext e
  by_cases he : e.2 = a
  · simp only [traceField,angles,spike,he,ite_true,h]
  · simp [traceField,angles,spike,he,seam,cross]

theorem phase_spike (m : Winding) (a : Bool) (z : ℂ) :
    phase m (spike a z) = z * tone (m a) := by
  cases a <;> simp [phase,spike,tone] <;> ring

variable {n : ℕ} {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
  (c : Cell P I E) (k : Option ℕ) (β : ℝ)

theorem record_sum (hk : valid (Mode n P) k) (B : RealOp P n k) :
    HasSum (record c k β B) (exp ((-β) • block k (H c n)) * B).trace :=
  (total c k β hk B).tsum_fiberwise dir

theorem empty_total (hk : valid (Mode n P) k) :
    HasSum (emptyW c k β n) 1 := by
  have hh := record_sum c k β hk (1:RealOp P n k)
  rw [mul_one] at hh
  have hd := hh.div_const (Z k (H c n) β)
  change HasSum _ (Z k (H c n) β / Z k (H c n) β) at hd
  rw [div_self (Z_pos c hk β).ne'] at hd
  exact hd

theorem pair_total (hk : valid (Mode n P) k)
    (u w : Fin 4 → P) (x y : Site n) :
    HasSum (pairW c k β u w x y) (corr c k β u w x y) :=
  (record_sum c k β hk (block k (observable u w x y))).div_const _

def reduced (n : ℕ) (a : Bool) (j : ℤ) :=
  ∑' m : {m : Winding // m a = j}, record c k β (1:RealOp P n k) m

theorem reduced_expansion (hk : valid (Mode n P) k) (a : Bool) :
    Wave (phaseZ c n k β a) (fun j => reduced c k β n a j) := by
  intro z
  have hh := projected c k β hk (1:RealOp P n k) (spike a z)
  simp only [angle_spike,phase_spike] at hh
  simp only [reduced,Complex.ofReal_tsum]
  exact combine_mul (fun m : Winding => m a)
    (fun m => (record c k β (1 : RealOp P n k) m:ℂ))
    (fun i => Complex.exp (z*tone i)) hh

theorem reduce_eq (hk : valid (Mode n P) k) (a : Bool) (j : ℤ) :
    (∑' m : {m : Winding // m a = j}, emptyW c k β n m) =
      proportion (n:=n) c k β a j := by
  have ht := Complex.ofReal_inj.mp
    (congrFun ((reduced_expansion c k β hk a).unique (expansion c k β hk a)) j)
  simp only [proportion,emptyW,joint,tsum_div_const,← ht,reduced]

end Harmonic
end Plaquette
