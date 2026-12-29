module

public import Plaquette.TwinFields
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Simultaneous winding projections for partition functions and source insertions. The source shift is retained in a flat field. -/
@[expose] public section
noncomputable section
open Finset Filter Topology
namespace Plaquette
namespace Harmonic



open Matrix NormedSpace Flux
set_option synthInstance.maxSize 4096

variable {n : ℕ}
def angles (v : Angles) : Angles := fun i => -2*Complex.I * v i

theorem degree_trace (j : Current n) (v : Angles) :
    phase j (traceField (angles v)) = phase (dir j) v := by
  rw [show traceField (angles v) = ((angles v) false • seam false +
    (angles v) true • seam true : LinkField n) from funext (traceField_at _),
    phase_plus,seam_grade,seam_grade]
  have he (z m : ℂ) : -2*Complex.I * z * (Complex.I/2 * m) = z*m := by
    calc
      _ = -(Complex.I*Complex.I) * (z*m) := by ring
      _ = _ := by rw [Complex.I_mul_I,neg_neg,one_mul]
  simp only [angles,tone,he,phase,Fintype.sum_bool,dir]
  ring

variable {n : ℕ} {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
  (c : Cell P I E) (k : Option ℕ) (β : ℝ)

def twin (B : RealOp P n k) (a : LinkField n) :=
  linkTrace (localGen c k β n) (edgeGen c k β) B 1 a

def record (B : RealOp P n k) (m : Winding) :=
  ∑' j : {j : Current n // dir j = m}, coeff c k β B j.val

def placed (B : RealOp P n k) (p : AnglesR) : Prop :=
  ∀ j : Current n, coeff c k β B j ≠ 0 → ∀ i, outflow j (chart i) = p i

theorem lift_angles (hk : valid (Mode n P) k)
    (B : RealOp P n k) (p : AnglesR) (hp : placed c k β B p) (z : Angles) :
    twin c k β B (sweep z) = Complex.exp (extra p z) * twin c k β B (traceField z) := by
  have hh := electronic c k β hk B
  refine (hh _).unique (((hh (traceField z)).mul_left _).congr_fun ?_)
  intro j
  by_cases he : coeff c k β B j = 0
  · simp [he]
  rw [spread_degree,funext (hp j he),Complex.exp_add]
  ring

theorem projected (hk : valid (Mode n P) k) (B : RealOp P n k) :
    Laurent (fun v => twin c k β B (traceField (angles v))) (fun m => record c k β B m) := by
  intro v
  simp only [record,Complex.ofReal_tsum]
  refine combine_mul (dir (n:=n)) (fun j => (coeff c k β B j : ℂ))
    (fun m => Complex.exp (phase m v)) ?_
  refine (electronic c k β hk B (traceField (angles v))).congr_fun ?_
  intro j
  rw [degree_trace]

theorem placed_one (hk : valid (Mode n P) k) :
    placed c k β (1 : RealOp P n k) 0 := fun _ h i => source_free c k β hk h (chart i)

theorem placed_pair (hk : valid (Mode n P) k)
    (u w : Fin 4 → P) (x y : Site n) :
    placed c k β (block k (observable u w x y)) (fun i => 2*(chart i x - chart i y)) :=
  fun _ h i => source_pair c k β hk _ _ _ _ h (chart i)

theorem spread_one (hk : valid (Mode n P) k) (z : Angles) :
    twin c k β (1 : RealOp P n k) (sweep z) = twin c k β (1 : RealOp P n k) (traceField z) := by
  rw [lift_angles c k β hk _ 0 (placed_one c k β hk)]
  simp [extra]

end Harmonic
end Plaquette
