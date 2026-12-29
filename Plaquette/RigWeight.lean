module

public import Plaquette.RigField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Identify every coarse coefficient of an insertion neutral on all intermediate points. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Track
open Cellar Wire Square Beads Harmonic
variable {n r m q : ℕ} {a b : Bool} {x y : Site n} {i j : Fin (r+1)}

variable {e f : Bond n} {p t : Leg n r} {u v : Point n r}

variable (hr : 2 ≤ r) {w : Freq (Leg n r)} {z : Current n}

open Matrix Tensor Plaquette.Lattice Crown
set_option synthInstance.maxSize 4096
variable (hm : 2*q+1 < m+1) (P : Tuning) {g lam U d μ : ℝ} {i₀ j₀ : Copy m}

open NormedSpace
theorem full_link (B : Op (Modes n r m)) (z : LinkField n) :
    (exp (fullGen P r m q z) * tint _ B).trace =
      linkTrace (localGen (hub P r m q) none P.β n) (edgeGen (hub P r m q) none P.β)
        (block none B) 1 z := by
  exact view_link ((-P.β) • ∑ x : Site n, onsite (hub P r m q) x)
    (fun e => (-P.β) • transfer (hub P r m q) e) B z

theorem exact_trace_eq (B : Op (Modes n r m)) (z : LinkField n) :
    exactTrace hr P (offsets hm) (installAll n r m) B z =
      (Real.exp (energyShift P n r m q):ℂ) *
        linkTrace (localGen (hub P r m q) none P.β n) (edgeGen (hub P r m q) none P.β)
          (block none B) 1 z := by
  rw [exactTrace,field_real,Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _),
    Wire.scalar_exp,Matrix.mul_smul,mul_one,Matrix.smul_mul,trace_smul,smul_eq_mul,
    full_link,Complex.ofReal_exp]

theorem physically {B : Op (Modes n r m)} (hb : neutral (installAll n r m) B) (j : Current n) :
    exactWeight hr P (offsets hm) (installAll n r m) B j = Real.exp (energyShift P n r m q) *
      Harmonic.coeff (hub P r m q) none P.β (block none B) j := by
  have h : Laurent (exactTrace hr P (offsets hm) (installAll n r m) B)
      (fun j => ↑(Real.exp (energyShift P n r m q) *
        Harmonic.coeff (hub P r m q) none P.β (block none B) j)) := by
    intro z
    rw [exact_trace_eq]
    refine ((Harmonic.electronic (hub P r m q) none P.β (by intro _ ht;contradiction)
      (block none B) z).mul_left _).congr_fun ?_
    intro i
    simp only [Complex.ofReal_mul];ring
  exact Complex.ofReal_inj.mp
    (congrFun ((exact_laurent hr P (offsets hm) (installAll n r m) hb).unique h) j)

end Track
end Plaquette
