module

public import Plaquette.WallParts
public import Plaquette.CenteredShot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! Charges and parity signs in a reflected time-labelled d-wave pair. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker Matrix.Norms.Operator
open NormedSpace Filter Topology


variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [DecidableEq ι] [Fintype ι]


open Plaquette.Lattice Plaquette.Lattice.Time Local
variable {α : Type} [DecidableEq α]


def pinpoint (ν : Local.Orb → ι) : Channels (Fock ι) := fun q i => modeOp q (ν i)

def track (ν : Local.Orb → ι) (j : α) (q k : Bool) : Duo (Fock ι) α :=
  fun b u => if u = j then stripePair (pinpoint ν) q k b else 0

def diagId (k b : Bool) := if b then !k else k

theorem stripe_eq (ν : Local.Orb → ι) (q k b : Bool) :
    stripePair (pinpoint ν) q k b =
      modeOp q (ν (firstSlot b (diagId k b))) - modeOp q (ν (lastSlot b (diagId k b))) := by
  cases b <;> rfl

theorem track_odd (ν : Local.Orb → ι) (j : α) (q k : Bool) :
    OddD (Mirror.parity ι) (track ν j q k) := by
  intro b u
  rw [track]
  split
  · rw [stripe_eq,sub_eq_add_neg,← neg_one_smul ℝ (modeOp _ _)]
    exact (mode_grade _ _).add ((mode_grade _ _).scale _)
  · exact Grade.zero _ _

def halfPush (b : Bool) (X : Op ι) :=
  if b then Mirror.parity ι ⊗ₖ X else (X * Mirror.parity ι) ⊗ₖ (1:Op ι)

def put (b : Bool) (i : ι) : ι ⊕ ι := if b then .inr i else .inl i

def multiplier (b q : Bool) (r : ℝ) := if b then r else polarity q

theorem multiplier_sq {r : ℝ} (hr : r*r = 1) (b q : Bool) :
    multiplier b q r * multiplier b q r = 1 := by
  cases b <;> cases q <;> simp [multiplier,polarity,hr]

theorem halfPush_sub (b : Bool) (X Y : Op ι) :
    halfPush b (X-Y) = halfPush b X - halfPush b Y := by
  cases b <;> simp only [halfPush,ite_true,Bool.false_eq_true,ite_false,add_mul,neg_mul,sub_eq_add_neg,
    kronecker_add,kronecker_neg,add_kronecker,neg_kronecker]

variable (e : ι ⊕ ι ≃ κ) (r : Signs ι)

theorem port_mode (i : ι) (b q : Bool) :
    modeOp (xor b q) (e (put b i)) =
      multiplier b q (r.val i) • (port e r).push (halfPush b (modeOp q i)) := by
  cases b <;> cases q
  · change create order (e (.inl i)) = (1:ℝ) • _
    rw [one_smul,← left_up e r]
    rfl
  · change (create order (e (.inl i)))ᵀ = (-1:ℝ) •
      (port e r).push (((create order i)ᵀ * Mirror.parity ι) ⊗ₖ 1)
    rw [← left_up e r,← Signed.push_transpose,lC,← kroneckerMap_transpose,transpose_one,
      transpose_mul,parity_T,parity_down,neg_kronecker,map_neg,neg_one_smul]
  · change (create order (e (.inr i)))ᵀ =
      r.val i • (port e r).push (Mirror.parity ι ⊗ₖ create order i)
    rw [← right_up e r,← Signed.push_transpose,rC,← kroneckerMap_transpose,parity_T,
      transpose_smul,transpose_transpose,kronecker_smul,map_smul]
  · change create order (e (.inr i)) =
      r.val i • (port e r).push (Mirror.parity ι ⊗ₖ (create order i)ᵀ)
    rw [← right_up e r,rC,kronecker_smul,map_smul]

theorem port_track (ν : Local.Orb → ι) (t : ℝ) (ht : ∀ i, r.val (ν i) = t)
    (j : α) (b q k u : Bool) (v : α) :
    track (fun i => e (put b (ν i))) j (xor b q) k u v =
      multiplier b q t • (port e r).push
        (onSide (Mirror.parity ι) b (track ν j q k) u v) := by
  change _ = _ • (port e r).push (halfPush b (track ν j q k u v))
  by_cases hv : v = j
  · simp only [track,hv,ite_true,stripe_eq,halfPush_sub,map_sub,smul_sub,port_mode e r,ht]
  · have hz : halfPush b (0 : Op ι) = 0 := by cases b <;> simp [halfPush]
    simp only [track,hv,ite_false,hz,map_zero,smul_zero]


end Surface
end Plaquette
