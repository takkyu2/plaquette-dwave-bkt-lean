module

public import Plaquette.Discrepancy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Undo the two-dimensional Poisson transform before removing the finite width correction. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seed
open scoped Classical
open Matrix Finset Test Polymer Coarse
open Height hiding flat
variable {n j k : ℕ} {X Y : Label n} {o x y : Site n} {s h b p q r : ℝ}
    {I J : Flow n} {ψ φ : Face n} {m : Site n → ℤ}

open Coarse.Choices
variable {α β : Type} {a z : ℝ} {U : Finset ℤ} {T : ℝ → ℝ}
  {S : Set ℝ} {i : ℕ} {l : Bool} {π₀ : Picture n}

namespace Circuit
open Pool Coarse.Background Harmonic
variable {C : Circuit n α} {f g : α → ℝ} {σ : Equiv.Perm α} {ε : ℝ}

open Filter Topology
variable {u : ℕ → ℝ} {e : ℕ → ℕ} {w : Winding}

def pay (a z : ℝ) (x y : Site n) (w : Winding) :=
  realWeight ((Theta.root a z)^2) (Height.field x y w)

def pile (a : ℝ) (i : ℕ) (z : ℝ) (x y : Site n) (w : Winding) (A : Flow n) :=
  ∑ v ∈ grid (Bond n) (Theta.size i), (width a i z v : ℂ) *
    ∑' j : Height.Sector x y w, sectorPrice ((Theta.root a z)^2) (A + realJ v) j.val

def tally (C : Circuit n α) (f : α → ℝ) (F : Flow n → ℂ) :=
  ∑ A ∈ C.list.powerset, (C.money f A : ℂ) * F (C.line A)

def stack (C : Circuit n α) (a : ℝ) (i : ℕ) (z : ℝ) (f : α → ℝ) (x y : Site n) (w : Winding) :=
  C.tally f (pile a i z x y w)

theorem nothing (x : Site n) : Height.field x x 0 = 0 ∧ offset x x 0 = 0 := by
  have he : realJ (Height.wire x x 0) = (0:Flow n) := by ext;simp [Height.wire,realJ]
  have hv : Height.lift (0:Flow n) = 0 := by simp [Height.lift,curl]
  have hr : rot (0:Face n) = 0 := by ext i;cases i <;> simp [rot]
  simp only [Height.field,Height.free,Height.offset,he,hv,hr,sub_zero,and_self]

theorem pay_zero (a z : ℝ) (x : Site n) : pay a z x x 0 = 1 := by
  simp [pay,(nothing x).1,realWeight,Height.cost,edge_zero]

theorem undo (n : ℕ) (ha : Big a) (hz : z ∈ Theta.interval a) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ (C : Circuit n α) (f : α → ℝ) (x y : Site n) (w : Winding),
      C.stack a i z f x y w = c * pay a z x y w *
        C.infinite a i f z (Height.field x y w) (offset x y w) := by
  obtain ⟨c,hc,h⟩ := scale_identity n (ha.pos.trans_le (Theta.Width.root_mem ha hz).1)
  refine ⟨c,Complex.ofReal_ne_zero.mpr hc.ne',fun C f x y w => ?_⟩
  simp only [stack,tally,pile,h,infinite,pay,Complex.ofReal_mul,mul_sum]
  exact sum_congr rfl fun A _ => sum_congr rfl fun v _ => by ac_rfl

theorem Draw.pay (h : Draw a z u) (ha : Big a) (x y : Site n) (w : Winding) :
    Tendsto (fun i => Circuit.pay a (u i) x y w) atTop (𝓝 (Circuit.pay a z x y w)) := by
  have hp := ha.pos.trans_le (Theta.Width.root_mem ha h.target).1
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_const_nhds.div (((h.root ha).pow 2).const_mul 2) (by positivity))).cexp

end Circuit

end Seed
end Plaquette
