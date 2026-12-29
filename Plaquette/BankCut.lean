module

public import Plaquette.BankWeight
public import Plaquette.VeilRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Current exclusion commutes with the finite sector expansion. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Bank
open Matrix NormedSpace Harmonic Filter Topology Tensor
open scoped Matrix.Norms.Operator
variable {ι : Type} [DecidableEq ι] [Fintype ι]
  {n j k : ℕ} {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]

variable (c : Cell P I E) (β : ℝ) (z : LinkField n)

variable (X : Op (Mode n P)) (f : ℕ → ℝ)

open Veil
open scoped Classical
variable (b : Bool)

def keep (b : Bool) (u : Current n) : Prop := b = false ∨ Clear (stains u)
def selectCoeff (c : Cell P I E) (κ : Option ℕ) (β : ℝ)
    (X : RealOp P n κ) (b : Bool) (u : Current n) :=
  if keep b u then coeff c κ β X u else 0

def piece (c : Cell P I E) (κ : Option ℕ) (β : ℝ)
    (X : RealOp P n κ) (b : Bool) (w : Winding) :=
  ∑' u : {u : Current n // dir u = w}, selectCoeff c κ β X b u.val

theorem piece_full (κ : Option ℕ) (B : RealOp P n κ) (w : Winding) :
    piece c κ β B false w = record c κ β B w := by simp [piece,selectCoeff,keep,record]

theorem piece_sum {κ : Option ℕ} (h : valid (Mode n P) κ)
    (B : RealOp P n κ) : Summable (selectCoeff c κ β B b) := by
  refine Summable.of_norm_bounded (Harmonic.total c κ β h B).summable.norm fun j => ?_
  unfold selectCoeff
  split
  · exact le_rfl
  rw [norm_zero];exact norm_nonneg _

theorem pieces (w : Winding) :
    piece c none β (marked X f) b w =
      ∑ k ∈ counts (Mode n P), f k * piece c (some k) β (block (some k) X) b w := by
  refine HasSum.tsum_eq ?_
  refine (hasSum_sum (s:=counts (Mode n P)) (fun k hk =>
    (((piece_sum c β b (charge_ok hk) (block (some k) X)).subtype
      (fun u => dir u = w)).hasSum).mul_left (f k))).congr_fun fun u => ?_
  by_cases hh : keep b u.val
  · simp only [Function.comp_apply,selectCoeff,hh,↓reduceIte,by_count]
  simp [selectCoeff,hh]

open Square
theorem piece_cut {r m q : ℕ} (G : Cell (Orb r m) (Inside r m q) (Channel m q))
    (X : Sq (RealIndex n r m)) (w : Winding) :
    piece G none β X true w = Odd.cutRecord G n β X w := by
  unfold piece Odd.cutRecord
  refine tsum_congr fun _ => ?_
  simp [selectCoeff,keep,Odd.cutCoeff]

end Bank
end Plaquette
