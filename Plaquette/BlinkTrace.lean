module

public import Plaquette.BlinkFall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! Two-interval traces and a uniform equal-time comparison at distinct cells. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open Matrix Tensor Plaquette.Lattice
open scoped Plaquette.Seven Matrix.Norms.L2Operator
namespace Optic
open Real
set_option synthInstance.maxSize 4096

namespace Blink
open Time Filter Topology Surface
variable {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
variable {H : Sq κ} {F : Fin 4 → Sq κ} {δ a r : ℝ}

def span (β δ : ℝ) (u : Bool) := if u then δ else β-δ
def runs (H : Sq κ) (β δ : ℝ) (u : Bool) := (-span β δ u) • H
def active (X : Bool → Sq κ) : Duo κ Bool := fun b u => if u then X b else 0
def fields (X Y : Bool → Sq κ) : Fin 4 → Sq κ := ![X false,X true,Y false,Y true]
def ticks := [false,true]

variable {β : ℝ} (X Y : Bool → Sq κ)

theorem no_tags (H : Sq κ) (β δ : ℝ) :
    Surface.Slice.blank (runs H β δ) ticks = Time.partition H β := by
  rw [blank_eq,ticks,bareProduct,bareProduct,bareProduct,mul_one]
  change (heat H (β-δ) * heat H δ).trace = _
  rw [← heat_add,sub_add_cancel]
  rfl

theorem insertions (H : Sq κ) (β δ : ℝ) :
    quartet (runs H β δ) ticks (active X) (active Y) =
      (heat H (β-δ) * Surface.block ((-δ) • H) Fin.val (fields X Y) univ).trace := by
  have hn : ∀ i ∈ (univ : Fock (Fin 4)), four (active X) (active Y) i false = 0 := by
    intro i _; fin_cases i <;> rfl
  have hp : (fun i => four (active X) (active Y) i true) = fields X Y := by
    funext i; fin_cases i <;> rfl
  rw [quartet,ticks,jets,free_flow _ _ _ _ _ hn,jets,jets,hp]
  rfl

theorem bounded (hs : H.IsSymm) (ht : δ ≤ β) (hd : 0 ≤ δ)
    (hf : ∀ i, BoundedTag (fields X Y i)) :
    |quartet (runs H β δ) ticks (active X) (active Y) / Time.partition H β| ≤ Real.exp 8 := by
  have h := ((Estimate.free H (sub_nonneg.mpr ht)).times (four_bound H hd _ hf univ)).trace hs
  rw [sub_add_cancel,one_mul] at h
  rw [insertions,abs_div,abs_of_pos (positive hs β),div_le_iff₀ (positive hs β)]
  exact h

def value (X : Bool → Sq κ) := X false * X true

theorem close (hs : H.IsSymm) (ht : δ ≤ β) (hd : 0 ≤ δ)
    (hf : ∀ i, BoundedTag (fields X Y i)) (he : ∀ i, Slip H (fields X Y i) δ a)
    (ha : 0 ≤ a) (hk : Skew (fields X Y)) :
    |quartet (runs H β δ) ticks (active X) (active Y) / Time.partition H β -
      Time.state H β (value X * value Y)| ≤ 4*a*Real.exp 8 := by
  have hv : Surface.block 0 Fin.val (fields X Y) univ = value X * value Y := by
    rw [equal_time hk,value,value,Matrix.mul_assoc]; rfl
  have h := ((Estimate.free H (sub_nonneg.mpr ht)).times (concentrate he hf ha hd univ)).trace hs
  rw [sub_add_cancel,one_mul,hv,Matrix.mul_sub,← Matrix.mul_assoc,← heat_add,
    sub_add_cancel,trace_sub] at h
  rw [insertions,abs_sub_comm]
  change |(heat H β * (value X * value Y)).trace / Time.partition H β - _| ≤ _
  rw [← sub_div,abs_div,abs_of_pos (positive hs β),div_le_iff₀ (positive hs β)]
  exact h

end Blink

end Optic
end Mol
end Plaquette
