module

public import Plaquette.TrackEnds
public import Plaquette.LinePass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! An unoriented link is represented by both signs of each nonzero offset. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Track
open Cellar Wire Square Beads Harmonic
variable {n r m q : ℕ} {a b : Bool} {x y : Site n} {i j : Fin (r+1)}

variable {e f : Bond n} {p t : Leg n r} {u v : Point n r}

variable (hr : 2 ≤ r) {w : Freq (Leg n r)} {z : Current n}

open Coarse Seed.Pool Seed.Coat Polymer
variable {π₀ : Picture n}

namespace Primal
variable (T : Primal π₀)

open Matrix Plaquette.Lattice Crown Tensor
variable {ρ : Type} [Fintype ρ] [DecidableEq ρ] (hm : 2*q+1 < m+1)
  (B₀ : Rig (Point n r) (Track.Label m) ρ) (P : Tuning)

def invert (q : ℕ) : Equiv.Perm (ShiftSet q) :=
  ⟨toggle,toggle,fun _ => by simp [toggle],fun _ => by simp [toggle]⟩

theorem twice (i : Copy m) (o : ShiftSet q) :
    (offsets hm).image (invert q o) ((offsets hm).image o i) = i :=
  mate_inverse i o.1 o.2

def linkSum (v u : Point n r) :=
  ∑ o, ∑ i, forward (plate B₀.toEmbedding v i)
    (plate B₀.toEmbedding u ((offsets hm).image o i))

theorem switch (v u : Point n r) :
    (linkSum hm B₀ v u)ᵀ = linkSum hm B₀ u v := by
  simp only [linkSum,transpose_sum,forward_tr]
  conv_rhs => rw [← Equiv.sum_comp (invert q)]
  refine sum_congr rfl fun o _ => ?_
  conv_rhs => rw [← Equiv.sum_comp ((offsets hm).image o)]
  simp only [twice]

theorem change_current (p : Leg n r) :
    (swapBasis B₀ (T.vertex r)).push
      (currentOp P (layout n hr) (offsets hm) B₀.toEmbedding p) =
    if T.rev p.1 then (currentOp P (layout n hr) (offsets hm) B₀.toEmbedding (T.path r p))ᵀ
      else currentOp P (layout n hr) (offsets hm) B₀.toEmbedding (T.path r p) := by
  have he (p : Leg n r) : currentOp P (layout n hr) (offsets hm) B₀.toEmbedding p =
      hopLead P (Track.Label m) • linkSum hm B₀ (start p) (finish p) := rfl
  have hq (u v : Point n r) : (swapBasis B₀ (T.vertex r)).push (linkSum hm B₀ u v) =
      linkSum hm B₀ (T.vertex r u) (T.vertex r v) := by
    simp only [linkSum,map_sum,perm_forward]
  rw [he,he,map_smul,hq,T.start_v,T.finish_v]
  cases h : T.rev p.1 <;> simp [transpose_smul,switch]

end Primal

end Track
end Plaquette
