module

public import Plaquette.GraftPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Normalized twisted traces are unchanged under a unital embedding preserving transpose. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Graft
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology Cellar Cellar.Wire Beads
open Harmonic Seed.Coat Arbor
open scoped Matrix.Norms.Operator Classical
variable {E D V W ι ρ κ ν J O : Type}

variable [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
  (L : Sq κ →ₐ[ℝ] Sq ν) (p : E ↪ D)
  {B Y : Sq κ} {B' Y' : Sq ν} {H : E → Sq κ} {H' : D → Sq ν} {A : Finset E}
  (hL : ∀ X : Sq κ, L Xᵀ = (L X)ᵀ) (hb : L B = B') (hy : L Y = Y')
  (hh : ∀ e ∈ A, L (H e) = H' (p e))
include hL hb hh
theorem line (z : D → ℂ) :
    Lift.cm L (lineSum B H A (z ∘ p)) = lineSum B' H' (A.map p) z := by
  rw [lineSum,lineSum,map_add,map_sum,Lift.cm_tint,hb,sum_map]
  refine congrArg (tint _ B' + ·) (sum_congr rfl fun i hi => ?_)
  simp only [stepDir,map_add,map_smul,Lift.cm_tint,hL,hh i hi,Function.comp_apply]

include hy
theorem trace [Nonempty κ] [Nonempty ν] (x : ℝ) (z : D → ℂ) :
    (exp (lineSum B' H' (A.map p) z) * tint ν Y').trace * normConst ν x (A.map p).card =
    (exp (lineSum B H A (z ∘ p)) * tint κ Y).trace * normConst κ x A.card := by
  let U := lineSum B H A (z ∘ p)
  have he : Lift.cm L (exp U) = exp (Lift.cm L U) :=
    map_exp (Lift.cm L) (Lift.cm L).toLinearMap.continuous_of_finiteDimensional _
  have ht := trace_peel (Z:=1) (Lift.cm L) (exp U * tint _ Y) (fun _ => Commute.one_left _)
  rw [mul_one,Matrix.trace_one,map_mul,he,show Lift.cm L U = _ from line L p hL hb hh z,
    Lift.cm_tint,hy] at ht
  rw [ht,normConst,normConst,card_map,← mul_assoc,mul_inv_cancel_right₀ (by
    exact_mod_cast Fintype.card_ne_zero (α:=ν)),div_eq_mul_inv,mul_assoc]

end Graft
end Plaquette
