module

public import Plaquette.TideRescale
public import Plaquette.SquareTwist
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Uniform and gradient prices of a block of the 64-copy square probe. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Surface
open Matrix Tensor Mirror Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator
namespace SquareBlock
open Crystal Local Plaquette.Lattice
set_option synthInstance.maxSize 4096
variable {n d M m R N : ℕ} {g β : ℝ} {X ι : Type} [Fintype X] [DecidableEq X]
    [Fintype ι] [DecidableEq ι]

open Crystal.Canopy
variable {w : ℝ}

theorem probe_abs (hm : 0 < m) (b : Bool) (i : Label 64 m) :
    |probe 64 m b i| = (gain 64 m)⁻¹ := by
  rw [probe,abs_div,abs_of_pos (gain_pos (by norm_num) hm)]
  cases b <;> cases h : i.2.2.1 <;> norm_num [Local.polarity]

theorem probe_sum (hm : 0 < m) (b : Bool) :
    ∑ i, |probe 64 m b i| = 1 / (4*Lattice.strength) := by
  simp only [probe_abs hm,sum_const,card_univ,Label,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,gain]
  have hs := Lattice.strength_pos
  push_cast
  field_simp
  ring

theorem price (hm : 0 < m) (hg : 0 < g) :
    Canopy.price (Rose.tint (probe 64 m)) (2/(80*g)) * (m*1*g^2) ≤ 1/5000 := by
  simp only [Canopy.price,Rose.tint,Rose.dye_norm,probe_abs hm,sum_const,card_univ,
    Label,Canopy.Part,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_mul,gain]
  have hs := Lattice.strength_pos
  push_cast
  field_simp
  nlinarith only [Lattice.strength_floor]

theorem block (h : Tide.Budget n d 1 g β R m w) (hg : 0 < g) :
    Tide.BlockPrice (Tide.attenuate (probe 64 m)) (2^2) (2/(80*g)) (1/100) 1 w n d := by
  refine h.block (price h.pos hg) (by norm_num) fun i => ?_
  rw [Tide.attenuate_basic,Tide.amplitude,probe_sum h.pos]
  have hs := Lattice.strength_pos
  field_simp
  linarith only [Lattice.strength_floor]

end SquareBlock
end Surface
end Plaquette
