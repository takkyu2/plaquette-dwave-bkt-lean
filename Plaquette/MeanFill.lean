module

public import Plaquette.ColdState
public import Plaquette.GlidePair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The exact thermal filling from any one axial step. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Crystal
open Tensor Local Plaquette.Lattice Mirror
set_option synthInstance.maxSize 4096


variable {n d M : ℕ}


open Filter Topology

def occupation (n d M : ℕ) := ∑ i : Full n d M, number i

theorem occupancy_flip (a : Fin n) :
    relocate (modulate _ a d) (moved _ a d) (occupation n d M) =
      (Fintype.card (Full n d M):ℝ) • (1:Op (Full n d M)) - occupation n d M := by
  simp only [occupation,map_sum,relocate_occ,sum_sub_distrib,
    Equiv.sum_comp (moved (Tile M) a d) number,sum_const,card_univ,Nat.cast_smul_eq_nsmul]

variable (hd : 0 < d) (hn : 64 + 2*n ≤ 70)

include hd hn in
theorem half_filling (hn' : 0 < n) (g β : ℝ) :
    distribution n d 64 g β (occupation n d 64) = 4*64*volume n d := by
  have he := moved_distrib ⟨0,hn'⟩ g β (occupation n d 64)
  rw [occupancy_flip,map_sub,map_smul,(distribution_law hd hn g β).one,smul_eq_mul] at he
  simp only [Full,Modes,Tile,Fintype.card_prod,Orb,Fintype.card_fin] at he
  push_cast at he
  unfold volume
  linarith only [he]

theorem ground_half (hn' : 0 < n) (g : ℝ) :
    Time.bottom (generator_sym hd hn g) (occupation n d 64) = 4*64*volume n d := by
  refine tendsto_nhds_unique (Time.zero_temperature _ _) ?_
  change Tendsto (fun β => distribution n d 64 g β (occupation n d 64)) _ _
  simp only [half_filling hd hn hn']
  exact tendsto_const_nhds

end Crystal
end Plaquette
