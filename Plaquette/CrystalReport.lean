module

public import Plaquette.CrystalStatements
public import Plaquette.GroundYang
public import Plaquette.StiffnessLimit
public import Plaquette.PlanarStiffness
public import Plaquette.MeanFill
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Ground-state and positive-temperature order at the unique crossing, expressed as electronic Gibbs traces. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Result
open Filter Topology
set_option synthInstance.maxSize 4096

open Crystal Local
theorem root_value {δ : ℝ} (h : AtRoot δ) : δ = tuned := by
  apply cubic_unique.unique
  · exact ⟨⟨by linarith only [h.1],by linarith only [h.2.1]⟩,h.2.2⟩
  exact cubic_unique.exists.choose_spec

theorem in_space : Cubic := by
  refine ⟨⟨tuned,tune,fun _ => root_value⟩,?_⟩
  intro δ hδ g hg hi β hb hc
  rw [root_value hδ]
  exact ⟨fun _ hd he => ⟨fun _ _ h => order_margin hd he hg hi hb hc h,
    yang_order hd he hg hi hb hc⟩,
    fun _ hl hv => cubic_stiffness hl hg hi hb hc hv,stiffness_liminf hg hi hb hc⟩

theorem in_plane : Planar := by
  intro δ hδ g hg hi
  rw [root_value hδ]
  exact ⟨fun _ hd he _ => ⟨fun _ _ h _ ha => planar_order hd he hg hi h ha,
    planar_yang hd he hg hi⟩,planar_ground_liminf hg hi,
    fun _ _ hl => planar_stiffness hl hg hi⟩

theorem at_half : FiniteCrystal := by
  constructor
  · intro n d hn hm hd g β δ hδ
    rw [root_value hδ]
    exact half_filling hd (by omega) hn g β
  exact fun _ _ he δ _ _ hg hb => crystal_response (M:=64) he δ hg hb

end Result
end Plaquette
