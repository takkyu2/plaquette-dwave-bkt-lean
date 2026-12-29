module

public import Plaquette.BendCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Exact diagonal term and the odd end of any other bond. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


namespace Net
variable {κ I E : Type} [Fintype κ] [DecidableEq κ] [DecidableEq I]
    [Fintype E] (G : Net κ I E)


def coupling (s t : Finset I) (e f : E) := lie (G.pole t) (lie (G.T f) (G.pushEdge s e))
def coCost (s t : Finset I) (e : E) := lie (G.pole t) (lie (G.pole s) (G.W e))
def cost (s : Finset I) (e : E) := lie (G.pole s) (lie (G.pole s) (G.W e))

theorem on_W (e : E) : G.On (G.ends e) (G.W e) := by
  rw [← G.PTX]
  exact ((G.on_P e).mul (G.on_T e)).mul (G.on_X e)

theorem coCost_local (s t : Finset I) (e : E) :
    G.coCost s t e = lie (G.pole (t ∩ G.ends e)) (lie (G.pole (s ∩ G.ends e)) (G.W e)) := by
  rw [coCost,((G.on_W e).outer_pole s).pole_local,(G.on_W e).pole_local s]

theorem cost_local (s : Finset I) (e : E) :
    G.cost s e = lie (G.pole (s ∩ G.ends e)) (lie (G.pole (s ∩ G.ends e)) (G.W e)) := by
  rw [cost,((G.on_W e).outer_pole s).pole_local,(G.on_W e).pole_local s]

theorem within_coupling (s t : Finset I) (e : E) :
    G.P e * G.coupling s t e e * G.P e = -G.coCost s t e := by
  have hw := matched_entry (G.P_proj e).symm.eq (G.pole_tr (s ∩ G.ends e))
    (G.T_sym e).eq (G.W_sym e).eq (G.S_skew e) (G.pair_pole e _) (G.shade_X s e)
    (G.SP e) (G.PTX e)
  rw [coupling,lie_clip (G.pair_pole e t),pushEdge,(G.on_S e).local_pole,hw,
    ← (G.on_W e).local_pole s,lie_flip (G.W e),neg_lie,coCost]

theorem past_coupling (s t : Finset I) {e f : E} (hf : f ≠ e) :
    ∃ i, (G.site i).P * G.coupling s t e f * (G.site i).P = 0 := by
  obtain ⟨i,hi,hi'⟩ := G.lone hf
  have h0 : (G.site i).P * G.T f * (G.site i).P = 0 := by
    rcases (G.at_end f i).mp hi with rfl|rfl
    · exact G.clear_left _
    · exact G.clear_right _
  have he : Commute (G.site i).P (G.pushEdge s e) := G.on_push s e i hi' _
  refine ⟨i,?_⟩
  rw [coupling,lie_clip (G.square_pole i t),lie_clip' he,h0,zero_lie,lie_zero]

theorem coupling_norm (s : Finset I) {t : Finset I} (hs : t.card ≤ 64) (e f : E) :
    ‖G.coupling s t e f‖ ≤ 2048000 := by
  have ht : ‖G.pole t‖ ≤ 32 := (G.pole_norm t).trans
    (by linarith only [show (t.card : ℝ) ≤ 64 by exact_mod_cast hs])
  exact (bracket_norm ht (bracket_norm (G.T_norm f) (G.push_norm s e))).trans (by norm_num)

theorem coupling_sum (s t : Finset I) :
    lie (G.pole t) (lie G.hopping (G.bend s)) =
      ∑ e ∈ G.touch s, ∑ f ∈ G.touch (G.ends e), G.coupling s t e f := by
  simp only [G.bend_sum,lie_last,G.push_sum,coupling]

theorem coCost_on (s t : Finset I) {e : E} (he : e ∉ G.touch s) : G.coCost s t e = 0 := by
  obtain ⟨ht,hp,_⟩ := (G.on_pole s).block he
  have hx := (G.on_pole s).mixer he
  rw [coCost,← G.PTX,lie_eq_zero ((hp.mul_left ht).mul_left hx).symm,lie_zero]

theorem cost_on (s : Finset I) {e : E} (he : e ∉ G.touch s) : G.cost s e = 0 := by
  obtain ⟨ht,hp,_⟩ := (G.on_pole s).block he
  have hx := (G.on_pole s).mixer he
  rw [cost,← G.PTX,lie_eq_zero ((hp.mul_left ht).mul_left hx).symm,lie_zero]

end Net
end Lattice
end Plaquette
