module

public import Plaquette.Pole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The linear correction is a sum over the incident edges. -/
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


def pushEdge (s : Finset I) (e : E) := lie (G.S e) (G.pole s)
def bend (s : Finset I) := lie G.rotation (G.pole s)
def probe (s : Finset I) (g : ℝ) := G.pole s - g • G.bend s

theorem bend_sym (s : Finset I) : (G.bend s)ᵀ = G.bend s := by
  rw [bend,lie_tr,G.rotation_skew,lie_neg,G.pole_tr,neg_neg]

theorem probe_sym (s : Finset I) (g : ℝ) : (G.probe s g)ᵀ = G.probe s g := by
  rw [probe,transpose_sub,transpose_smul,G.bend_sym,G.pole_tr]

theorem on_push (s : Finset I) (e : E) : G.On (G.ends e) (G.pushEdge s e) :=
  (G.on_S e).inner_pole s

theorem push_norm (s : Finset I) (e : E) : ‖G.pushEdge s e‖ ≤ 1000 := by
  rw [pushEdge,(G.on_S e).local_pole]
  exact (bracket_norm (G.S_norm e) (G.shade_norm s e)).trans (by norm_num)

theorem bend_sum (s : Finset I) : G.bend s = ∑ e ∈ G.touch s, G.pushEdge s e :=
  (G.on_pole s).local_sum

theorem R_sum (s : Finset I) :
    lie G.remainder (G.pole s) = ∑ e ∈ G.touch s, lie (G.R e) (G.pole s) := by
  rw [remainder,lie_first]
  apply Eq.symm
  apply sum_subset (subset_univ _)
  intro e _ h
  obtain ⟨ht,hp,_⟩ := (G.on_pole s).block h
  exact lie_eq_zero (ht.sub_left ((ht.mul_left hp).add_left (hp.mul_left ht)))

theorem push_sum (s : Finset I) (e : E) :
    lie G.hopping (G.pushEdge s e) =
      ∑ f ∈ G.touch (G.ends e), lie (G.T f) (G.pushEdge s e) := by
  rw [hopping,lie_first]
  exact (sum_subset (subset_univ _) fun f _ h =>
    lie_eq_zero ((G.on_push s e).block h).1).symm

theorem touch_two [DecidableEq E] (e : E) : ((G.touch (G.ends e)).card:ℝ) ≤ 140 := by
  have ht := G.touch_cap (G.ends e)
  rw [G.ends_card] at ht
  exact_mod_cast ht

theorem edge_cap [DecidableEq E] {s : Finset I} (hs : s.card ≤ 64) :
    ((G.touch s).card:ℝ) ≤ 4480 := by
  have ht := G.touch_cap s
  exact_mod_cast (show (G.touch s).card ≤ 4480 by omega)

theorem probe_law [Fintype I] (s t : Finset I) (g : ℝ) :
    lie (G.probe t g) (lie (G.ham g) (G.probe s g)) =
      g • lie (G.pole t) (lie G.remainder (G.pole s)) -
      g^2 • (lie (G.bend t) (lie G.remainder (G.pole s)) +
        lie (G.pole t) (lie G.hopping (G.bend s))) +
      g^3 • lie (G.bend t) (lie G.hopping (G.bend s)) := by
  have he : lie G.initial (G.bend s) = lie (G.hopping-G.remainder) (G.pole s) := by
    rw [G.rem_eq]
    exact first_correct (G.initial_pole s) G.cancel
  exact double_change (G.initial_pole s) he g

end Net
end Lattice
end Plaquette
