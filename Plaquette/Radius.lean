module

public import Plaquette.LocalBend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! An expansion of an arbitrary local support by one graph step. -/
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


def Reaches (s t : Finset I) :=
  s ⊆ t ∧ ∀ e ∈ G.touch s, G.ends e ⊆ t

variable {G} {s t u : Finset I} {B : Sq κ}

theorem Reaches.test (h : G.Reaches s t) (g : ℝ) : G.On t (G.probe s g) := by
  rw [probe,G.bend_sum]
  refine ((G.on_pole s).weaken h.1).minus (On.scale ?_ g)
  exact fun i hi A => Commute.sum_right _ _ _ fun e he =>
    (G.on_push s e).weaken (h.2 e he) i hi A

theorem Reaches.hamiltonian [Fintype I] (h : G.Reaches s t)
    (hb : G.On s B) (g : ℝ) : G.On t (lie (G.ham g) B) := by
  rw [ham,lie_both,lie_scale]
  refine On.plus ?_ (On.scale ?_ g)
  · have he : lie G.initial B = ∑ i ∈ s, lie (G.site i).H B := by
      rw [initial,lie_first]
      exact (sum_subset (subset_univ _) fun i _ hi => lie_eq_zero (hb i hi _)).symm
    rw [he]
    intro i hi A
    refine Commute.sum_right _ _ _ fun j hj => ?_
    exact (((G.on_one j H_even).bracket hb).weaken
      (union_subset (singleton_subset_iff.mpr (h.1 hj)) h.1)) i hi A
  · have he : lie G.hopping B = ∑ e ∈ G.touch s, lie (G.T e) B := by
      rw [hopping,lie_first]
      exact (sum_subset (subset_univ _) fun e _ he => lie_eq_zero (hb.block he).1).symm
    rw [he]
    intro i hi A
    refine Commute.sum_right _ _ _ fun e he => ?_
    exact (((G.on_T e).bracket hb).weaken (union_subset (h.2 e he) h.1)) i hi A

theorem Reaches.outside (h : G.Reaches s t) (hb : G.On s B)
    (hu : Disjoint u t) (g : ℝ) : Commute (G.probe u g) B := by
  have hp : Commute (G.pole u) B := by
    refine Commute.sum_left _ _ _ fun i hi => ?_
    exact (hb i (fun hs => disjoint_left.mp hu hi (h.1 hs)) _).smul_left _
  rw [probe,G.bend_sum]
  refine hp.sub_left ((Commute.sum_left _ _ _ fun e he => ?_).smul_left _)
  have hs : e ∉ G.touch s := by
    intro hs
    rcases (G.in_touch _ _).mp he with hl|hr
    · exact disjoint_left.mp hu hl (h.2 e hs (by simp))
    · exact disjoint_left.mp hu hr (h.2 e hs (by simp))
  have hh := hb.commute hs
  exact (hh.mul_left hp).sub_left (hp.mul_left hh)

theorem probe_separation [Fintype I] {v w : Finset I}
    (h₁ : G.Reaches s t) (h₂ : G.Reaches t u) (h₃ : G.Reaches u v)
    (hw : Disjoint w v) (g : ℝ) :
    lie (G.probe w g) (lie (G.ham g) (G.probe s g)) = 0 :=
  lie_eq_zero (h₃.outside (h₂.hamiltonian (h₁.test g) g) hw g)


end Net
end Lattice
end Plaquette
