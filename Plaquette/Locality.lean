module

public import Plaquette.EdgeAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Disjoint support and the first two steps of the commutator expansion. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


section
variable {κ α : Type} [Fintype κ] (A B C : Sq κ)

theorem lie_first (s : Finset α) (f : α → Sq κ) :
    lie (∑ i ∈ s, f i) A = ∑ i ∈ s, lie (f i) A := by
  simp only [lie,Matrix.sum_mul,Matrix.mul_sum,Finset.sum_sub_distrib]

theorem lie_last (s : Finset α) (f : α → Sq κ) :
    lie A (∑ i ∈ s, f i) = ∑ i ∈ s, lie A (f i) := by
  simp only [lie,Matrix.sum_mul,Matrix.mul_sum,Finset.sum_sub_distrib]

theorem lie_eq_zero {A B : Sq κ} (h : Commute A B) : lie A B = 0 := sub_eq_zero.mpr h.eq
theorem lie_sub : lie A (B-C) = lie A B - lie A C := by
  simp only [lie,mul_sub,sub_mul]
  abel

theorem lie_add : lie A (B+C) = lie A B + lie A C := by
  simp only [lie,mul_add,add_mul]
  abel

theorem lie_smul (r : ℝ) : lie A (r • B) = r • lie A B := by
  rw [lie,lie,Matrix.smul_mul,Matrix.mul_smul,smul_sub]

theorem lie_scale (r : ℝ) : lie (r • A) B = r • lie A B := by
  rw [lie,lie,Matrix.smul_mul,Matrix.mul_smul,smul_sub]

theorem lie_norm [DecidableEq κ] : ‖lie A B‖ ≤ 2*‖A‖*‖B‖ :=
  (minus_cap (norm_mul_le A B) (norm_mul_le B A)).trans_eq (by ring)
end

namespace Net
variable {κ I E : Type} [Fintype κ] [DecidableEq κ] [DecidableEq I]
    [Fintype E] (G : Net κ I E)


def On (s : Finset I) (B : Sq κ) : Prop := ∀ i ∉ s, ∀ A, Commute ((G.site i).atSite A) B

variable {G} {s t : Finset I} {A B : Sq κ}
theorem On.tr (ha : G.On s A) : G.On s Aᵀ := by
  intro i hi X
  have h := commute_tr (ha i hi Xᵀ)
  rwa [Rep.tr,transpose_transpose] at h

theorem On.weaken (ha : G.On s A) (he : s ⊆ t) : G.On t A :=
  fun i hi => ha i (fun h => hi (he h))

theorem On.plus (ha : G.On s A) (hb : G.On s B) : G.On s (A+B) :=
  fun i hi X => (ha i hi X).add_right (hb i hi X)
theorem On.minus (ha : G.On s A) (hb : G.On s B) : G.On s (A-B) :=
  fun i hi X => (ha i hi X).sub_right (hb i hi X)
theorem On.mul (ha : G.On s A) (hb : G.On s B) : G.On s (A*B) :=
  fun i hi X => (ha i hi X).mul_right (hb i hi X)
theorem On.scale (ha : G.On s A) (r : ℝ) : G.On s (r • A) :=
  fun i hi X => (ha i hi X).smul_right r

theorem On.bracket (ha : G.On s A) (hb : G.On t B) : G.On (s ∪ t) (lie A B) := by
  have x := ha.weaken (show s ⊆ s ∪ t from subset_union_left)
  have y := hb.weaken (show t ⊆ s ∪ t from subset_union_right)
  exact (x.mul y).minus (y.mul x)

variable (G) (e : E)

theorem on_one (i : I) {X : Op Orb} (he : Commute parity X) :
    G.On {i} ((G.site i).atSite X) :=
  fun j hj A => (G.outside (by simpa using hj : j ≠ i)).right he A

theorem on_P : G.On (G.ends e) (G.P e) := by
  intro i hi B
  rw [at_end,not_or] at hi
  exact ((G.outside hi.1).right sieve_even B).mul_right ((G.outside hi.2).right sieve_even B)

theorem on_T : G.On (G.ends e) (G.T e) := by
  intro i hi B
  rw [at_end,not_or] at hi
  exact (beam_far _ _ _ _ (G.outside hi.1) (G.outside hi.2) B).smul_right _

theorem on_X : G.On (G.ends e) (G.X e) := by
  intro i hi B
  rw [at_end,not_or] at hi
  exact (mixer_far _ _ (G.apart e) (G.outside hi.1) (G.outside hi.2) B).smul_right _

theorem on_S : G.On (G.ends e) (G.S e) := (G.on_X e).minus (G.on_X e).tr
theorem on_O : G.On (G.ends e) (G.O e) :=
  ((G.on_T e).mul (G.on_P e)).plus ((G.on_P e).mul (G.on_T e))
theorem on_Y : G.On (G.ends e) (G.Y e) := (G.on_T e).minus ((G.on_O e).scale _)
theorem on_R : G.On (G.ends e) (G.R e) := (G.on_T e).minus (G.on_O e)

end Net
end Lattice
end Plaquette
