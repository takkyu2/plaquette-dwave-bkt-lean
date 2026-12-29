module

public import Plaquette.SourceLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-! The second-order reflection inequality for time-smeared electron pairs. Its cost is that of the transmitted modes alone. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker Matrix.Norms.Operator
open NormedSpace Filter Topology


variable {C α : Type} [Fintype C] [DecidableEq C]

variable {κ : Type} [Fintype κ] [DecidableEq κ]


variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

structure Signals (l : List α) (f : J → Bool → Signal C α) (d : ℝ) : Prop where
  nonneg : 0 ≤ d
  inner : ∀ i j b c, metric l (f i b) (f j c) = if i = j ∧ b = c then d else 0

variable {l : List α} {f : J → Bool → Signal C α} {d : ℝ}

omit [Fintype J] in
theorem Signals.orthogonal (h : Signals l f d) {n : ℕ} (hn : 0 < n) :
    Ortho (fun i => linear l n (f i false)) (fun i => linear l n (f i true)) d := by
  refine ⟨h.nonneg,?_,?_,?_,?_,?_⟩ <;> intros <;>
    simp_all [linear_pair l hn,h.inner]

namespace Slice
variable {a : Slice C κ α} {P : Sq κ} {p : J → I} {u v h : I → ℝ} {w : J → ℝ}
    {D : I → Duo κ α}

theorem across_n (u v : I → ℝ) (hs : SameSum p h w)
    (hf : ∀ j, Coupled a (f j) (D (p j))) (hm : Signals l f d) {n : ℕ} (hn : 0 < n) :
    (a.fullGerm l D (u+h) n).gram (a.fullGerm l D (v-h) n) ≤
      ((a.fullGerm l D u n).gram (a.fullGerm l D u n) +
       (a.fullGerm l D v n).gram (a.fullGerm l D v n))/2 +
        (∑ j, w j ^ 2 * d^2) * (a.vacuum l n ⬝ᵥ a.vacuum l n) := by
  have hr := represents (v := a.vacuum l n) (X := fun i => a.singleV l (D i) n)
    (B := fun i j => a.doubleV l (D i) (D j) n) hs (fun j => pairOp l n (f j))
    (fun j => ((hf j).single l n).symm) (fun j i => ((hf j).first l n (D i)).symm)
  have hh := fun i j => a.doubleV_sym l (D i) (D j) n
  unfold fullGerm
  rw [sub_eq_add_neg,hr.shift hh,hr.neg.shift hh]
  exact Germ.reflect (a.fullGerm l D u n) (a.fullGerm l D v n) rfl _ ((hm.orthogonal hn).upper w)

theorem across [Nonempty κ] (u v : I → ℝ) (hg : Graded a P) (hd : ∀ i, OddD P (D i))
    (hs : SameSum p h w) (hf : ∀ j, Coupled a (f j) (D (p j))) (hm : Signals l f d) :
    a.responseForm l D (u+h) (v-h) P ≤
      (a.responseForm l D u u P + a.responseForm l D v v P)/2 +
      (∑ j, w j ^ 2 * d^2) * blank a.rate l := by
  have he (x y) := a.converge_gram l D x y P hg hd
  refine le_of_tendsto_of_tendsto (he _ _) ((((he u u).add (he v v)).div_const 2).add
    ((a.vacuum_limit l P hg).const_mul (∑ j, w j ^ 2 * d^2))) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact across_n u v hs hf hm hn

end Slice

end Surface
end Plaquette
