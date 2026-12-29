module

public import Plaquette.RoseChart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Paired representations of real insertions at a cut. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Tensor
namespace Rose
set_option synthInstance.maxSize 4096

open Matrix Mirror Filter Topology Grove
open scoped Matrix.Norms.L2Operator

variable {I J κ C α τ : Type} [DecidableEq I] [DecidableEq J]
    [Fintype κ] [DecidableEq κ] [Fintype C] [DecidableEq C]
    [Fintype I] [Fintype J] [Fintype τ] [DecidableEq τ]
    {H : α → Sq τ} {l : List α} {F : J → Duo τ α} {a : Slice C κ α} {P : Sq κ}
    {D : I → Duo κ α} {p : Bool → I → J} {Z : ℝ}


abbrev Atlas (C : Type) {α : Type} (l : List α) := (n : ℕ) → Paths C (subdivide n l) → ℝ

def Print (hf : Frame H F a P D p) (l : List α) (X : Bool → Insert J) (v : Atlas C l) :=
  ∃ c : Book I,
    (∀ (M : Book J) t, X false M (chart hf.split ∅ t) = ∑ s, (c s * (-1)^s.card) * M (chart hf.split s t)) ∧
    (∀ (M : Book J) s, X true M (chart hf.split s ∅) =
      ∑ t, c t * M (chart hf.split s t)) ∧
    ∀ n, v n = ∑ s, c s • slab a l D s n

variable {X Y : Bool → Insert J} {v u : Atlas C l} {hf : Frame H F a P D p}

omit [DecidableEq J]

theorem Print.blank (hf : Frame H F a P D p) (l : List α) :
    Print hf l 1 (slab a l D ∅) := by
  refine ⟨fun s => if s = ∅ then 1 else 0,?_,?_,?_⟩ <;>
    intros <;> simp [ite_mul,ite_smul]

theorem Print.sub (hx : Print hf l X v) (hy : Print hf l Y u) : Print hf l (X-Y) (v-u) := by
  obtain ⟨c,hx,hx',hv⟩ := hx
  obtain ⟨e,hy,hy',hu⟩ := hy
  refine ⟨c-e,?_,?_,?_⟩ <;> intros <;>
    simp only [Pi.sub_apply,LinearMap.sub_apply,sub_mul,sub_smul,sum_sub_distrib,
      hx,hy,hx',hy',hv,hu]

theorem Print.smul (hx : Print hf l X v) (q : ℝ) : Print hf l (q • X) (q • v) := by
  obtain ⟨c,hx,hx',hv⟩ := hx
  refine ⟨q • c,?_,?_,?_⟩ <;> intros <;>
    simp only [Pi.smul_apply,LinearMap.smul_apply,smul_eq_mul,mul_assoc,mul_smul,
      Finset.mul_sum,Finset.smul_sum,hx,hx',hv]

theorem Print.sum {E : Type} [Fintype E] {A : E → Bool → Insert J} {w : E → Atlas C l}
    (h : ∀ i, Print hf l (A i) (w i)) :
    Print hf l (∑ i, A i) (∑ i, w i) := by
  choose c hx hx' hv using h
  refine ⟨∑ i, c i,?_,?_,?_⟩ <;> intros <;>
    simp only [Finset.sum_apply,LinearMap.sum_apply,Finset.sum_mul,Finset.sum_smul,
      hx,hx',hv] <;> rw [sum_comm]

end Rose
end Surface
end Plaquette
