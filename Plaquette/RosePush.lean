module

public import Plaquette.RoseAdd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Adding reflected labels and applying the surface deletion operator. -/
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

variable {X Y : Bool → Insert J} {v u : Atlas C l} {hf : Frame H F a P D p}


theorem attached {c : Book I}
    (hx : ∀ (M : Book J) t, X false M (chart hf.split ∅ t) =
      ∑ s, (c s * (-1)^s.card) * M (chart hf.split s t))
    (hy : ∀ (M : Book J) s, X true M (chart hf.split s ∅) = ∑ t, c t * M (chart hf.split s t))
    (l : List α) (i : I) :
    Print hf l (X * single p i) (further a D l i c) := by
  refine ⟨bump i c,?_,?_,fun n => (bump_sum i c (fun s => slab a l D s n)).symm⟩
  · intro M t
    rw [Pi.mul_apply,mul_apply_eq_comp,hx]
    simp only [single,Bool.false_eq_true,ite_false,LinearMap.neg_apply,Pi.neg_apply,arise]
    simp only [mul_assoc]
    have he := bump_sum i c (fun s => (-1:ℝ)^s.card * M (chart hf.split s t))
    simp only [smul_eq_mul] at he
    rw [he]
    refine sum_congr rfl fun s _ => ?_
    by_cases hi : i ∈ s
    · simp [hi]
    rw [ite_eq_right hi,ite_eq_right hi,card_insert_of_notMem hi,pow_succ]
    ring
  · intro M s
    rw [Pi.mul_apply,mul_apply_eq_comp,hy]
    simp only [single,ite_true,returnTo]
    exact (bump_sum i c fun t => M (chart hf.split s t)).symm

theorem Print.attach (hx : Print hf l X v) (i : I) :
    ∃ w, Print hf l (X * single p i) w := by
  obtain ⟨_,ha,hb,_⟩ := hx
  exact ⟨_,attached ha hb l i⟩

theorem Print.apply (hx : Print hf l X v) {i : I} {f : Bool → Signal C α}
    (hh : Coupled a f (D i)) :
    Print hf l (X * single p i) (fun n => pairOp l n f *ᵥ v n) := by
  obtain ⟨c,ha,hb,hv⟩ := hx
  have he : (fun n => pairOp l n f *ᵥ v n) = further a D l i c := by
    funext n
    rw [hv,Matrix.mulVec_sum]
    simp only [further,Matrix.mulVec_smul,Grove.delete_pair l n _ hh]
  rw [he]
  exact attached ha hb l i

end Rose
end Surface
end Plaquette
