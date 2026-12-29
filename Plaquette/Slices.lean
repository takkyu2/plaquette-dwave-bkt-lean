module

public import Plaquette.ArrayHam
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Grouping the terms which do not cross a layer. -/
@[expose] public section
noncomputable section
open Finset Matrix
namespace Plaquette
namespace Crystal
open Mirror
variable {n d : ℕ} {A P E : Type}
  (u : UnitCell A P E) (g : ℝ) (a : Fin n) (b : Cycle d)

abbrev SectionEdges (a : Fin n) (d : ℕ) (A E : Type) :=
  (Slice a d × E) ⊕ (Slice a d × Trans a × A)

def spread (z : Fin (d+1) → Cycle d) :
    Layers d (Slice a d × A) (Slice a d × P) (SectionEdges a d A E) where
  on p := ((p.1,(u.onsite p.2).1),(p.1,(u.onsite p.2).2))
  edges
    | .inl (t,i) => ((t,(u.localEdge i).1),(t,(u.localEdge i).2))
    | .inr (t,i,v) => ((step i t,v),(t,v))
  weight j
    | .inl (t,i) => paint (cell a (z j) t) * u.amplitude i
    | .inr (t,i,_) => g * direction i.val (cell a (z j) t)

theorem spread_ne (h : ∀ i, (u.localEdge i).1 ≠ (u.localEdge i).2)
    (z : Fin (d+1) → Cycle d) (i : SectionEdges a d A E) :
    ((spread u g a z).edges i).1 ≠ ((spread u g a z).edges i).2 := by
  rcases i with ⟨t,i⟩|⟨t,i,v⟩
  · exact fun h' => h i (congrArg Prod.snd h')
  · exact fun h' => step_ne i t (congrArg Prod.fst h')

theorem reflected (u : UnitCell A P E) :
    (spread u g a (ahead b)).reflected (stripe a A) = spread u g a (back b) := by
  unfold Layers.reflected
  conv_rhs => unfold spread
  congr 1
  funext j i
  rcases i with ⟨t,i⟩|⟨t,i,v⟩
  · simp only [spread,stripe,s_sq,color_flip]
    ring
  · simp only [spread,stripe]
    have he := flip_link a b j t i
    rw [mul_comm (s a (step i t)),mul_left_comm,he]

variable [Fintype A] [DecidableEq A] [Fintype P] [Fintype E]

theorem layer_eq (z : Fin (d+1) → Cycle d) (j : Fin (d+1)) :
    (spread u g a z).layer (fun p => (cell a (z p.1) p.2.1,p.2.2)) j =
      ∑ t, transversePart u g a (cell a (z j) t) := by
  simp only [Layers.layer,spread,Fintype.sum_sum_type,Fintype.sum_prod_type,
    transversePart,home,near,sum_add_distrib,across]
  abel

theorem group_inner :
    ∑ x : Grid n d, transversePart u g a x =
      (∑ j, (spread u g a (ahead b)).layer (fun p => layout a A b (.inl p)) j) +
      ∑ j, ((spread u g a (ahead b)).reflected (stripe a A)).layer
        (fun p => layout a A b (.inr p)) j := by
  rw [split_grid a b,reflected]
  exact congrArg₂ (· + ·)
    (sum_congr rfl fun j _ => (layer_eq u g a (ahead b) j).symm)
    (sum_congr rfl fun j _ => (layer_eq u g a (back b) j).symm)

end Crystal
end Plaquette
