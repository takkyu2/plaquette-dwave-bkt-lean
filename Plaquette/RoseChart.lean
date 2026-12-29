module

public import Plaquette.RoseReal
public import Plaquette.GrovePair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Coordinates for reflected electronic traces. -/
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


def chart (hd : Divides p) (s t : Fock I) := (collect s t).map (halves hd).toEmbedding

omit [DecidableEq J] in
theorem chart_empty (hd : Divides p) : chart hd ∅ ∅ = ∅ := by simp [chart,collect]

theorem chart_left (hd : Divides p) (i : I) (s t : Fock I) :
    chart hd (insert i s) t = insert (p false i) (chart hd s t) := by
  simp only [chart,collect,map_insert,insert_union]
  rfl

theorem chart_right (hd : Divides p) (i : I) (s t : Fock I) :
    chart hd s (insert i t) = insert (p true i) (chart hd s t) := by
  simp only [chart,collect,map_insert,union_insert]
  rfl

omit [DecidableEq J] in
theorem chart_mem (hd : Divides p) (i : I) (s t : Fock I) :
    (p false i ∈ chart hd s t ↔ i ∈ s) ∧ (p true i ∈ chart hd s t ↔ i ∈ t) := by
  have he (b : Bool) : p b i = (halves hd).toEmbedding (b,i) := rfl
  rw [he false,he true,chart,Finset.mem_map',Finset.mem_map']
  exact in_collect s t i

theorem arise (hd : Divides p) (M : Book J) (i : I) (s t : Fock I) :
    tag (p false i) M (chart hd s t) =
      if i ∈ s then 0 else M (chart hd (insert i s) t) := by
  simp only [tag_at,(chart_mem hd i s t).1,chart_left]

theorem returnTo (hd : Divides p) (M : Book J) (i : I) (s t : Fock I) :
    tag (p true i) M (chart hd s t) =
      if i ∈ t then 0 else M (chart hd s (insert i t)) := by
  simp only [tag_at,(chart_mem hd i s t).2,chart_right]

variable [Nonempty κ] [Nonempty τ]

theorem chart_limit (hf : Frame H F a P D p) (l : List α) (s t : Fock I) :
    Tendsto (fun n => (-1:ℝ)^s.card * (slab a l D s n ⬝ᵥ slab a l D t n)) atTop
      (𝓝 (moment H l F (chart hf.split s t))) := by
  rw [chart,moment,packet_map]
  exact hf.limit l s t

end Rose
end Surface
end Plaquette
