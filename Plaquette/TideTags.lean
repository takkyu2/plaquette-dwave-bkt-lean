module

public import Plaquette.TidePad
public import Plaquette.TidePiece
public import Plaquette.RoseReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Products of pair tags, with collisions retained in the sums. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Matrix Tensor Mirror Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator
namespace Tide
set_option synthInstance.maxSize 4096

variable {I J κ α γ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype κ] [DecidableEq κ]

open Grove
variable {H : α → Sq κ} {l : List α} {F : I → Duo κ α}
open Rose
variable {Z : ℝ} {G : J → Duo κ α} {e g : I ↪ J}

def mark (e : I ↪ J) (i j : I) := tag (e i) * tag (e j)

omit [Fintype I] [Fintype J] in
theorem mark_idle (M : Book J) (hi : ∀ i j, e i ≠ g j)
    {i j x y : I} (he : i ≠ j) (hg : x ≠ y) :
    (mark e i j * mark g x y) M ∅ = M (({i,j} : Fock I).map e ∪ ({x,y} : Fock I).map g) := by
  simp only [mark,mul_apply_eq_comp,tag_at,notMem_empty,ite_false,mem_insert,
    e.injective.eq_iff,g.injective.eq_iff,he.symm,hg.symm,Ne.symm (hi _ _),
    or_self,map_insert,map_singleton,insert_union,singleton_union]
  congr 1
  ext; simp; tauto

variable [Nonempty κ]

omit [Fintype I] [DecidableEq I] in
theorem mark_one (H : α → Sq κ) (l : List α) (G : J → Duo κ α) (Z : ℝ)
    (e : I ↪ J) (i j : I) :
    obs H l G Z (mark e i j) = (pair H l (G (e i)) (G (e j))).trace / Z := by
  by_cases he : i = j
  · subst j
    rw [mark,tag_twice,map_zero,collision,trace_zero,zero_div]
  rw [Rose.read,mark,mul_apply_eq_comp,tag_at,ite_eq_right (notMem_empty _),tag_at,
    ite_eq_right (by simpa using e.injective.ne (Ne.symm he)),insert_comm,
    Grove.moment]
  change (packet H l G {e i, e j}).trace / Z = _
  rw [pair_value _ _ _ (e.injective.ne he)]

theorem mark_two (H : α → Sq κ) (G : J → Duo κ α) (Z : ℝ) (u v : List α)
    (hi : ∀ i j, e i ≠ g j) (hu : Off (G ∘ g) u) (hv : Off (G ∘ e) v) (i j x y : I) :
    obs H (u ++ v) G Z (mark e i j * mark g x y) =
      (pair H u (G (e i)) (G (e j)) * pair H v (G (g x)) (G (g y))).trace / Z := by
  by_cases he : i = j
  · subst j; rw [mark,tag_twice,zero_mul,map_zero,collision,zero_mul,trace_zero,zero_div]
  by_cases hg : x = y
  · subst y; unfold mark; rw [tag_twice,mul_zero,map_zero,collision,mul_zero,trace_zero,zero_div]
  rw [Rose.read,mark_idle _ hi he hg,Grove.moment]
  have hh (k : I) : e k ∉ ({x,y} : Fock I).map g := by
    rintro hn
    obtain ⟨p,_,hp⟩ := Finset.mem_map.mp hn
    exact hi k p hp.symm
  rw [Tide.split _ _ _ _ _ _ hh (by
    intro z hz k hk
    obtain ⟨p,_,rfl⟩ := Finset.mem_map.mp hk
    exact hu z hz p) hv,packet_map,pair_value _ _ _ he,pair_value _ _ _ hg]
  rfl

end Tide
end Surface
end Plaquette
