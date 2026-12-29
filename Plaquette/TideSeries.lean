module

public import Plaquette.TideSlide
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! An ordered sequence of translated blocks with a possibly nonzero initial gap. -/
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

open Crystal
variable {S : Type} {d : ℕ} {φ : Form J} {V : S → Planes J d}
    {U : Planes I d} {E : I → I → Sq κ} {f : S → (I ↪ J)}

open Lattice.Time (heat heat_zero heat_add heat_tr)
variable {K : Sq κ} {D : α → ℝ} {w : γ → ℝ}
    {A : I → Duo κ γ} {v : List γ}

variable {R : ℕ} {x : Fin R → γ → α} {p : List α} {a : Fin R → (I ↪ J)}

def series (x : Fin R → γ → α) (v : List γ) (b : List (Fin R)) := b.flatMap (fun i => v.map (x i))

structure Series (G : J → Duo κ α) (D : α → ℝ) (l : List α)
    (A : I → Duo κ γ) (w : γ → ℝ) (v : List γ)
    (a : Fin R → (I ↪ J)) (x : Fin R → γ → α) (p : List α) : Prop where
  order : l = p ++ series x v (List.finRange R)
  diff : ∀ s t, s ≠ t → ∀ i j, a s i ≠ a t j
  gap : ∀ s, Off (G ∘ a s) p
  away : ∀ s t, s ≠ t → Off (G ∘ a s) (v.map (x t))
  time : ∀ s, ∀ z ∈ v, D (x s z) = w z
  mark : ∀ s, ∀ z ∈ v, ∀ i b, G (a s i) b (x s z) = A i b z

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Fintype κ] [DecidableEq κ] in
theorem Series.off (g : Series G D l A w v a x p) {s : Fin R} {b : List (Fin R)}
    (hn : s ∉ b) : Off (G ∘ a s) (series x v b) := by
  intro z hz
  obtain ⟨t,ht,hz⟩ := List.mem_flatMap.mp hz
  exact g.away s t (fun he => hn (he.symm ▸ ht)) z hz


theorem before (s : Fin R) :
    ∃ b c, List.finRange R = b ++ s :: c ∧ s ∉ b ∧ s ∉ c := by
  obtain ⟨b,c,h⟩ := List.mem_iff_append.mp (List.mem_finRange s)
  have hp := List.pairwise_lt_finRange R
  rw [h,List.pairwise_append,List.pairwise_cons] at hp
  exact ⟨b,c,h,fun hs => (lt_irrefl s) (hp.2.2 _ hs s (by simp)),
    fun hs => (lt_irrefl s) (hp.2.1.1 _ hs)⟩

theorem between {s t : Fin R} (h : s < t) :
    ∃ b c d, List.finRange R = b ++ s :: (c ++ t :: d) ∧
      s ∉ b ∧ s ∉ c ++ t :: d ∧ t ∉ b ++ [s] ∧ t ∉ c ∧ t ∉ d := by
  obtain ⟨b,u,hu,hb,hs⟩ := before s
  have hp := List.pairwise_lt_finRange R
  rw [hu,List.pairwise_append,List.pairwise_cons] at hp
  have ht : t ∉ b := fun ht => (not_lt_of_ge h.le) (hp.2.2 t ht s (by simp))
  have hv := List.mem_finRange t
  rw [hu,List.mem_append,List.mem_cons] at hv
  obtain ⟨c,d,rfl⟩ := List.mem_iff_append.mp ((hv.resolve_left ht).resolve_left h.ne')
  rw [List.pairwise_append,List.pairwise_cons] at hp
  exact ⟨b,c,d,hu,hb,hs,by simp [ht,h.ne'],fun g => (lt_irrefl t)
    (hp.2.1.2.2.2 _ g t (by simp)),fun g => (lt_irrefl t) (hp.2.1.2.2.1.1 _ g)⟩

end Tide
end Surface
end Plaquette
