module

public import Plaquette.TideTags
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Matrix interval factorization for two nonintersecting blocks. -/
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

def raw (H : α → Sq κ) (G : J → Duo κ α) (e : I ↪ J) (u : List α) (i j : I) :=
  pair H u (G (e i)) (G (e j))

structure Divided (G : J → Duo κ α) (l : List α) (e g : I ↪ J)
    (u v p q r : List α) : Prop where
  different : ∀ i j, e i ≠ g j
  order : l = (p ++ u) ++ (q ++ (v ++ r))
  pre : Off (G ∘ e) p
  post : Off (G ∘ e) (q ++ (v ++ r))
  first : Off (G ∘ g) (p ++ u)
  mid : Off (G ∘ g) q
  last : Off (G ∘ g) r

variable [Nonempty κ] {u v p q r : List α}

theorem Divided.factor (h : Divided G l e g u v p q r) (H : α → Sq κ) (Z : ℝ)
    (i j x y : I) :
    obs H l G Z (mark e i j * mark g x y) =
      (raw H G e u i j * bareProduct H q * raw H G g v x y *
        (bareProduct H r * bareProduct H p)).trace / Z := by
  rw [h.order,mark_two _ _ _ _ _ h.different h.first h.post]
  have he : pair H (p ++ u) (G (e i)) (G (e j)) = bareProduct H p * raw H G e u i j := by
    have ha := pad_pair H u h.pre (show Off (G ∘ e) [] by simp [Off]) i j
    simpa [raw,bareProduct] using ha
  have hg := pad_pair H v h.mid h.last x y
  simp only [Function.comp_apply] at hg
  rw [he,hg,Matrix.mul_assoc,Matrix.trace_mul_comm (bareProduct H p)]
  simp only [raw,Matrix.mul_assoc]

end Tide
end Surface
end Plaquette
