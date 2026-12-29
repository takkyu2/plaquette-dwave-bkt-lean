module

public import Plaquette.TideGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Moving the unmarked complement into a single tail of exactly the same duration. -/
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

variable (traceData : Series G D l A w v a x p)
include traceData

omit [Fintype I] [DecidableEq I] [Fintype κ] [DecidableEq κ] [Fintype J] [DecidableEq J] in
theorem Series.single (s : Fin R) :
    ∃ b c, l = b ++ (v.map (x s) ++ c) ∧ Off (G ∘ a s) b ∧ Off (G ∘ a s) c := by
  obtain ⟨b,c,h,hb,hc⟩ := before s
  exact ⟨p ++ series x v b,series x v c,by simp [traceData.order,h,series],
    (traceData.gap s).append (traceData.off hb),traceData.off hc⟩

variable {q : List γ} [Nonempty κ]

omit [Fintype I] [DecidableEq I] in
theorem Series.one (K : Sq κ) (Z : ℝ) (ht : (l.map D).sum = ((q ++ v).map w).sum)
    (hq : Off A q) (s : Fin R) (i j : I) :
    obs (stage K D) l G Z (Tide.mark (a s) i j) =
      (pair (stage K w) (q ++ v) (A i) (A j)).trace / Z := by
  obtain ⟨b,c,he,hb,hc⟩ := traceData.single s
  have hd : (c.map D).sum + (b.map D).sum = (q.map w).sum := by
    rw [he,List.map_append,List.map_append,List.map_map,List.map_congr_left (l:=v) (f:=D ∘ x s) (g:=w)
      (traceData.time s),List.map_append,List.sum_append,List.sum_append,List.sum_append] at ht
    linarith
  have hx := pad_pair (stage K w) v hq (show Off A [] by simp [Off]) i j
  simp only [List.append_nil,bareProduct,mul_one] at hx
  rw [mark_one,he]
  have hy := pad_pair (stage K D) (v.map (x s)) hb hc i j
  simp only [Function.comp_apply] at hy
  rw [hy,hx,trace_mul_comm,Matrix.mul_assoc,trace_mul_comm (bareProduct (stage K w) q)]
  change (raw (stage K D) G (a s) (v.map (x s)) i j * _).trace / Z = _
  rw [slide K _ (traceData.time s) (traceData.mark s),bare,bare,bare,← heat_add,hd]
  rfl

end Tide
end Surface
end Plaquette
