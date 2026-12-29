module

public import Plaquette.BinTag
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-! Two disjoint thermal blocks with arbitrary internal profiles and either label order. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Matrix Tensor Mirror
open scoped Kronecker Matrix.Norms.Operator
open Plaquette.Lattice Plaquette.Lattice.Time Mol.Optic
open NormedSpace Filter Topology
set_option synthInstance.maxSize 4096
variable {κ : Type} [Fintype κ] [DecidableEq κ]

namespace Bins
variable {N m : ℕ} {β δ : ℝ}

variable [Nonempty κ]
theorem trace_frame (H : Sq κ) (β δ : ℝ) (i j : Fin N) (h : i < j) (w t : Fin m → ℝ)
    (b : Bool) (A B : Bool → Sq κ) :
    (jets (run H β δ) Fin.val (frame b (tag i w A) (tag j t B)) (circle N m) univ).trace =
      around (Mol.Optic.unit m δ • H) (β/Mol.Optic.unit m δ) (stampTime i j)
        (sequence H δ A w univ) (sequence H δ B t univ) := by
  let γ := β/Mol.Optic.unit m δ
  obtain ⟨u,v,y,he,ht⟩ := around_two i j h γ
  have hn := reel_nodup N
  have hs : duration γ (reel N) = γ := time_span γ N
  rw [he,duration_join,duration_mark,duration_join,duration_mark] at hs
  rw [he] at hn
  obtain ⟨hu,hr⟩ := left_out hn
  rw [List.mem_append,List.mem_cons] at hr
  have hj : ((u ++ some i :: v) ++ some j :: y).Nodup := by
    simpa only [List.append_assoc,List.cons_append] using hn
  obtain ⟨hx,hy⟩ := left_out hj
  rw [List.mem_append,List.mem_cons] at hx
  have f := frame_slots (tag i w A) (tag j t B) b
  let idle := quiet b i j w t A B
  rw [circle,he,film_add,film_some,film_add,film_some,
    jets_before _ _ _ _ _ (idle u hu (fun h' => hx (.inl h'))),
    two_runs _ _ _ _ _ _ (idle v (fun h' => hr (.inl h')) (fun h' => hx (.inr (.inr h'))))
      (idle y (fun h' => hr (.inr (.inr h'))) hy) b (tag i w A) (tag j t B)
      (fun _ _ k => by rw [(f k).1])
      (fun _ _ k => by rw [(f k).2])
      (fun _ hz k => by rw [(f k).1,tag,diff_slot w h.ne' hz,zero_smul])
      (fun _ hz k => by rw [(f k).2,tag,diff_slot t h.ne hz,zero_smul])]
  simp only [bare_film,tag_jets,merge_ends]
  have hu : duration γ y + duration γ u = γ - stampTime i j - 80 := by unfold stampTime;linarith
  have hv : duration γ v = stampTime i j - 80 := by unfold stampTime;linarith
  unfold γ at hu hv
  rw [hu,hv];rfl

end Bins
end Surface
end Plaquette
