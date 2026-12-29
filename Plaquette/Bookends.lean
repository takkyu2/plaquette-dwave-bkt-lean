module

public import Plaquette.TimeCuts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-! Removing inactive intervals and accounting for the thermal circle in either time order. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker Matrix.Norms.Operator
open Plaquette.Lattice Plaquette.Lattice.Time
open NormedSpace Filter Topology


variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [DecidableEq ι] [Fintype ι]

variable {α : Type} [Nonempty κ]


variable {N : ℕ}

def tagged (i : Fin N) (A : Bool → Sq κ) : Duo κ (Clock N) :=
  fun b u => if u = some i then A b else 0

def frame (b : Bool) (X Y : Duo κ α) := if b then four Y X else four X Y

omit [Fintype κ] [DecidableEq κ] [Nonempty κ] in
theorem frame_slots (X Y : Duo κ α) (b i : Bool) :
    frame b X Y (slotOf b i) = X i ∧ frame b X Y (slotOf (!b) i) = Y i := by
  cases b <;> simp [frame,four_at]

omit [Fintype κ] [DecidableEq κ] [Nonempty κ] in
theorem idle_frame (b : Bool) (i j : Fin N) (A B : Bool → Sq κ) (l : List (Clock N))
    (hi : some i ∉ l) (hj : some j ∉ l) :
    ∀ u ∈ l, ∀ k, frame b (tagged i A) (tagged j B) k u = 0 := by
  intro u hu k
  have he : u ≠ some i := by rintro rfl; contradiction
  have hf : u ≠ some j := by rintro rfl; contradiction
  cases b <;> fin_cases k <;> simp [frame,four,tagged,he,hf]

theorem left_out {l r : List α} {a : α} (h : (l ++ a::r).Nodup) :
    a ∉ l ∧ a ∉ r := by
  obtain ⟨_,hh,ht⟩ := List.nodup_append.mp h
  exact ⟨fun he => ht _ he _ (by simp) rfl,(List.nodup_cons.mp hh).1⟩

def around (H : Sq κ) (β t : ℝ) (X Y : Sq κ) :=
  (heat H (β-t-80) * X * heat H (t-80) * Y).trace

omit [Nonempty κ] in
theorem merge_ends (H X Y : Sq κ) (l m r : ℝ) :
    (heat H l * (X * (heat H m * (Y * heat H r)))).trace =
      (heat H (r+l) * X * heat H m * Y).trace := by
  rw [heat_add]
  simp only [← Matrix.mul_assoc]
  rw [trace_mul_comm _ (heat H r)]
  simp only [← Matrix.mul_assoc]

def stampTime (i j : Fin N) := 80*((j.val:ℝ)-i.val)

theorem framed_trace (H : Sq κ) (β : ℝ) (i j : Fin N) (h : i < j)
    (b : Bool) (A B : Bool → Sq κ) :
    (jets (Surface.thermal H β) Fin.val (frame b (tagged i A) (tagged j B)) (reel N) univ).trace =
      around H β (stampTime i j) (twoHeat ((-80:ℝ) • H) A) (twoHeat ((-80:ℝ) • H) B) := by
  obtain ⟨u,v,y,he,ht⟩ := around_two i j h β
  have hn := reel_nodup N
  have hs : duration β (reel N) = β := time_span β N
  rw [he,duration_join,duration_mark,duration_join,duration_mark] at hs
  rw [he] at hn
  obtain ⟨hu,hr⟩ := left_out hn
  rw [List.mem_append,List.mem_cons] at hr
  have hj : ((u ++ some i :: v) ++ some j :: y).Nodup := by
    simpa only [List.append_assoc,List.cons_append] using hn
  obtain ⟨hx,hy⟩ := left_out hj
  rw [List.mem_append,List.mem_cons] at hx
  have f := frame_slots (tagged i A) (tagged j B) b
  let idle := idle_frame b i j A B
  rw [he,jets_before _ _ _ _ _ (idle u hu (fun h' => hx (.inl h'))),
    two_parts _ _ _ _ _ _ (idle v (fun h' => hr (.inl h')) (fun h' => hx (.inr (.inr h'))))
      (idle y (fun h' => hr (.inr (.inr h'))) hy) b A B
      (fun k => by rw [(f k).1]; simp [tagged])
      (fun k => by rw [(f k).2]; simp [tagged])
      (fun k => by rw [(f k).1]; simp [tagged,h.ne'])
      (fun k => by rw [(f k).2]; simp [tagged,h.ne])]
  have be (l : List (Clock N)) : bareProduct (Surface.thermal H β) l = heat H (duration β l) :=
    blank_general H β l
  simp only [be,merge_ends]
  rw [show duration β y + duration β u = β - stampTime i j - 80 by unfold stampTime; linarith,
    show duration β v = stampTime i j - 80 by unfold stampTime; linarith]
  rfl


end Surface
end Plaquette
