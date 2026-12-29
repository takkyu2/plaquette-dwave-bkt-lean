module

public import Plaquette.Compression
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Partition the calculation, with a proof that the sector masks
cover every occupation word exactly once. -/

@[expose] public section
noncomputable section

open Matrix Finset
namespace Plaquette
namespace Local
open Sparse

structure Packet where
  states : List Word
  frames : List Frame

def supported (l : List Word) (f : Frame) :=
  allFin (fun i => (f.cols i).all (fun a => l.contains a.1))

def Packet.check (p : Packet) : Bool :=
  p.frames.all (supported p.states) && p.states.all (coverAt p.frames)

theorem support_zero (l : List Word) {s : Word} (hs : s ∉ l)
    (a : Rw) (ha : a.all (fun j => l.contains j.1) = true) : coeff s.val a = 0 := by
  induction a with
  | nil => rfl
  | cons j a ih =>
    rcases j with ⟨i,z⟩
    simp only [List.all_cons,Bool.and_eq_true,List.contains_iff_mem] at ha
    have he : i ≠ s := fun h => hs (h ▸ ha.1)
    rw [coeff,ite_eq_right (Fin.val_ne_of_ne he),zero_add]
    exact ih (by simpa using ha.2)

theorem support_out (l : List Word) {s : Word} (hs : s ∉ l)
    (r : List Frame) (h : r.all (supported l) = true) (x : Input) :
    run (frameRow r s) x = 0 := by
  induction r with
  | nil => rfl
  | cons f r ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    have a := (allFin_eq _).mp h.1
    rw [show frameRow (f::r) s = f.identRow s ++ frameRow r s from rfl,
      run_append,ih h.2,add_zero,Frame.identRow,Frame.run_expand]
    exact sum_eq_zero fun i _ => by simp [support_zero l hs (f.cols i) (a i)]

def Packet.count (p : Packet) (s : Word) : ℕ := if s ∈ p.states then 1 else 0

theorem Packet.run_eq (p : Packet) (h : p.check = true) (x : Input) (s : Word) :
    run (frameRow p.frames s) x = 144 * p.count s * x s := by
  obtain ⟨hs,hc⟩ := Bool.and_eq_true_iff.mp h
  unfold count
  by_cases t : s ∈ p.states
  · have e := List.all_eq_true.mp hc s t
    rw [ite_eq_left t]
    simpa only [run_scale,run_atom,Nat.cast_one,mul_one,Int.cast_ofNat] using run_check e x
  · simp [support_out _ t _ hs, t]

def flatten (l : List Packet) : List Frame := l.flatMap Packet.frames
def visits (l : List Packet) (s : Word) : ℕ := (l.map fun p => p.count s).sum
def once (l : List Packet) : Bool := allFin (fun s => decide (visits l s = 1))

theorem packet_sum (l : List Packet) (h : l.all Packet.check = true) (x : Input) (s : Word) :
    run (frameRow (flatten l) s) x = 144 * visits l s * x s := by
  induction l with
  | nil => simp [frameRow,flatten,visits]
  | cons p l ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    have e : frameRow (flatten (p::l)) s =
        frameRow p.frames s ++ frameRow (flatten l) s := by
      simp [frameRow,flatten]
    rw [e,run_append,ih h.2,p.run_eq h.1,show visits (p::l) s = p.count s + visits l s from rfl]
    push_cast
    ring

theorem packet_energy (l : List Packet) (h : l.all Packet.check = true)
    (ho : once l = true) (hi : (flatten l).all Frame.interAll = true)
    (U d X Y δ : ℝ) (x : Vec) :
    ((flatten l).map fun f => f.energy U d X Y δ x).sum =
      144 * (x ⬝ᵥ (shifted U d X Y δ *ᵥ x)) := by
  let y := shifted U d X Y δ *ᵥ x
  have e : ((flatten l).map fun f => f.energy U d X Y δ x).sum =
      sumForm (flatten l) (readV x) (readV y) :=
    congrArg List.sum (List.map_congr_left fun f hf =>
      f.energy_eq U d X Y δ x (List.all_eq_true.mp hi f hf))
  rw [e,sumForm_eq,dotProduct,← Equiv.sum_comp equiv (fun s => x s * y s),Finset.mul_sum]
  refine sum_congr rfl fun s _ => ?_
  have hv := of_decide_eq_true ((allFin_eq _).mp ho s)
  rw [packet_sum l h,hv,Nat.cast_one,mul_one,mul_left_comm]
  rfl

end Local
end Plaquette
