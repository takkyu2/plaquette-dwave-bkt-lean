module

public import Plaquette.GateProd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Disjoint products can be read at the same unrestricted current. The model inactive-edge series uses electron charge two. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Beads
open Filter Topology Harmonic Seed.Coat
variable {E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
  {A D I : Finset E} {U T : Finset V} {ends : E → Finset V}
  {F G : (E → ℂ) → ℂ} {a b : Freq E → ℂ} {C L c R ξ δ ε x : ℝ} {k : ℕ}

def Reads (A : Finset E) (F : (E → ℂ) → ℂ) (a : Freq E → ℂ) :=
  ∃ b, LocalSeries A F b ∧ ∀ j, b (cut A j) = a j

theorem LocalSeries.reads (h : LocalSeries A F a) :
    Reads A F (fun j => a (cut A j)) := ⟨a,h,fun _ => rfl⟩

theorem Reads.mul (hf : Reads A F a) (hg : Reads D G b) (hd : Disjoint A D) :
    Reads (A ∪ D) (fun z => F z * G z) (fun j => a j * b j) := by
  obtain ⟨a',ha,he⟩ := hf
  obtain ⟨b',hb,hf⟩ := hg
  refine ⟨_,ha.mul hb,fun j => ?_⟩
  rw [ha.separate hb hd (cut_on (A ∪ D) j),cut_twice subset_union_left,
    cut_twice subset_union_right,he,hf]

theorem read_const (r : ℂ) : Reads (∅:Finset E) (fun _ => r) (fun _ => r) := by
  classical
  refine ⟨fun j => if j = 0 then r else 0,⟨?_,?_⟩,?_⟩
  · intro z
    exact (hasSum_ite_eq (0:Freq E) r).congr_fun fun j => by
      by_cases hj : j = 0 <;> simp [hj,phase]
  · intro j hj
    by_cases h : j = 0
    · simp [h,On]
    simp [h] at hj
  intro j
  simp [show cut ∅ j = 0 by ext;simp [cut]]

theorem read_one (e : E) (f : ℂ → ℂ) (u : ℤ → ℝ) (h : Circle.Four f u) :
    Reads {e} (fun z => f (z e)) (fun j => u (j e)) := by
  classical
  let a (j : Freq E) := if On {e} j then (u (j e) : ℂ) else 0
  refine ⟨a,⟨?_,fun j hj => by by_contra hs;simp [a,hs] at hj⟩,fun j => ?_⟩
  · intro z
    have hi : Function.Injective (fun k : ℤ => (Pi.single e k : Freq E)) :=
      fun _ _ h => by simpa using congrFun h e
    apply (hi.hasSum_iff _).mp
    · refine (h (z e)).congr_fun fun k => ?_
      have hk : On {e} (Pi.single e k) :=
        fun i hi => Pi.single_eq_of_ne (mt mem_singleton.mpr hi) _
      have hp : phase (Pi.single e k) z = z e * ↑k := by
        unfold phase
        rw [sum_eq_single_of_mem e (mem_univ _) (fun i _ h => by simp [Pi.single_eq_of_ne h])]
        simp
      simp [a,hk,hp]
    intro j hj
    have hn : ¬On {e} j := by
      intro h
      apply hj
      refine ⟨j e,?_⟩
      funext i; by_cases hi : i = e
      · simp [hi]
      simp [Pi.single_eq_of_ne hi,h i (by simp [hi])]
    simp [a,hn]
  simp [a,cut_on,show cut {e} j e = j e by simp [cut]]

def ray (x : ℝ) (z : ℂ) := Circle.lamp x (2*z) / (Circle.I x 0:ℂ)

theorem read_blank (x : ℝ) (A : Finset E) :
    Reads A (fun z => ∏ e ∈ A, ray x (z e)) (fun j => ∏ e ∈ A, (Circle.segment x (j e):ℂ)) := by
  induction A using Finset.induction_on with
  | empty => simpa using read_const (E:=E) 1
  | @insert e A he ih =>
    simpa only [singleton_union,prod_insert he,ray] using
      (read_one e _ _ (Circle.segment_four x)).mul ih (disjoint_singleton_left.mpr he)

end Beads
end Plaquette
