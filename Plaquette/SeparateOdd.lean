module

public import Plaquette.Orient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The large contact radius in the expansion contains every pair of incident bonds. Kirchhoff therefore factors across separated supports. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Veil
open scoped Classical
open Harmonic Polymer Seed.Coat Filter Topology
variable {n : ℕ} {A B T U : Part n} {w : Winding} {e f : Bond n}
  {j k : Current n} {x y : Site n} {p q r a b d : ℝ}

open Height

theorem closed_iff : closed j ↔ ∀ z, balance j z = 0 := by
  constructor
  · intro h z
    have := net_eq j z
    rw [closed_net h,Pi.zero_apply] at this
    exact_mod_cast this.symm
  intro h
  have hz : net (realJ j) = 0 := by funext z; simp [net_eq,h]
  exact fun z => by simp [out_as_net,hz]

theorem Arrows.on (hj : Arrows A j) : On A j := by
  intro e he; simpa [he] using hj e

theorem Arrows.small (hj : Arrows A j) (e : Bond n) : |j e| ≤ 1 := by
  rw [hj]; split <;> norm_num

theorem Arrows.box (hj : Arrows A j) (hs : A ⊆ B) : j ∈ Seed.Coat.box B 1 := by
  exact mem_box.mpr ⟨fun _ hf => hj.on _ (mt (@hs _) hf),fun e => by simpa using hj.small e⟩

theorem stain_sub (h : On A j) : stains j ⊆ A := by
  intro e he
  by_contra hh
  exact stain_iff.mp he (by simp [h e hh])

theorem stain_parts (h : Disjoint A B) (hj : On A j) (hk : On B k) :
    stains (j+k) = stains j ∪ stains k := by
  ext e
  by_cases he : e ∈ A
  · simp [hk _ (disjoint_left.mp h he)]
  simp [hj _ he]

theorem meet_ray (h : ray e.1 (tip e) x ≠ 0) : R (x-e.1) ≤ 1 := by
  by_cases he : e.1=x
  · simp [he,R_zero]
  have ht : tip e = x := by by_contra hh; simp [ray,he,hh] at h
  rw [← ht,tip,add_sub_cancel_left]
  simpa [R_zero] using (R_step (0:Site n) e.2).1

theorem meet (he : ray e.1 (tip e) x ≠ 0) (hf : ray f.1 (tip f) x ≠ 0) : (near n).hit e f := by
  right
  intro h
  have hh := h.separate (a:=1) (b:=1) (c:=0) (by norm_num [Coarse.reach,spanR])
    ⟨_,Seed.head_seat e,meet_ray he⟩ ⟨_,Seed.head_seat f,meet_ray hf⟩
  simp [R_zero] at hh

theorem live (hj : On A j) (hb : balance j x ≠ 0) :
    ∃ e ∈ A, ray e.1 (tip e) x ≠ 0 := by
  by_contra! h
  apply hb
  refine sum_eq_zero fun e _ => ?_
  by_cases he : e ∈ A
  · simp [h e he]
  simp [hj e he]

theorem closed_parts (h : Apart (near n) A B) (hj : On A j) (hk : On B k) :
    closed (j+k) ↔ closed j ∧ closed k := by
  simp only [closed_iff,balance_add]
  constructor
  · intro he
    have hz (x : Site n) : balance j x = 0 := by
      by_contra hn
      have hn' : balance k x ≠ 0 := fun h' => hn (by simpa [h'] using he x)
      obtain ⟨e,he',he''⟩ := live hj hn
      obtain ⟨f,hf',hf''⟩ := live hk hn'
      exact h _ he' _ hf' (meet he'' hf'')
    exact ⟨hz,fun x => by simpa [hz] using he x⟩
  exact fun ⟨hj,hk⟩ x => by simp [hj,hk]


end Veil
end Plaquette
