module

public import Plaquette.Lot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Both the constraint and the count of orientations factor on separated sets. -/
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
variable {u v t : Current n} {F H : Errors n} {N : ℕ}

theorem stain_split (h : Disjoint A B) (hj : On A j) (hk : On B k)
    (hu : On A u) (hv : On B v) :
    stains (j+k) = stains (u+v) ↔ stains j = stains u ∧ stains k = stains v := by
  rw [stain_parts h hj hk,stain_parts h hu hv]
  refine ⟨fun he => ⟨?_,?_⟩,fun ⟨e,f⟩ => by rw [e,f]⟩
  · ext e
    by_cases ha : e ∈ A
    · have hb := disjoint_left.mp h ha
      have h' := Finset.ext_iff.mp he e
      simpa [hk _ hb,hv _ hb] using h'
    simp [hj _ ha,hu _ ha]
  ext e
  by_cases hb : e ∈ B
  · have ha := disjoint_left.mp h.symm hb
    have h' := Finset.ext_iff.mp he e
    simpa [hj _ ha,hu _ ha] using h'
  simp [hk _ hb,hv _ hb]

theorem tick_split (h : Apart (near n) A B) (hj : On A j) (hk : On B k) :
    tick (j+k) = tick j * tick k := by
  unfold tick
  rw [stain_parts h.disjoint hj hk,clear_union (h.sub (stain_sub hj) (stain_sub hk)),
    closed_parts h hj hk]
  simp only [show (Clear (stains j) ∧ Clear (stains k)) ∧ closed j ∧ closed k ↔
       (Clear (stains j) ∧ closed j) ∧ Clear (stains k) ∧ closed k by tauto]
  by_cases hj' : Clear (stains j) ∧ closed j <;>
    by_cases hk' : Clear (stains k) ∧ closed k <;> simp [hj',hk']

theorem point_split (h : Apart (near n) A B) (hj : On A j) (hk : On B k)
    (hu : On A u) (hv : On B v) : point (j+k) (u+v) = point j u * point k v := by
  unfold point
  simp only [stain_split h.disjoint hj hk hu hv,tick_split h hu hv]
  by_cases he : stains j = stains u <;> by_cases hf : stains k = stains v <;> simp [he,hf]

theorem pile_split (h : Apart (near n) A B) (hj : On A j) (hk : On B k) :
    pile (A∪B) (j+k) = pile A j * pile B k := by
  rw [pile,box_sum h.disjoint,pile,pile,sum_mul_sum]
  exact sum_congr rfl fun u hu => sum_congr rfl fun v hv =>
    point_split h hj hk (mem_box.mp hu).1 (mem_box.mp hv).1

theorem share_split (h : Apart (near n) A B) (hj : On A j) (hk : On B k) :
    share (A∪B) (j+k) = share A j * share B k := by
  rw [share,tick_split h hj hk,pile_split h hj hk,share,share,mul_div_mul_comm]

theorem share_empty (n : ℕ) : share ∅ (0:Current n) = 1 := by
  have hh : stains (0:Current n) = ∅ := by ext; simp
  have he : closed (0:Current n) := by simp [closed,outflow]
  simp [share,pile,point,tick,hh,he,empty_clear]


end Veil
end Plaquette
