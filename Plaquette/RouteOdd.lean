module

public import Plaquette.LotEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Local, symmetric pushforward from integer electronic currents to integer pair currents. -/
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

def combine (u j : Current n) := u+u+j

def packet (F : Errors n) (A : Part n) (u : Current n) :=
  ∑ j ∈ box A 1, share A j * F A (combine u j)

theorem combine_on (hu : On A u) (hj : On A j) : On A (combine u j) :=
  fun e he => by simp [combine,hu e he,hj e he]

theorem combine_split (u v j k : Current n) :
    combine (u+v) (j+k) = combine u j + combine v k := by unfold combine;ac_rfl

theorem packet_input (hF : Inputs F) : Inputs (packet F) := by
  refine ⟨by simp [packet,combine,share_empty,hF.1],?_⟩
  intro A B h u v hu hv
  rw [packet,box_sum h.disjoint,packet,packet,sum_mul_sum]
  refine sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
  have hj' := (mem_box.mp hj).1
  have hk' := (mem_box.mp hk).1
  rw [combine_split,hF.2 _ _ h _ _ (combine_on hu hj') (combine_on hv hk'),share_split h hj' hk']
  ring

theorem packet_fix {σ : Coarse.Picture n} (h : FixedBy F σ) : FixedBy (packet F) σ := by
  intro A hA u hu
  rw [packet,carry_all,pass_sum,packet]
  refine sum_congr rfl fun j hj => ?_
  rw [carry_share σ hj,combine,← rotate_add,← rotate_add]
  exact congrArg (_*·) (h _ hA _ (combine_on hu (mem_box.mp hj).1))

theorem packet_symm (h : Symm F) : Symm (packet F) :=
  ⟨fun o => packet_fix (h.1 o),packet_fix h.2.1,packet_fix h.2.2.1,packet_fix h.2.2.2⟩

theorem packet_common (h : Common x y F H) : Common x y (packet F) (packet H) := by
  intro A hA hg u hu
  exact sum_congr rfl fun j hj =>
    congrArg (_ * ·) (h A hA hg _ (combine_on hu (mem_box.mp hj).1))


end Veil
end Plaquette
