module

public import Plaquette.LotBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! With one orientation fixed, pairing gives a bijection onto a single parity class inside the exact electron sector. -/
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

open Coarse.Choices

def Source (x y : Site n) (j : Current n) :=
  net (realJ j) = (2:ℝ) • source x y

theorem Source.tame (h : Source x y j) : Tame j 0 0 := by
  intro z
  have hh := congrFun h z
  rw [net_eq,Pi.smul_apply,smul_eq_mul,source_eq] at hh
  have hi : balance j z = 2 * ray x y z := by exact_mod_cast hh
  simp [hi,ray]

theorem combine_net (u : Current n) (hj : closed j) :
    net (realJ (combine u j)) = (2:ℝ) • net (realJ u) := by
  funext z
  rw [net_eq,Pi.smul_apply,net_eq,smul_eq_mul,combine,balance_add,balance_add,
    closed_iff.mp hj,add_zero,Int.cast_add,two_mul]

theorem combine_source (u : Current n) (hj : closed j) :
    Source x y (combine u j) ↔ net (realJ u) = source x y := by
  rw [Source,combine_net u hj]
  simp [funext_iff]

theorem combine_dir (u : Current n) (hj : dir j = 0) : dir (combine u j) = twice (dir u) := by
  rw [combine,dir_add,hj,add_zero,dir_add]
  funext i; simp [twice,two_mul]

theorem combine_range (h : stains k = stains j) : ∃ u, combine u j = k := by
  have he (e : Bond n) : Even (k e - j e) := by
    have hh := Finset.ext_iff.mp h e
    rw [stain_iff,stain_iff,not_iff_not] at hh
    by_cases hj : Even (j e)
    · exact (hh.mpr hj).sub hj
    obtain ⟨u,hu⟩ := Int.not_even_iff_odd.mp (mt hh.mp hj)
    obtain ⟨v,hv⟩ := Int.not_even_iff_odd.mp hj
    exact ⟨u-v,by omega⟩
  choose u hu using he
  refine ⟨u,funext fun e => ?_⟩
  simp only [combine,Pi.add_apply,← hu,sub_add_cancel]

abbrev Fiber (n : ℕ) (w : Winding) := {k : Current n // dir k = twice w}

def send (hj : dir j = 0) (u : Height.Sector x y w) : Fiber n w :=
  ⟨combine u.val j,by rw [combine_dir _ hj,u.property.2]⟩

theorem send_inj (hj : dir j = 0) :
    Function.Injective (send (x:=x) (y:=y) (w:=w) hj) :=
  fun _ _ h => Subtype.ext (combine_inj j (congrArg Subtype.val h))

theorem send_mem (hc : closed j) (hj : dir j = 0) (k : Fiber n w)
    (hs : Source x y k.val) (he : stains k.val = stains j) :
    k ∈ Set.range (send (x:=x) (y:=y) hj) := by
  obtain ⟨u,hu⟩ := combine_range he
  refine ⟨⟨u,(combine_source _ hc).mp (by rw [hu];exact hs),twice_inj ?_⟩,Subtype.ext hu⟩
  rw [← combine_dir u hj,hu,k.property]


end Veil
end Plaquette
