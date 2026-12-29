module

public import Plaquette.Arrows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A unit circulation exists on exactly the odd links of every allowed electron current. -/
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

theorem one_less {s : ℤ} (hs : |s| = 1) (he : e ∈ stains j) :
    stains (j - Pi.single e s) = (stains j).erase e := by
  ext f
  by_cases hf : f = e
  · subst f
    have hh : ¬Even (j e) := stain_iff.mp he
    simp only [stain_iff,Pi.sub_apply,Pi.single_eq_same,notMem_erase,iff_false,not_not]
    obtain ⟨u,hu⟩ := Int.not_even_iff_odd.mp hh
    rcases (abs_eq (by decide : (0:ℤ) ≤ 1)).mp hs with rfl|rfl
    · exact ⟨u,by omega⟩
    exact ⟨u+1,by omega⟩
  simp [hf]

theorem orient_aux (h : stains j = A) (hj : Tame j x y) :
    ∃ p, Arrows A p ∧ ∀ z, balance p z = ray x y z := by
  induction A using Finset.strongInductionOn generalizing x y j with
  | _ A ih =>
  rcases eq_empty_or_nonempty A with rfl|hne
  · have hh : x=y := by
      by_contra hxy
      obtain ⟨e,he,_⟩ := even_incident hj hxy
      simp [h] at he
    exact ⟨0,by simp [Arrows],by simp [balance,hh,ray]⟩
  obtain ⟨e,s,u,v,he,hs,hv⟩ := hj.next (h.symm ▸ hne)
  have heA : e ∈ A := h ▸ he
  have hj' : Tame (j - Pi.single e s) u v := by
    intro z
    rw [balance_sub,balance_one,sub_right_comm,← sub_add_eq_sub_sub,hv]
    exact hj z
  obtain ⟨p,hp,hr⟩ := ih (A.erase e) (erase_ssubset heA) ((one_less hs he).trans
    (congrArg (fun T : Part n => T.erase e) h)) hj'
  refine ⟨p + Pi.single e s,?_,fun z => by rw [balance_add,balance_one,hr,hv]⟩
  intro f
  by_cases hf : f=e
  · subst f
    have hz := hp e
    simp at hz
    simp [hz,heA,hs]
  simpa [Pi.single_apply,hf] using hp f

theorem orient (hj : Tame j 0 0) : ∃ p, Arrows (stains j) p ∧ closed p := by
  obtain ⟨p,hp,he⟩ := orient_aux rfl hj
  have hz : net (realJ p) = 0 := by funext z; simp [net_eq,he,ray]
  exact ⟨p,hp,fun z => by simp [out_as_net,hz]⟩


end Veil
end Plaquette
