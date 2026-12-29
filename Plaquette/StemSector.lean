module

public import Plaquette.StemFirst
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Identification of the linear response with the exact two-source sectors. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Stem
open Filter Topology Harmonic Seed.Coat Coarse.Choices Polymer Veil Arbor
open scoped Classical
variable {n d D L i : ℕ} {a b r t : ℝ} {x y : Site n} {e f : Bond n}
  {F H : Errors n} {A B S T : Part n} {u v j : Current n}

variable {p q : Mark n} {P Q : Group n}

open Cable

theorem open_sum (ha : Big a) (hc : Costed a F) (x y : Site n) (w : Winding) :
    HasSum (fun k => if Source x y k ∧ dir k = twice w then Arbor.mask F univ k else 0)
      (exactSum a (packet (coat a F)) x y w) := by
  have hs : Function.support (fun k =>
      if Source x y k ∧ dir k = twice w then Arbor.mask F univ k else 0) ⊆
      {k | dir k = twice w} := by
    intro k hk
    by_cases h : Source x y k ∧ dir k = twice w
    · exact h.2
    exact (hk (ite_eq_right h)).elim
  rw [← hasSum_subtype_iff_of_support_subset hs]
  refine (current_has hc.2.1 ha x y w).congr_fun fun j => ?_
  have he : dir j.val = twice w := j.property
  simp only [Function.comp_apply,he,and_true,Arbor.mask,coat_recover]
  split_ifs <;> tauto

theorem source_translate (hu : Source x y u) (j : Current n) :
    Source x y (j+u) ↔ closed j := by
  rw [← unmarked,Source,Source,← hu,Height.source,sub_self,smul_zero]
  constructor
  · intro h
    ext z
    have he := congrFun h z
    rw [net_eq,net_eq,balance_add,Int.cast_add,add_eq_right] at he
    rw [net_eq,he,Pi.zero_apply]
  intro h
  ext z
  have he := congrFun h z
  rw [net_eq,Pi.zero_apply] at he
  rw [net_eq,net_eq,balance_add,Int.cast_add,he,zero_add]

theorem shift_exact {w : Winding} (ha : Big a) (hc : Costed a F)
    (hu : Source x y u) (hw : dir u = twice w) :
    offset F u = exactSum a (packet (coat a F)) x y w := by
  refine (HasSum.tsum_eq ?_)
  refine ((Equiv.addRight u).hasSum_iff.mpr (open_sum ha hc x y w)).congr_fun fun j => ?_
  simp only [Function.comp_apply,Equiv.coe_addRight,source_translate hu,dir_add,hw,add_eq_right,
    legal]
  by_cases h : closed j ∧ dir j = 0
  · exact (ite_eq_left h).trans (ite_eq_left h).symm
  exact (ite_eq_right h).trans (ite_eq_right h).symm

end Stem
end Plaquette
